/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Proofs.UpdateNewResidual.AnnulusConv
import IsotropicDrift.Proofs.UpdateNewResidual.LiftDiff

/-!
# The `L^{4d}` bound for the difference of the lifts of one annulus (Section 11)

`‖𝐰_{z''i} - 𝐰_{z₀i}‖_{L^{4d}(A_i⁺)} ≤ C ‖1_{V_ext}(𝐪_{z''} - 𝐪_{z₀})‖_{L^{4d}(A_i)}`:
p.clearing(i) for the datum `∇λ_i · (𝐪_{z''} - 𝐪_{z₀})`, `|∇λ_i| ≤ 5/b_i`, and the comparison of the
volumes of the two annuli.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **One annulus** (Section 11). -/
theorem newres_lift_diff_bound (hd : 0 < d) (κ : KitConstants d) {C₀ : ℝ≥0∞}
    (hConv : ∀ (z : Vec d) {R : ℝ}, 0 < R → ∀ (w F : Vec d → Vec d) (A : ℝ≥0∞),
      vecAvgLpNorm (4 * d : ℕ) (clearAplus z R) w ≤
        A * vecAvgLpNorm (4 * d : ℕ) (clearA z R) F →
      vecLpNorm (4 * d : ℕ) (clearAplus z R) w ≤
        (C₀ * A) * vecLpNorm (4 * d : ℕ) (clearA z R) F)
    (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z₀ z'' : Fin d → ℤ)
    (i : Label d) (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hB : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hclear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    (h₀ : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z₀ x)))
    (h'' : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
      (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z'' x)))
    (hgrad : ∀ᵐ x ∂volume.restrict (clearA i.center i.radius),
      vecEuclideanNorm (dat.dlam i x) ≤ 5 / i.radius) :
    VecMemLp (4 * d : ℕ) univ (fun x => liftZI p kit dat n σ Pm st ω ν z'' i x -
        liftZI p kit dat n σ Pm st ω ν z₀ i x) ∧
      (∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius →
        liftZI p kit dat n σ Pm st ω ν z'' i x - liftZI p kit dat n σ Pm st ω ν z₀ i x = 0) ∧
      vecLpNorm (4 * d : ℕ) (clearAplus i.center i.radius)
          (fun x => liftZI p kit dat n σ Pm st ω ν z'' i x -
            liftZI p kit dat n σ Pm st ω ν z₀ i x) ≤
        (C₀ * ENNReal.ofReal (5 * κ.C)) * vecLpNorm (4 * d : ℕ) (clearA i.center i.radius)
          (vecIndicator (Vext p st.labels) fun x =>
            trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x) := by
  have hR : 0 < i.radius := hclear.1
  obtain ⟨hw, hsupp, hnorm⟩ := newres_lift_sub_le hd κ p kit n (oldBalls p st.labels) i.center
    i.radius i.generation hKit hstand hB hclear h'' h₀
  refine ⟨hw, hsupp, ?_⟩
  have hV : Vext p st.labels = (obstacleSet (oldBalls p st.labels))ᶜ := by
    rw [Vext, ← obstacleSet_oldBalls p st]
  have hK : MeasurableSet (obstacleSet (oldBalls p st.labels)) := isClosed_closure.measurableSet
  have hdat := newres_datum_avg_le hK hR (dl := dat.dlam i)
    (q₁ := trialQ p dat n σ Pm st ω ν z'') (q₂ := trialQ p dat n σ Pm st ω ν z₀)
    (h''.1.aestronglyMeasurable.sub h₀.1.aestronglyMeasurable) hgrad
  rw [hV]
  refine hConv i.center hR _ _ (ENNReal.ofReal (5 * κ.C)) ?_
  calc
    _ ≤ ENNReal.ofReal (κ.C * i.radius) * avgLpNorm (2 * d : ℕ) (clearA i.center i.radius)
        ((obstacleSet (oldBalls p st.labels))ᶜ.indicator fun x =>
          |vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z'' x) -
            vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z₀ x)|) := hnorm
    _ ≤ ENNReal.ofReal (κ.C * i.radius) * (ENNReal.ofReal (5 / i.radius) *
        vecAvgLpNorm (2 * d : ℕ) (clearA i.center i.radius)
          (vecIndicator (obstacleSet (oldBalls p st.labels))ᶜ fun x =>
            trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x)) :=
      mul_le_mul_right hdat _
    _ ≤ ENNReal.ofReal (κ.C * i.radius) * (ENNReal.ofReal (5 / i.radius) *
        vecAvgLpNorm (4 * d : ℕ) (clearA i.center i.radius)
          (vecIndicator (obstacleSet (oldBalls p st.labels))ᶜ fun x =>
            trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x)) :=
      mul_le_mul_right (mul_le_mul_right (newres_vecAvgLpNorm_two_le_four hd _ hR _) _) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans κ.one_le_C) hR.le)]
      congr 2
      field_simp

end IsotropicDrift.Construction

end

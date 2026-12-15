/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.CubeBound
import IsotropicDrift.Proofs.UpdateTrialCap.Pass
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.UpdateTrialClose.Gradient

/-!
# The uncapped trial current under the incoming bound (Section 11)

Under `e.upd.incoming`, every trial centred within sup-distance `R_ν/2 + 2.7 s_{ν+1}` of `z` has
`S ‖1_{V_ext} 𝐪*_{z₀}‖_{L̲^{2d}(B_{4S}(z₀))} ≤ C l_ν d_ν`: the bound on the uncapped trials that the
cap test is built from (`each term of the cap test is at most C₂ l d_ν`), used for the annulus term.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem newres_substep_multiple (p : ConstructionParams d) (n ν : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ substepScale p n (ν + 1) = m * substepScale p n ν ∧
      substepRatio p n ν = m := by
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have hmono : ν * Δ / nSub d ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have h : substepScale p n (ν + 1) =
      ((3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d) : ℕ) : ℝ) * substepScale p n ν := by
    unfold substepScale
    rw [← hΔ]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hmono]
  refine ⟨h, ?_⟩
  have hpos : 0 < substepScale p n ν := by
    unfold substepScale ScaleParameters.r
    positivity
  rw [substepRatio, h, mul_div_cancel_right₀ _ hpos.ne']

theorem newres_trial_b0 (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z z₀ : Fin d → ℤ)
        (R' : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d →
      workSide p n ν + 19 * S ≤ R' →
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      (∀ i, |(z₀ i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S) →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S))
          (vecIndicator (Vext p st.labels) fun x =>
            dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z₀ x)) ≤
        ENNReal.ofReal (C * substepRatio p n ν * substepD p n ν) := by
  obtain ⟨C₁, hC₁, hcubes⟩ := trialCap_ball_norm_of_cubes d
  obtain ⟨κ, Cb, hCb, hbounds⟩ := trialCap_trial_bounds hd (trialClose_gradient_estimate hd)
  refine ⟨κ, Cb * C₁, by positivity, ?_⟩
  apply ForHierarchyScales.mono hbounds
  intro K α T hbounds E η Λ kit dat n σ Pm st ω ν z z₀ R'
  dsimp only
  intro hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat hν hR' hin hz'
  set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
  obtain ⟨m, hm, hSm, hlm⟩ := newres_substep_multiple p n ν
  set s := substepScale p n ν with hsdef
  have hs : 0 < s := by
    unfold s substepScale ScaleParameters.r
    positivity
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsS : s ≤ (m : ℝ) * s := le_mul_of_one_le_left hs.le hmr
  set S := substepScale p n (ν + 1) with hSdef
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  have hf : ∀ U : Set (Vec d), Bornology.IsBounded U →
      VecMemLp (2 * d : ℕ) U (dat.f ν) := fun U hU i =>
    (hdat.2.1 ν hν.le _ hU.isCompact_closure i).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  have hball : ∀ r : ℝ, Bornology.IsBounded (eBall (latticePoint z₀) r) := fun r =>
    Metric.isBounded_ball.subset (show eBall (latticePoint z₀) r ⊆
      Metric.ball (latticePoint z₀) r from fun x hx => by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm (x - latticePoint z₀)).trans_lt hx)
  have hcube : ∀ y : Vec d, Bornology.IsBounded (cube y s) := fun y =>
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  have hSm' : S = (m : ℝ) * s := hSm
  have hball6 : ENNReal.ofReal ((m : ℝ) * s) * vecAvgLpNorm (2 * d : ℕ)
      (eBall (latticePoint z₀) (6 * ((m : ℝ) * s))) (dat.f ν) ≤
      ENNReal.ofReal (C₁ * m * substepD p n ν) := by
    refine hcubes (latticePoint z₀) s hs m hm ((2 * d : ℕ) : ℝ≥0∞)
      (by exact_mod_cast (show 1 ≤ 2 * d by omega)) (ENNReal.natCast_ne_top _) (dat.f ν)
      (hf _ (hball _)) (substepD p n ν) (trialCap_substepD_pos p n ν).le fun k hk => ?_
    refine ⟨hf _ (hcube _), hin _ fun x hx i hi => ?_⟩
    have h := hx i hi
    change x i ∈ Ioo (latticePoint z₀ i + s / 2 * (k i : ℝ) - s / 2)
      (latticePoint z₀ i + s / 2 * (k i : ℝ) + s / 2) at h
    change x i ∈ Ioo ((z i : ℝ) - R' / 2) ((z i : ℝ) + R' / 2)
    change x i ∈ Ioo ((z₀ i : ℝ) + s / 2 * (k i : ℝ) - s / 2)
      ((z₀ i : ℝ) + s / 2 * (k i : ℝ) + s / 2) at h
    have hk' : |(k i : ℝ)| ≤ 12 * (m : ℝ) := by exact_mod_cast hk i
    have hshift : |s / 2 * (k i : ℝ)| ≤ 6 * ((m : ℝ) * s) := by
      rw [abs_mul, abs_of_pos (half_pos hs)]
      exact (mul_le_mul_of_nonneg_left hk' (half_pos hs).le).trans_eq (by ring)
    have h1 := abs_le.mp hshift
    have h2 := abs_le.mp (hz' i)
    rw [hSm'] at h2 hR'
    have hmS : 0 ≤ (m : ℝ) * s := (mul_pos (zero_lt_one.trans_le hmr) hs).le
    exact ⟨by linarith only [h.1, h1.1, h2.1, hR', hsS, hmS],
      by linarith only [h.2, h1.2, h2.2, hR', hsS, hmS]⟩
  rw [← hSm', ← hlm] at hball6
  have hf6 : VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) (dat.f ν) := hf _ (hball _)
  obtain ⟨-, hgrad⟩ := hbounds E η Λ n σ Pm st ω hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
    (latticePoint z₀) S hS (dat.f ν) hf6 (trialCap_residual_ae_zero_on_holes hdat hν)
    (dat.phi ν z₀) (dat.dphi ν z₀) ((hdat.2.2.2.2.1 ν hν).1 z₀).1
  calc ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S))
        (vecIndicator (Vext p st.labels) fun x =>
          dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z₀ x))
      ≤ ENNReal.ofReal S * (ENNReal.ofReal Cb * vecAvgLpNorm (2 * d : ℕ)
          (eBall (latticePoint z₀) (6 * S)) (dat.f ν)) := mul_le_mul_right hgrad _
    _ = ENNReal.ofReal Cb * (ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ)
          (eBall (latticePoint z₀) (6 * S)) (dat.f ν)) := by ring
    _ ≤ ENNReal.ofReal Cb * ENNReal.ofReal (C₁ * substepRatio p n ν * substepD p n ν) :=
        mul_le_mul_right hball6 _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hCb.le]; congr 1; ring

end IsotropicDrift.Construction

end

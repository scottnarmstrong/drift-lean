/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FillSplit
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# From the unnormalized fill estimates to volume-normalized norms

The fill estimate `(c)` of `p.fill` is stated for unnormalized norms on the cube `Ω`; the
hypotheses (S2) and the conclusion of `l.S` use `underline L^p`, the norm for
`|Q|⁻¹ • volume.restrict Q`, which differs from the unnormalized one by the factor
`|Q|^{-1/p}`. Both sides of the estimate scale by the same factor.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

theorem avgLpNorm_eq_smul_eLpNorm {t : ℝ≥0∞} (ht : t ≠ ⊤) {Q : Set (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    avgLpNorm t Q f = ((volume Q)⁻¹ ^ (1 / t).toReal) • eLpNorm f t (volume.restrict Q) :=
  eLpNorm_smul_measure_of_ne_top ht f _ hf

theorem aesm_vecEuclideanNorm_indicator {Ω S : Set (Vec d)} (hS : MeasurableSet S) {t : ℝ≥0∞}
    {G : Vec d → Vec d} (hG : VecMemLp t Ω G) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (S.indicator G x)) (volume.restrict Ω) := by
  have hm := (GradMemLpOn.memLp_vecEuclideanNorm
    (show GradMemLpOn Ω t G from hG)).aestronglyMeasurable
  simp_rw [vecEuclideanNorm_indicator]
  exact hm.indicator hS

/-- The splitting estimate in volume-normalized norms. -/
theorem fill_split_avg (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ}
    {I : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n I Q)
    (hpos : ∀ β ∈ I, 0 < β.radius) (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤)
    (hmeas : FillMeas L Ls I Q) {S : Set (Vec d)} (hS : MeasurableSet S) (hSQ : S ⊆ Q)
    (hcl : closure (fillBalls I 9) ⊆ S) {Y : Vec d → Vec d} (hY : VecMemLp 2 Q Y)
    (hY' : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q ((S \ fillBalls I 6).indicator Y)) :
    avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (fun x => vecEuclideanNorm (S.indicator (L I Q Y) x)) +
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
        (fun x => vecEuclideanNorm (S.indicator (Ls I Q Y) x)) ≤
    ENNReal.ofReal (κ.C ^ (n + 1)) * avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm ((S \ fillBalls I 6).indicator Y x)) := by
  obtain ⟨-, -, -, h⟩ := fill_split hd hspec hst hI hpos hQ hfin hmeas hS hSQ hcl hY hY'
  have ht : ((4 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hYd := fillDomL_of_two hd hfin hY
  obtain ⟨hL, hLs⟩ := hmeas Y hYd
  rw [avgLpNorm_eq_smul_eLpNorm ht (aesm_vecEuclideanNorm_indicator hS hL),
    avgLpNorm_eq_smul_eLpNorm ht (aesm_vecEuclideanNorm_indicator hS hLs),
    avgLpNorm_eq_smul_eLpNorm ht (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn Q _ _ from hY')).aestronglyMeasurable,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_add, mul_left_comm]
  exact mul_le_mul_right h _

end IsotropicDrift.Construction

end

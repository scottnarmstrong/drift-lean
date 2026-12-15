/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.NormTransfer
public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
import IsotropicDrift.Proofs.Fill.DualSupport
import IsotropicDrift.Proofs.Fill.ComponentGeometry

/-!
# Membership and normalized bounds for the localized fills

The paper, Section 12 (`e.S.flat`, `e.S.V`): the localized fills of a
field `Y` on a region `S ⊇ closure H(9)` are in `L^{4d}(Q)` and their normalized `L^{4d}` norms
are bounded by `C^{n+1}` times a bound for `‖1_{S∖H(6)} Y‖`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

/-- The normalized norm is finite exactly when the unnormalized one is. -/
theorem eLpNorm_lt_top_of_avgLpNorm_lt_top {t : ℝ≥0∞} (ht : t ≠ ⊤) {Q : Set (Vec d)}
    (hQ0 : volume Q ≠ 0) (hfin : volume Q ≠ ⊤) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Q)) (h : avgLpNorm t Q f < ⊤) : eLpNorm f t (volume.restrict Q) < ⊤ := by
  rw [avgLpNorm_eq_smul_eLpNorm ht hf] at h
  by_contra hcon
  have htop : eLpNorm f t (volume.restrict Q) = ⊤ := not_lt_top_iff.mp hcon
  rw [htop, smul_eq_mul] at h
  have hc : ((volume Q)⁻¹ ^ (1 / t).toReal) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.mpr hfin) (ENNReal.inv_ne_top.mpr hQ0)).ne'
  exact h.ne (ENNReal.mul_top hc)

/-- The localized fills of `Y` on `S` lie in `L^{4d}(Q)` with normalized norms at most `C^{n+1}`
times a bound for `1_{S∖H(6)} Y`. -/
theorem fill_split_avg_bound (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n I Q)
    (hpos : ∀ β ∈ I, 0 < β.radius) (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0)
    (hfin : volume Q ≠ ⊤) (hmeas : FillMeas L Ls I Q) {S : Set (Vec d)} (hS : MeasurableSet S)
    (hSQ : S ⊆ Q) (hcl : closure (fillBalls I 9) ⊆ S) {Y : Vec d → Vec d} (hY : VecMemLp 2 Q Y)
    {Λ : ℝ} (hΛ : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm ((S \ fillBalls I 6).indicator Y x)) ≤ ENNReal.ofReal Λ) :
    VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q (S.indicator (L I Q Y)) ∧
    VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q (S.indicator (Ls I Q Y)) ∧
    avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (fun x => vecEuclideanNorm (S.indicator (L I Q Y) x)) ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Λ ∧
    avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q (fun x => vecEuclideanNorm (S.indicator (Ls I Q Y) x)) ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Λ := by
  have hS6 : MeasurableSet (S \ fillBalls I 6) := hS.diff (isOpen_fillBalls I 6).measurableSet
  have ht : ((4 * d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hY'2 : VecMemLp 2 Q ((S \ fillBalls I 6).indicator Y) := fillVecMemLp_indicator hS6 hY
  have hY'4 : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Q ((S \ fillBalls I 6).indicator Y) := by
    refine vecMemLp_of_vecLpNorm_lt_top hY'2 ?_
    have hm := (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn Q 2 ((S \ fillBalls I 6).indicator Y) from hY'2)).aestronglyMeasurable
    exact eLpNorm_lt_top_of_avgLpNorm_lt_top ht hQ0 hfin hm
      (lt_of_le_of_lt hΛ ENNReal.ofReal_lt_top)
  obtain ⟨-, -, -, hs⟩ := fill_split hd hspec hst hI hpos hQ hfin hmeas hS hSQ hcl hY hY'4
  obtain ⟨hLs2, hL2⟩ := fillLs_memLp_two hd hspec hst hI hfin hmeas hY
  have hrhs : ENNReal.ofReal (κ.C ^ (n + 1)) * vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      ((S \ fillBalls I 6).indicator Y) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (vecLpNorm_lt_top_of_vecMemLp hY'4)
  have havg := fill_split_avg hd hspec hst hI hpos hQ hfin hmeas hS hSQ hcl hY hY'4
  have hav : ENNReal.ofReal (κ.C ^ (n + 1)) * avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm ((S \ fillBalls I 6).indicator Y x)) ≤
      ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Λ := mul_le_mul_right hΛ _
  exact ⟨vecMemLp_of_vecLpNorm_lt_top (fillVecMemLp_indicator hS hL2)
      (lt_of_le_of_lt (le_self_add.trans hs) hrhs),
    vecMemLp_of_vecLpNorm_lt_top (fillVecMemLp_indicator hS hLs2)
      (lt_of_le_of_lt (le_add_self.trans hs) hrhs),
    le_self_add.trans (havg.trans hav), le_add_self.trans (havg.trans hav)⟩

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundSkewOperator
import IsotropicDrift.Foundations.DeRham.RayKernel

/-!
# The Costabel–McIntosh operator `R_{B*}` on a ball

Section 8 (`p.sweep`, homotopies): for a ball `B* = B_s(x*)` and a fixed density
`φ ∈ C_c^∞(B_{1/4})` of unit mass, `R_{B*} F = -∫ φ_{B*}(y) ∫_1^∞ K_F dt dy`, where `φ_{B*}` is the
mass-one dilation of `φ` to `B_{s/4}(x*)`. Here the operator is written in the source variable
`z = y + t (x - y)` of Costabel–McIntosh (1.2): `bogovskiiR`, the map `roundHomotopy` with the
density `scaledRoundDensity x* s φ`.

* `exists_bogovskiiR` : the mapping properties for `F ∈ L^{2d}(B*)`;
* `bogovskiiR_eq_zero_of_notMem_convexHull` : `R_{B*}F` vanishes off the convex hull of `S ∪ B̄_{s/4}(x*)`
  if `F` vanishes off `S`;
* `enorm_bogovskiiR_le` : the kernel bound `|R_{B*}F(x)| ≤ C ∫_{B*} |x-z|^{1-d} |F(z)| dz`, `C = C(d, φ)`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- `R_{B*}F` for `B* = B_R(c)` and the density `φ_{B*}` obtained from `θ`: the skew matrix field
`R_{B*}F(x)_{ij} = ∫_{B*} (K_i(x, z) F_j(z) - K_j(x, z) F_i(z)) dz`. -/
noncomputable def bogovskiiR (c : Vec d) (R : ℝ) (θ : Vec d → ℝ) (F : Vec d → Vec d)
    (x : Vec d) : Mat d :=
  roundHomotopy c R (scaledRoundDensity c R θ) F x

/-- **Bogovskiĭ operator on `L^{2d}`.** For every ball `B* = B_R(c)`, `R_{B*}` maps `L^{2d}(B*)`
continuously to the skew fields that vanish outside the ball, lie in `W^{1,2d}_0(B*)`, satisfy
`‖∇ R_{B*}F‖_{2d} ≤ C (‖F_i‖_{2d} + ‖F_j‖_{2d})` with `C = C(d, θ)` independent of the ball, and have
column divergence `F` when `F` is solenoidal on `ℝ^d` (zero extension). -/
theorem exists_bogovskiiR (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1)
    (hθ₁ : (∫ x, θ x) = 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {F : Vec d → Vec d}, (∀ i : Fin d, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d)) (volumeOn U)) →
      Continuous (bogovskiiR c R θ F) ∧ (∀ x ∉ U, bogovskiiR c R θ F x = 0) ∧
      (DeRham.is_solenoidal (U.indicator F) →
        DeRham.has_column_divergence (bogovskiiR c R θ F) (U.indicator F)) ∧
      ∃ H : Fin d → Fin d → W1pFunction U (ENNReal.ofReal (2 * d)),
        (∀ i j, (H i j).HasSupportedSmoothApproximation) ∧
        (∀ i j, (⇑(H i j) : Vec d → ℝ) =ᵐ[volumeOn U] fun x => bogovskiiR c R θ F x i j) ∧
        ∀ i j k, eLpNorm (fun x => (H i j).grad x k) (ENNReal.ofReal (2 * d)) (volumeOn U) ≤
          C * (eLpNorm (fun x => F x i) (ENNReal.ofReal (2 * d)) (volumeOn U) +
            eLpNorm (fun x => F x j) (ENNReal.ofReal (2 * d)) (volumeOn U)) := by
  have hd' : (d : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    linarith
  exact exists_scaledRoundSkewOperator hd hd' hθ hθc hθs hθ₁

theorem support_scaledRoundDensity_subset {θ : Vec d → ℝ}
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) (1 / 4)) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    Function.support (scaledRoundDensity c R θ) ⊆ euclideanBall c (R / 4) := by
  intro y hy
  have h1 : θ (R⁻¹ • (y - c)) ≠ 0 := by
    intro h; apply hy; simp [scaledRoundDensity, h]
  have h2 := hθs (subset_tsupport _ h1)
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num), sub_zero, vecEuclideanNorm_smul,
    abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR] at h2
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)]
  linarith

/-- **Support rule.** If `F` vanishes off `S`, then `R_{B*}F` vanishes off the convex hull of
`S ∪ B̄_{R/4}(c)`. -/
theorem bogovskiiR_eq_zero_of_notMem_convexHull {θ : Vec d → ℝ}
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) (1 / 4)) (c : Vec d) {R : ℝ} (hR : 0 < R)
    {F : Vec d → Vec d} {S : Set (Vec d)} (hF : ∀ z ∉ S, F z = 0) {x : Vec d}
    (hx : x ∉ convexHull ℝ (S ∪ euclideanClosedBall c (R / 4))) :
    bogovskiiR c R θ F x = 0 := by
  unfold bogovskiiR
  rw [roundHomotopy_eq_skewHomotopy_indicator]
  refine DeRham.skewHomotopy_eq_zero_of_notMem_segmentRegion _ _ fun ⟨y, hy, z, hz, hseg⟩ => hx ?_
  have hy' : y ∈ euclideanClosedBall c (R / 4) :=
    euclideanBall_subset_euclideanClosedBall _ _ (support_scaledRoundDensity_subset hθs c hR hy)
  have hz' : z ∈ S := by
    by_contra hzS
    exact hz (by simp [Set.indicator, hF z hzS])
  have hy2 : y ∈ S ∪ euclideanClosedBall c (R / 4) := Or.inr hy'
  have hz2 : z ∈ S ∪ euclideanClosedBall c (R / 4) := Or.inl hz'
  exact segment_subset_convexHull hy2 hz2 hseg

/-- **Kernel bound.** `|R_{B*}F(x)_{ij}| ≤ C ∫_{B*} |x - z|^{1-d} |F(z)| dz`, `C = C(d, θ)`
independent of the ball (the integral is a Lebesgue integral in `[0, ∞]`). -/
theorem enorm_bogovskiiR_le (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ (F : Vec d → Vec d) (x : Vec d)
      (i j : Fin d), ‖bogovskiiR c R θ F x i j‖ₑ ≤ ENNReal.ofReal C *
        ∫⁻ z in euclideanBall c R,
          ENNReal.ofReal ((vecEuclideanNorm (x - z) ^ (d - 1))⁻¹ * vecEuclideanNorm (F z)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨M, hM⟩ := hθ.bounded_above_of_compact_support hθc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨4 * 4 ^ (k + 1) * M, by positivity, fun c R hR F x i j => ?_⟩
  have hdens0 : ∀ y ∉ euclideanBall c R, scaledRoundDensity c R θ y = 0 := by
    intro y hy
    have : R⁻¹ • (y - c) ∉ euclideanBall (0 : Vec (k + 2)) 1 := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos, sub_zero, vecEuclideanNorm_smul,
        abs_of_pos (inv_pos.mpr hR), not_lt, le_inv_mul_iff₀ hR, mul_one]
      by_contra hlt
      exact hy ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr (not_le.mp hlt))
    have h0 : θ (R⁻¹ • (y - c)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => this (hθs h)
    simp [scaledRoundDensity, h0]
  have hdensM : ∀ y, |scaledRoundDensity c R θ y| ≤ M / R ^ (k + 2) := by
    intro y
    have := hM (R⁻¹ • (y - c))
    rw [Real.norm_eq_abs] at this
    simp only [scaledRoundDensity, abs_mul, abs_inv, abs_pow, abs_of_pos hR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hdenscont : Continuous (scaledRoundDensity c R θ) := by
    unfold scaledRoundDensity
    fun_prop
  by_cases hx : x ∈ euclideanBall c R
  swap
  · have : bogovskiiR c R θ F x i j = 0 := by
      simp only [bogovskiiR, roundHomotopy]
      exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
        rw [roundHomotopyKernel_eq_zero_of_notMem_ball hR hdens0 hx hz]; simp
    simp [this]
  change ‖∫ z in euclideanBall c R, _‖ₑ ≤ _
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ z ∂(volume.restrict (euclideanBall c R)), z ≠ x := by
    exact ae_restrict_of_ae ((Set.countable_singleton x).ae_notMem volume)
  filter_upwards [hae, ae_restrict_mem (measurableSet_euclideanBall c R)] with z hzx hz
  have hKn := vecEuclideanNorm_roundHomotopyKernel_le hdenscont hR hdens0 hdensM hx hz hzx.symm
  set K := roundHomotopyKernel (scaledRoundDensity c R θ) x z with hK
  have hn : 0 < vecEuclideanNorm (x - z) ^ (k + 1) := by
    have : 0 < vecEuclideanNorm (x - z) :=
      vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
    positivity
  have hKi := abs_apply_le_vecEuclideanNorm K i
  have hKj := abs_apply_le_vecEuclideanNorm K j
  have hFi := abs_apply_le_vecEuclideanNorm (F z) i
  have hFj := abs_apply_le_vecEuclideanNorm (F z) j
  have hKb : vecEuclideanNorm K ≤ 2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1) := hKn
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hFn := vecEuclideanNorm_nonneg (F z)
  have hKn0 := vecEuclideanNorm_nonneg K
  calc |K i * F z j - K j * F z i| ≤ |K i| * |F z j| + |K j| * |F z i| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ vecEuclideanNorm K * vecEuclideanNorm (F z) + vecEuclideanNorm K * vecEuclideanNorm (F z) := by
        gcongr
    _ ≤ 2 * (2 * 4 ^ (k + 1) * M / vecEuclideanNorm (x - z) ^ (k + 1)) * vecEuclideanNorm (F z) := by
        nlinarith
    _ = 4 * 4 ^ (k + 1) * M * ((vecEuclideanNorm (x - z) ^ (k + 1))⁻¹ * vecEuclideanNorm (F z)) := by
        field_simp
        ring

end IsotropicDrift.Foundations.NeumannForms

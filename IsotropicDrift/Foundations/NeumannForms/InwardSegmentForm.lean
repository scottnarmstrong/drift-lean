/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardDivergence
public import IsotropicDrift.Foundations.NeumannForms.InwardRound
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2

/-!
# The `(y, t)`-form of `I_{B*}`

Section 8 (`p.sweep`, homotopies): the paper writes `I_{B*}F(x) = ∫ φ_{B*}(y) ∫_0^1 K_F(x,y,t) dt dy`,
`K_F = t^{d-2} [(x - y) ⊗ F(z_t) - F(z_t) ⊗ (x - y)]`, `z_t = y + t (x - y)`. Here the scalar parts
`∫ φ(y) ∫_0^1 t^{d-2} (x - y)_i f(z_t) dt dy` of this formula are shown to agree almost everywhere on the
ball with the source-variable operator `inwardScalar` for every bounded continuous `f` (and then, by the
paper's approximation argument, `I_{B*}` on `L^{2d}` is the continuous extension of the `(y,t)`-formula).
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Pointwise

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

/-- The scalar `(y, t)`-formula: `∫ θ(y) ∫_0^1 t^{d-2} (x - y)_i f(y + t (x - y)) dt dy`. -/
@[expose] noncomputable def inwardSegmentScalar (θ : Vec d → ℝ) (i : Fin d) (f : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  ∫ y, θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x i - y i) * f (y + t • (x - y)))

/-- The substitution `t = 1 - s`. -/
theorem inwardSegmentScalar_eq_segInt (θ : Vec d → ℝ) (i : Fin d) (f : Vec d → ℝ) (x : Vec d) :
    inwardSegmentScalar θ i f x =
      -∫ y, θ y * ((y i - x i) * segInt (inwardTime d) f x y) := by
  unfold inwardSegmentScalar
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have h1 : (∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x i - y i) * f (y + t • (x - y)))) =
      ∫ t in (0 : ℝ)..1, t ^ (d - 2) * ((x i - y i) * f (y + t • (x - y))) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
  have h2 : (∫ t in (0 : ℝ)..1, t ^ (d - 2) * ((x i - y i) * f (y + t • (x - y)))) =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 2) * ((x i - y i) * f (x + s • (y - x))) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t : ℝ => t ^ (d - 2) * ((x i - y i) * f (y + t • (x - y)))) 1
    simp only [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have e : y + (1 - s) • (x - y) = x + s • (y - x) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    simp only [e]
  rw [h1, h2]
  unfold segInt inwardTime
  have e1 : (∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 2) * ((x i - y i) * f (x + s • (y - x)))) =
      (x i - y i) * ∫ s in (0 : ℝ)..1, (1 - s) ^ (d - 2) * f (x + s • (y - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [e1]
  ring

/-- **The `(y, t)`-formula and the source-variable operator agree** almost everywhere on the unit ball,
for every bounded continuous `f`. -/
theorem inwardScalar_ae_eq_segment (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (i : Fin d)
    {f : Vec d → ℝ} (hf : Continuous f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) :
    ∀ᵐ x ∂volume, x ∈ euclideanBall (0 : Vec d) 1 →
      inwardScalar 0 1 θ i f x = inwardSegmentScalar θ i f x := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : (d : ℝ) < 2 * d := by linarith
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hBo : IsOpen B := isOpen_euclideanBall _ _
  have hBm : MeasurableSet B := hBo.measurableSet
  have hfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  have hac := continuous_inwardTime d
  have ha1 := abs_inwardTime_le d
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  have hθm := hθ.continuous.measurable
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : Integrable (fun y => θ y * y i) :=
    (hθ.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hθc.mul_right
  have hfq : MemLp f (ENNReal.ofReal (2 * d)) (volumeOn B) :=
    MemLp.of_bound hf.aestronglyMeasurable Bf (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hBf x)
  obtain ⟨A, hA, hmem⟩ := memLp_inwardScalar hd hθ.continuous hθs hM' hqd i
  set Ψ : Vec d → ℝ := fun x => ∫ y, θ y * ((y i - x i) * segInt (inwardTime d) f x y) with hΨ
  have hseg : ∀ x, inwardSegmentScalar θ i f x = -Ψ x := fun x =>
    inwardSegmentScalar_eq_segInt θ i f x
  set S := inwardScalar 0 1 θ i f with hS
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) :=
    ENNReal.one_le_ofReal.mpr (by linarith)
  have hSint : IntegrableOn S B := (hmem hfq).integrable hq1
  -- the decomposition of `Ψ`
  set P₁ : Vec d → ℝ := fun x => ∫ y, (θ y * y i) * segInt (inwardTime d) f x y with hP₁
  set P₂ : Vec d → ℝ := fun x => ∫ y, θ y * segInt (inwardTime d) f x y with hP₂
  have hΨd : ∀ x, Ψ x = P₁ x - x i * P₂ x := fun x => by
    have e1 := integrable_inner_segInt hac ha1 hf (B := Bf) hBf hθyi x
    have e2 := integrable_inner_segInt hac ha1 hf (B := Bf) hBf hθi x
    simp only [hΨ, hP₁, hP₂]
    rw [← integral_const_mul, ← integral_sub e1 (e2.const_mul _)]
    congr 1
    funext y
    ring
  have hP₁m : StronglyMeasurable P₁ :=
    stronglyMeasurable_integral_inner_segInt hac hf (hθm.mul (measurable_pi_apply i))
  have hP₂m : StronglyMeasurable P₂ := stronglyMeasurable_integral_inner_segInt hac hf hθm
  have hΨm : AEStronglyMeasurable Ψ volume := by
    have : Ψ = fun x => P₁ x - x i * P₂ x := funext hΨd
    rw [this]
    exact (hP₁m.aestronglyMeasurable).sub ((continuous_apply i).aestronglyMeasurable.mul
      hP₂m.aestronglyMeasurable)
  have hΨint : IntegrableOn Ψ B := by
    refine Measure.integrableOn_of_bounded (M := ((∫ y, |θ y * y i|) * Bf) +
      (∫ y, |θ y|) * Bf) (measure_ne_top_of_subset (subset_refl _)
        (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne)
      hΨm ?_
    filter_upwards [ae_restrict_mem hBm] with x hx
    have hx' : |x i| ≤ 1 := by
      have := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hx
      rw [sub_zero] at this
      exact (abs_apply_le_vecEuclideanNorm x i).trans this.le
    have b1 := abs_integral_inner_segInt_le hac ha1 hf hBf hθyi x
    have b2 := abs_integral_inner_segInt_le hac ha1 hf hBf hθi x
    rw [Real.norm_eq_abs, hΨd x]
    calc |P₁ x - x i * P₂ x| ≤ |P₁ x| + |x i| * |P₂ x| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul]
      _ ≤ _ := by
          have h2 : |x i| * |P₂ x| ≤ 1 * ((∫ y, |θ y|) * Bf) :=
            mul_le_mul hx' b2 (abs_nonneg _) zero_le_one
          have h1 : |P₁ x| ≤ (∫ y, |θ y * y i|) * Bf := b1
          linarith
  have hDint : LocallyIntegrableOn (fun x => S x + Ψ x) B volume :=
    (hSint.add hΨint).locallyIntegrableOn
  have key := hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDint (fun G hG hGc hGs => ?_)
  · filter_upwards [key] with x hx hxB
    have := hx hxB
    rw [hseg x]
    linarith
  · obtain ⟨BG, hBG⟩ := hG.continuous.bounded_above_of_compact_support hGc
    have hGzero : ∀ x, x ∉ B → G x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hGs h))
    have hsupp : ∀ {F : Vec d → ℝ}, IntegrableOn F B → (∀ x, x ∉ B → F x = 0) → Integrable F :=
      fun hF hz => (integrableOn_iff_integrable_of_support_subset (s := B)
        (fun x hx => by by_contra h; exact hx (hz x h))).mp hF
    have iGS : Integrable (fun x => G x * S x) volume :=
      hsupp ((hSint.mul_bdd hG.continuous.aestronglyMeasurable (ae_of_all _ hBG)).congr
        (ae_of_all _ fun x => mul_comm _ _)) (fun x hx => by rw [hGzero x hx, zero_mul])
    have iGΨ : Integrable (fun x => G x * Ψ x) volume :=
      hsupp ((hΨint.mul_bdd hG.continuous.aestronglyMeasurable (ae_of_all _ hBG)).congr
        (ae_of_all _ fun x => mul_comm _ _)) (fun x hx => by rw [hGzero x hx, zero_mul])
    have hdual := integral_mul_inwardScalar hd hθ hθc hθs hqd i hG hGc hGs hfq
    have hseg' : ∀ φ' : Vec d → ℝ, tsupport φ' ⊆ B → HasCompactSupport φ' → True := fun _ _ _ => trivial
    have hCs : tsupport (fun x => weightedAffineCurrent (inwardTime d) G θ x i) ⊆ B :=
      (hasCompactSupport_weightedAffineCurrent_apply_of_segments (inwardTime d) hGc hθc
        (fun y hy z hz => (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).convex.segment_subset
          (hθs hy) (hGs hz)) i).2
    have hCzero : ∀ x, x ∉ B → weightedAffineCurrent (inwardTime d) G θ x i = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (f := fun x => weightedAffineCurrent (inwardTime d) G θ x i)
        (fun h => hx (hCs h))
    have hpair := integral_weightedAffineCurrent_mul hac ha1 hG.continuous.measurable
      (hG.continuous.integrable_of_hasCompactSupport hGc) hθm hθi i
      ((hG.continuous.mul (continuous_apply i)).integrable_of_hasCompactSupport hGc.mul_right)
      hθyi hf hBf
    have hsetint : (∫ z in B, f z * weightedAffineCurrent (inwardTime d) G θ z i) =
        ∫ z, f z * weightedAffineCurrent (inwardTime d) G θ z i :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hCzero x hx, mul_zero])
    simp only [smul_eq_mul]
    simp_rw [mul_add]
    rw [integral_add iGS iGΨ, hdual, hsetint]
    have : (∫ z, f z * weightedAffineCurrent (inwardTime d) G θ z i) = ∫ z, G z * Ψ z := by
      rw [← hpair]
      congr 1
      funext z
      ring
    rw [this]
    ring

/-- The `(y, t)`-formula of the paper for the skew potential:
`∫ θ(y) ∫_0^1 t^{d-2} [(x-y)_i F_j(z_t) - F_i(z_t) (x-y)_j] dt dy`, `z_t = y + t (x - y)`. -/
@[expose] noncomputable def inwardSegment (θ : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) : Mat d :=
  fun i j => ∫ y, θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
    ((x i - y i) * F (y + t • (x - y)) j - F (y + t • (x - y)) i * (x j - y j))

/-- The `(y, t)`-formula of the paper and the source-variable potential agree almost everywhere on the
ball for fields with bounded continuous components. -/
theorem inwardHomotopy_ae_eq_segment (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1)
    {F : Vec d → Vec d} (hF : ∀ i, Continuous (fun x => F x i)) {BF : ℝ}
    (hBF : ∀ x i, |F x i| ≤ BF) (i j : Fin d) :
    ∀ᵐ x ∂volume, x ∈ euclideanBall (0 : Vec d) 1 →
      inwardHomotopy 0 1 θ F x i j = inwardSegment θ F x i j := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : (d : ℝ) < 2 * d := by linarith
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  have hFq : ∀ i, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
      (volumeOn (euclideanBall (0 : Vec d) 1)) := fun i =>
    haveI : IsFiniteMeasure (volumeOn (euclideanBall (0 : Vec d) 1)) := isFiniteMeasure_restrict.mpr
      (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
    MemLp.of_bound (hF i).aestronglyMeasurable BF (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hBF x i)
  have h1 := inwardScalar_ae_eq_segment hd hθ hθc hθs i (hF j) (fun x => hBF x j)
  have h2 := inwardScalar_ae_eq_segment hd hθ hθc hθs j (hF i) (fun x => hBF x i)
  filter_upwards [h1, h2] with x hx1 hx2 hxB
  rw [inwardHomotopy_eq_scalar_sub hd hθ.continuous hθs hM' hFq hxB i j, hx1 hxB, hx2 hxB]
  unfold inwardSegmentScalar inwardSegment
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : ∀ k : Fin d, Integrable (fun y => θ y * y k) := fun k =>
    (hθ.continuous.mul (continuous_apply k)).integrable_of_hasCompactSupport hθc.mul_right
  have hcont : ∀ (k l : Fin d) (y : Vec d), Continuous (fun t : ℝ =>
      t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l)) := fun k l y => by
    have := hF l
    fun_prop
  have hint : ∀ k l : Fin d, Integrable (fun y => θ y * ∫ t in Ioc (0 : ℝ) 1,
      t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l)) := by
    intro k l
    have hmeas : AEStronglyMeasurable (fun y => ∫ t in Ioc (0 : ℝ) 1,
        t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l)) volume := by
      have hc : Continuous (fun p : Vec d × ℝ =>
          p.2 ^ (d - 2) * ((x k - p.1 k) * F (p.1 + p.2 • (x - p.1)) l)) := by
        have := hF l
        fun_prop
      exact (hc.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (0 : ℝ) 1))).aestronglyMeasurable
    refine Integrable.mono' (g := fun y => BF * (|x k| * |θ y| + |θ y * y k|))
      ((((hθi.abs).const_mul _).add (hθyi k).abs).const_mul BF) (hθ.continuous.aestronglyMeasurable.mul
        hmeas) (ae_of_all _ fun y => ?_)
    have hBF0 : 0 ≤ BF := (abs_nonneg _).trans (hBF 0 l)
    have h1 : ‖∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l)‖ ≤
        |x k - y k| * BF := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
        (f := fun t => t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l))
        (C := |x k - y k| * BF) (by simp) (fun t ht => ?_)
      · simpa using this
      · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have ht0 : |t ^ (d - 2)| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (by rw [abs_of_pos ht.1]; exact ht.2)
        calc |t ^ (d - 2)| * (|x k - y k| * |F (y + t • (x - y)) l|)
            ≤ 1 * (|x k - y k| * BF) :=
              mul_le_mul ht0 (mul_le_mul_of_nonneg_left (hBF _ _) (abs_nonneg _)) (by positivity)
                zero_le_one
          _ = _ := one_mul _
    rw [norm_mul, Real.norm_eq_abs]
    calc |θ y| * ‖∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x k - y k) * F (y + t • (x - y)) l)‖
        ≤ |θ y| * (|x k - y k| * BF) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ BF * (|x k| * |θ y| + |θ y * y k|) := by
          have : |x k - y k| ≤ |x k| + |y k| := abs_sub _ _
          rw [abs_mul]
          nlinarith [abs_nonneg (θ y), abs_nonneg (y k), abs_nonneg (x k), mul_nonneg (abs_nonneg (θ y)) hBF0]
  have hsplit : ∀ y : Vec d, (∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
      ((x i - y i) * F (y + t • (x - y)) j - F (y + t • (x - y)) i * (x j - y j))) =
      (∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x i - y i) * F (y + t • (x - y)) j)) -
      ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) * ((x j - y j) * F (y + t • (x - y)) i) := by
    intro y
    rw [← integral_sub (hcont i j y).integrableOn_Ioc (hcont j i y).integrableOn_Ioc]
    congr 1
    funext t
    ring
  simp_rw [hsplit, mul_sub]
  rw [integral_sub (hint i j) (hint j i)]

/-- Dilation covariance of the `(y, t)`-formula. -/
theorem inwardSegment_scaledRoundDensity (c : Vec d) {R : ℝ} (hR : 0 < R) (θ : Vec d → ℝ)
    (F : Vec d → Vec d) (x : Vec d) (i j : Fin d) :
    inwardSegment (scaledRoundDensity c R θ) F (R • x + c) i j =
      R * inwardSegment θ (fun y => F (R • y + c)) x i j := by
  unfold inwardSegment
  have h := DGNM.setIntegral_comp_affineScale c hR (Set.univ : Set (Vec d))
    (fun y => scaledRoundDensity c R θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
      (((R • x + c) i - y i) * F (y + t • ((R • x + c) - y)) j -
        F (y + t • ((R • x + c) - y)) i * ((R • x + c) j - y j)))
  have hu : translateSet c (Set.univ : Set (Vec d)) = Set.univ := by
    ext z; rw [mem_translateSet_iff_sub_mem]; simp
  simp only [smul_set_univ₀ hR.ne', hu, Measure.restrict_univ] at h
  have hθ (w : Vec d) : scaledRoundDensity c R θ (R • w + c) = (R ^ d)⁻¹ * θ w := by
    simp only [scaledRoundDensity, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hray (y : Vec d) (t : ℝ) :
      R • y + c + t • (R • x + c - (R • y + c)) = R • (y + t • (x - y)) + c := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, smul_add, smul_comm t R (x - y)]
    abel
  have hcoord (y : Vec d) (k : Fin d) : (R • x + c) k - (R • y + c) k = R * (x k - y k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [hθ, hray, hcoord] at h
  have hRd : (R ^ d) ≠ 0 := pow_ne_zero d hR.ne'
  have hin : (∫ y : Vec d, (R ^ d)⁻¹ * θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
      (R * (x i - y i) * F (R • (y + t • (x - y)) + c) j -
        F (R • (y + t • (x - y)) + c) i * (R * (x j - y j)))) =
      (R ^ d)⁻¹ * R * ∫ y : Vec d, θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
        ((x i - y i) * F (R • (y + t • (x - y)) + c) j -
          F (R • (y + t • (x - y)) + c) i * (x j - y j)) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    have : (∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
        (R * (x i - y i) * F (R • (y + t • (x - y)) + c) j -
          F (R • (y + t • (x - y)) + c) i * (R * (x j - y j)))) =
        R * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
          ((x i - y i) * F (R • (y + t • (x - y)) + c) j -
            F (R • (y + t • (x - y)) + c) i * (x j - y j)) := by
      rw [← integral_const_mul]
      congr 1
      funext t
      ring
    rw [this]
    ring
  rw [hin] at h
  change inwardSegment (scaledRoundDensity c R θ) F (R • x + c) i j = _
  unfold inwardSegment
  beta_reduce
  generalize (∫ y : Vec d, θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
    ((x i - y i) * F (R • (y + t • (x - y)) + c) j -
      F (R • (y + t • (x - y)) + c) i * (x j - y j))) = Sg at h ⊢
  generalize (∫ y : Vec d, scaledRoundDensity c R θ y * ∫ t in Ioc (0 : ℝ) 1, t ^ (d - 2) *
    (((R • x + c) i - y i) * F (y + t • (R • x + c - y)) j -
      F (y + t • (R • x + c - y)) i * ((R • x + c) j - y j))) = Gg at h ⊢
  field_simp at h
  linarith

/-- **The paper's `(y, t)`-formula for `I_{B*}`** agrees almost everywhere on `B* = B_R(c)` with the
source-variable potential `inwardHomotopy` for fields with bounded continuous components. -/
theorem inwardHomotopy_ae_eq_segment_round (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (c : Vec d) {R : ℝ} (hR : 0 < R)
    {F : Vec d → Vec d} (hF : ∀ i, Continuous (fun x => F x i)) {BF : ℝ}
    (hBF : ∀ x i, |F x i| ≤ BF) (i j : Fin d) :
    ∀ᵐ x ∂(volumeOn (euclideanBall c R)),
      inwardHomotopy c R (scaledRoundDensity c R θ) F x i j =
        inwardSegment (scaledRoundDensity c R θ) F x i j := by
  let T := fun y : Vec d => R • y + c
  let B := euclideanBall (0 : Vec d) 1
  have hU : translateSet c (R • B) = euclideanBall c R := by
    dsimp only [B]
    rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one]
  have hunit := inwardHomotopy_ae_eq_segment hd hθ hθc hθs (F := fun y => F (T y))
    (fun k => (hF k).comp (by fun_prop)) (fun x k => hBF _ k) i j
  have hunit' : ∀ᵐ y ∂(volumeOn B), inwardHomotopy 0 1 θ (fun y => F (T y)) y i j =
      inwardSegment θ (fun y => F (T y)) y i j := by
    rw [volumeOn, ae_restrict_iff' (measurableSet_euclideanBall _ _)]
    filter_upwards [hunit] with y hy hyB using hy hyB
  have h := DGNM.ae_comp_affineScale_iff c hR (V := B)
    (P := fun x => inwardHomotopy c R (scaledRoundDensity c R θ) F x i j =
      inwardSegment (scaledRoundDensity c R θ) F x i j)
  rw [hU] at h
  apply h.mp
  filter_upwards [hunit'] with y hy
  rw [inwardSegment_scaledRoundDensity c hR θ F y i j]
  have h1 : inwardHomotopy c R (scaledRoundDensity c R θ) F (R • y + c) i j =
      R * inwardHomotopy 0 1 θ (fun y => F (R • y + c)) y i j := by
    rw [inwardHomotopy_scaledRoundDensity c hR θ F y]
    rfl
  rw [h1, hy]

end IsotropicDrift.Foundations.NeumannForms

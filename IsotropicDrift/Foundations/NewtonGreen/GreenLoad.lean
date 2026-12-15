/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenColumn
public import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Green integration against an interior load

Section 9 of an earlier version. The weak kernel identities
pass to the load by Fubini, with integrability in both variables.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The Green potential of a scalar load restricted to the interior source ball. -/
def ballGreenPotential (c : Vec d) (R θ : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ p in euclideanBall c (θ * R), ballGreen c R x p * f p

/-- A closed interior source ball lies in the open solve ball. -/
theorem euclideanClosedBall_source_subset {c : Vec d} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) :
    euclideanClosedBall c (θ * R) ⊆ euclideanBall c R := by
  intro p hp
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR]
  exact ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)).mp hp).trans_lt
    (by simpa using mul_lt_mul_of_pos_right hθ' hR)

/-- An evaluation point and an interior source point are separated by less than the diameter. -/
theorem source_dist_lt_two_radius {c x p : Vec d} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (hθ' : θ < 1) (hx : x ∈ euclideanClosedBall c R)
    (hp : p ∈ euclideanClosedBall c (θ * R)) :
    vecEuclideanNorm (p - x) < 2 * R := by
  have hx' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mp hx
  have hp' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (euclideanClosedBall_source_subset hR hθ hθ' hp)
  have h := vecEuclideanNorm_add_le (p - c) (c - x)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at h
  linarith

/-- The smooth image is uniformly bounded on the closed evaluation ball and the interior source ball. -/
theorem exists_abs_ballGreenImage_le (c : Vec d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ euclideanClosedBall c R,
      ∀ p ∈ euclideanClosedBall c (θ * R), |ballGreenImage c R x p| ≤ M := by
  let K := euclideanClosedBall c R ×ˢ euclideanClosedBall c (θ * R)
  have hK : IsCompact K := (isCompact_euclideanClosedBall c hR.le).prod
    (isCompact_euclideanClosedBall c (mul_nonneg hθ.le hR.le))
  have hcont : ContinuousOn (fun z : Vec d × Vec d => |ballGreenImage c R z.1 z.2|) K := by
    intro z hz
    exact (contDiffAt_ballGreenImage_of_mem hR hz.1
      (euclideanClosedBall_source_subset hR hθ hθ' hz.2)).continuousAt.abs.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  exact ⟨max M 0, le_max_right _ _, fun x hx p hp =>
    (hM ⟨(x, p), ⟨hx, hp⟩, rfl⟩).trans (le_max_left _ _)⟩

private theorem column_mass_bound (hd : 3 ≤ d) (c : Vec d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ euclideanBall c (θ * R),
      IntegrableOn (fun x => ballGreen c R x p) (euclideanBall c R) ∧
      (∫ x in euclideanBall c R, |ballGreen c R x p|) ≤ M := by
  let B := euclideanBall c R
  let V := (volume B).toReal
  have hfin : volume B ≠ ⊤ := volume_euclideanBall_ne_top c hR.le
  let : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hfin.lt_top⟩
  obtain ⟨A, hA, hb⟩ := exists_abs_ballGreenImage_le c hR hθ hθ'
  have hc : ∀ p : Vec d, (∫ x in B, fundamental (x - p)) ≤
      R ^ 2 / (2 * ((d : ℝ) - 2)) +
        (newtonConst d / ((d : ℝ) - 2)) * R ^ (2 - (d : ℝ)) * V :=
    fun p => (integral_fundamental_set_le hd p hfin hR).2
  let N := R ^ 2 / (2 * ((d : ℝ) - 2)) +
    (newtonConst d / ((d : ℝ) - 2)) * R ^ (2 - (d : ℝ)) * V
  refine ⟨max N 0 + V * A, by positivity, ?_⟩
  intro p hp
  have hp' := euclideanBall_subset_euclideanClosedBall _ _ hp
  have hΓ := (integral_fundamental_set_le hd p hfin hR).1
  have him : IntegrableOn (fun x => ballGreenImage c R x p) B := by
    refine (integrable_const A).mono' ?_ ?_
    · exact ((measurable_ballGreenImage c R).comp
        (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
      exact hb x (euclideanBall_subset_euclideanClosedBall _ _ hx) p hp'
  refine ⟨hΓ.sub him, ?_⟩
  calc
    _ ≤ ∫ x in B, fundamental (x - p) + A := by
      apply integral_mono_ae (hΓ.sub him).abs (hΓ.add (integrable_const A))
      filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
      exact (abs_sub _ _).trans (add_le_add
        (abs_of_nonneg (fundamental_nonneg hd _)).le
        (hb x (euclideanBall_subset_euclideanClosedBall _ _ hx) p hp'))
    _ ≤ _ := by
      rw [integral_add hΓ (integrable_const A), setIntegral_const]
      change (∫ x in B, fundamental (x - p)) + V * A ≤ max N 0 + V * A
      exact add_le_add ((hc p).trans (le_max_left _ _)) le_rfl

/-- On a region inside an interior source ball, Green columns have uniformly bounded mass. -/
theorem ballGreen_column_mass (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {A : Set (Vec d)}
    (hA : A ⊆ euclideanBall c (θ * R)) :
    ∃ M : ℝ, ∀ y ∈ A, IntegrableOn (fun x => ballGreen c R x y) A ∧
      (∫ x in A, |ballGreen c R x y|) ≤ M := by
  obtain ⟨M, _, hcol⟩ := column_mass_bound hd c hR hθ hθ'
  have hsub := hA.trans ((euclideanBall_subset_euclideanClosedBall _ _).trans
    (euclideanClosedBall_source_subset hR hθ hθ'))
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨hi, hb⟩ := hcol y (hA hy)
  exact ⟨hi.mono_set hsub, (integral_mono_measure (Measure.restrict_mono_set volume hsub)
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs).trans hb⟩

private theorem swap_load {B S : Set (Vec d)} {K : Vec d × Vec d → ℝ}
    (hSm : MeasurableSet S) (hK : Measurable K) {M : ℝ}
    (hcol : ∀ p ∈ S, IntegrableOn (fun x => K (x, p)) B ∧
      (∫ x in B, |K (x, p)|) ≤ M)
    {f b : Vec d → ℝ} (hf : IntegrableOn f S) (hb : Continuous b)
    (hbc : HasCompactSupport b) :
    (∫ x in B, (∫ p in S, K (x, p) * f p) * b x) =
      ∫ p in S, (∫ x in B, K (x, p) * b x) * f p := by
  let μ := volume.restrict B
  let ν := volume.restrict S
  obtain ⟨C, hC⟩ := hbc.bddAbove_image hb.abs.continuousOn
  let N := max C 0
  have hN : 0 ≤ N := le_max_right _ _
  have hn (x : Vec d) : |b x| ≤ N := by
    by_cases hx : x ∈ tsupport b
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact hN
  let L : Vec d × Vec d → ℝ := fun z => (K z * b z.1) * f z.2
  have hLm : AEStronglyMeasurable L (μ.prod ν) :=
    (hK.aestronglyMeasurable.mul (hb.measurable.comp measurable_fst).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd
  have hLint : Integrable L (μ.prod ν) := by
    refine (integrable_prod_iff' hLm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hSm] with p hp
      exact ((hcol p hp).1.mul_bdd hb.aestronglyMeasurable
        (Eventually.of_forall hn)).mul_const (f p)
    · apply (hf.abs.const_mul (N * M)).mono' hLm.norm.prod_swap.integral_prod_right'
      filter_upwards [ae_restrict_mem hSm] with p hp
      let g : Vec d → ℝ := fun x => |K (x, p)| * (N * |f p|)
      have hg : Integrable g μ := (hcol p hp).1.abs.mul_const _
      change ‖∫ x, ‖L (x, p)‖ ∂μ‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        (∫ x, ‖L (x, p)‖ ∂μ) ≤ ∫ x, g x ∂μ := by
          apply integral_mono (((hcol p hp).1.mul_bdd hb.aestronglyMeasurable
            (Eventually.of_forall hn)).mul_const (f p)).norm hg
          intro x
          simp only [g, Real.norm_eq_abs, abs_mul]
          rw [mul_assoc]
          gcongr
          exact hn x
        _ ≤ (N * M) * |f p| := by
          rw [integral_mul_const]
          calc
            _ ≤ M * (N * |f p|) := mul_le_mul_of_nonneg_right (hcol p hp).2 (by positivity)
            _ = _ := by ring
  have heq := integral_integral_swap (f := fun x p => L (x, p)) hLint
  have hleft (x p : Vec d) : L (x, p) = (K (x, p) * f p) * b x := by
    dsimp [L]
    ring
  simp_rw [← integral_mul_const]
  calc
    (∫ x in B, ∫ p in S, K (x, p) * f p * b x) =
      ∫ x in B, ∫ p in S, L (x, p) := by simp only [hleft]
    _ = ∫ p in S, ∫ x in B, L (x, p) := heq
    _ = _ := rfl

/-- The Green derivative pairing is the weak gradient of the scalar Green integral. -/
theorem hasWeakGradientOn_ballGreenPotential (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : IntegrableOn f (euclideanBall c (θ * R))) :
    HasWeakGradientOn (euclideanBall c R) (ballGreenPotential c R θ f)
      (fun x i => ballGreenGradientPotential c R θ f i x) := by
  let B := euclideanBall c R
  let S := euclideanBall c (θ * R)
  have hS := measurableSet_euclideanBall c (θ * R)
  obtain ⟨M, _, hcol⟩ := column_mass_bound hd c hR hθ hθ'
  obtain ⟨A, _, hderiv⟩ := integral_abs_ballGreenDeriv_le
    (by omega : 2 ≤ d) hθ.le hθ'
  intro i φ hφ hφc hφs
  change (∫ x in B, ballGreenPotential c R θ f x * euclideanCoordDeriv i φ x) =
    -∫ x in B, ballGreenGradientPotential c R θ f i x * φ x
  unfold ballGreenPotential ballGreenGradientPotential
  rw [swap_load hS (measurable_ballGreen c R) hcol hf
      (contDiff_euclideanCoordDeriv hφ i).continuous
      (hasCompactSupport_euclideanCoordDeriv hφc i),
    swap_load hS (measurable_ballGreenDeriv c R i)
      (fun p hp => hderiv c p hR (euclideanBall_subset_euclideanClosedBall _ _ hp) i)
      hf hφ.continuous hφc, ← integral_neg]
  apply setIntegral_congr_fun hS
  intro p hp
  have h := hasWeakGradientOn_ballGreen hd hR
    (euclideanClosedBall_source_subset hR hθ hθ' (euclideanBall_subset_euclideanClosedBall _ _ hp)) i φ hφ hφc hφs
  change (∫ x in B, ballGreen c R x p * euclideanCoordDeriv i φ x) =
    -∫ x in B, ballGreenDeriv c R i x p * φ x at h
  change (∫ x in B, ballGreen c R x p * euclideanCoordDeriv i φ x) * f p =
    -((∫ x in B, ballGreenDeriv c R i x p * φ x) * f p)
  rw [h, neg_mul]

/-- The scalar Green integral solves the negative Laplace equation in distributions. -/
theorem integral_ballGreenPotential_neg_laplacian (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : IntegrableOn f (euclideanBall c (θ * R))) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ euclideanBall c R) :
    (∫ x in euclideanBall c R, ballGreenPotential c R θ f x *
      (-euclideanCoordLaplacian φ x)) =
        ∫ p in euclideanBall c (θ * R), f p * φ p := by
  obtain ⟨M, _, hcol⟩ := column_mass_bound hd c hR hθ hθ'
  have hS := measurableSet_euclideanBall c (θ * R)
  unfold ballGreenPotential
  rw [swap_load hS (measurable_ballGreen c R) hcol hf
    (continuous_neg_laplacian hφ) (hasCompactSupport_neg_laplacian hφc)]
  apply setIntegral_congr_fun hS
  intro p hp
  have hzero (x : Vec d) (hx : x ∉ euclideanBall c R) : euclideanCoordLaplacian φ x = 0 := by
    unfold euclideanCoordLaplacian
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun hi => hx (hφs
      (tsupport_euclideanCoordDeriv_subset_tsupport i φ
        (tsupport_euclideanCoordDeriv_subset_tsupport i (euclideanCoordDeriv i φ) hi))))
  change (∫ x in euclideanBall c R, ballGreen c R x p * (-euclideanCoordLaplacian φ x)) *
    f p = f p * φ p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hzero x hx, neg_zero, mul_zero]),
    integral_ballGreen_neg_laplacian hd hR
      (euclideanClosedBall_source_subset hR hθ hθ' (euclideanBall_subset_euclideanClosedBall _ _ hp)) hφ hφc hφs, mul_comm]

end

end IsotropicDrift.Foundations.NewtonGreen

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.PoissonCollar
public import PDEFoundation.Sobolev.H1.Basic
import PDEFoundation.Sobolev.Ch4.H10
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The boundary cutoff for the Poisson test

The cutoff at interior distance `l` is one at distance `2l`. Its weak
gradient is bounded by the reciprocal of `l` and is zero on each open
region where the cutoff is constant (Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra Metric
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The ramp in Section 11. On the cube the distance to the complement equals
the distance to the frontier. -/
@[expose] noncomputable def poissonInteriorCutoff (U : Set (Vec d)) (l : ℝ) (x : Vec d) : ℝ :=
  min 1 (max 0 (Metric.infDist x Uᶜ / l - 1))

/-- The distance to the complement equals the distance to the boundary
at each point of a proper open set (Section 11). -/
theorem infDist_compl_eq_infDist_frontier {U : Set (Vec d)} (hU : IsOpen U)
    (hU' : U ≠ univ) {x : Vec d} (hx : x ∈ U) :
    Metric.infDist x Uᶜ = Metric.infDist x (frontier U) := by
  obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hU'
  refine le_antisymm ?_ ((Metric.infDist_le_dist_of_mem hy).trans_eq he.symm)
  exact Metric.infDist_le_infDist_of_subset (fun _ hz => by
    have h := hz.2
    rwa [hU.interior_eq] at h) ⟨y, hy⟩

private theorem abs_poissonInteriorCutoff_le_one (U : Set (Vec d)) (l : ℝ) (x : Vec d) :
    |poissonInteriorCutoff U l x| ≤ 1 := by
  unfold poissonInteriorCutoff
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

private theorem eucLip_poissonInteriorCutoff (U : Set (Vec d)) {l : ℝ} (hl : 0 < l) :
    EucLip l⁻¹ (poissonInteriorCutoff U l) := by
  have hd : EucLip 1 (fun x : Vec d => Metric.infDist x Uᶜ) := by
    apply EucLip.of_norm zero_le_one
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_one, Real.norm_eq_abs] using
      (Metric.lipschitz_infDist_pt (s := Uᶜ)).dist_le_mul x y
  have hp := (EucLip.const (d := d) 1).min
    ((EucLip.const (d := d) 0).max ((hd.smul l⁻¹).sub (EucLip.const (d := d) 1)))
  unfold poissonInteriorCutoff
  simp_rw [div_eq_mul_inv]
  simpa only [abs_of_nonneg (inv_nonneg.mpr hl.le), mul_one, one_mul, add_zero,
    max_eq_right (inv_nonneg.mpr hl.le), mul_comm l⁻¹] using hp

private theorem poissonInteriorCutoff_eq_zero {U : Set (Vec d)} {l : ℝ} (hl : 0 < l)
    {x : Vec d} (hx : Metric.infDist x Uᶜ ≤ l) : poissonInteriorCutoff U l x = 0 := by
  unfold poissonInteriorCutoff
  have h : Metric.infDist x Uᶜ / l - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hl]
    exact hx
  rw [max_eq_left h, min_eq_right zero_le_one]

private theorem poissonInteriorCutoff_eq_one {U : Set (Vec d)} {l : ℝ} (hl : 0 < l)
    {x : Vec d} (hx : 2 * l ≤ Metric.infDist x Uᶜ) : poissonInteriorCutoff U l x = 1 := by
  unfold poissonInteriorCutoff
  apply min_eq_left
  apply le_max_of_le_right
  have h := (le_div_iff₀ hl).mpr hx
  linarith only [h]

private theorem classicalGradient_eq_zero_of_eqOn_open {S : Set (Vec d)} (hS : IsOpen S)
    {f : Vec d → ℝ} {a : ℝ} (h : EqOn f (fun _ => a) S) {x : Vec d} (hx : x ∈ S) :
    classicalGradient f x = 0 := by
  have h' : f =ᶠ[𝓝 x] fun _ => a := (hS.eventually_mem hx).mono fun y hy => h hy
  funext i
  rw [classicalGradient_apply, h'.fderiv_eq, fderiv_const_apply, Pi.zero_apply, zero_apply]

/-- The two cutoff tests in the identity in Section 11. Their gradients add
to the original gradient. The first is supported at depths at least `l`,
agrees with the original on the retained cubes, and the second is supported
in the strip of width `3l`. -/
theorem exists_constitutive_poisson_cutoff_tests
    (c : Vec d) {L l : ℝ} (hl : 0 < l) (hU' : cube c L ≠ univ)
    {R : Set (Vec d)} (hR : IsOpen R) (hRU : R ⊆ cube c L)
    (hDepth : ∀ x ∈ R, ∀ b ∈ frontier (cube c L), 2 * l ≤ dist x b)
    (φ : H10Function (cube c L)) :
    let U := cube c L
    let B := {x ∈ U | l ≤ Metric.infDist x (frontier U)}
    let S := Strips.cubeBoundaryStrip c L (3 * l)
    ∃ φ₁ φ₂ : H10Function U,
      (∀ x, φ₁.grad x + φ₂.grad x = φ.grad x) ∧
      (∀ x ∈ R, φ₁.grad x = φ.grad x) ∧
      (∀ x ∈ U \ B, φ₁.grad x = 0) ∧
      (∀ x ∈ U \ S, φ₂.grad x = 0) ∧
      (∀ᵐ x ∂volume.restrict U,
        vecEuclideanNorm (φ₁.grad x) ≤ vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x| ∧
        vecEuclideanNorm (φ₂.grad x) ≤ vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x|) := by
  intro U B S
  let χ := poissonInteriorCutoff U l
  let χ₂ := fun x => 1 - χ x
  have hU : IsOpen U := PoincareForms.isOpen_cube c L
  have hl₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  have hχ : EucLip l⁻¹ χ := eucLip_poissonInteriorCutoff U hl
  have hχ₂ : EucLip l⁻¹ χ₂ := by simpa only [zero_add] using (EucLip.const (d := d) 1).sub hχ
  have hχb : ∀ x, |χ x| ≤ 1 := abs_poissonInteriorCutoff_le_one U l
  have hχ₀ (x) : 0 ≤ χ x := le_min zero_le_one (le_max_left _ _)
  have hχ₂b (x) : |χ₂ x| ≤ 1 := by
    have hχ₁ := (abs_le.mp (hχb x)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hχ₁)]
    exact sub_le_self _ (hχ₀ x)
  let φ₁ := mulLipOfH10 hU φ hχ hl₀ hχb
  let φ₂ := mulLipOfH10 hU φ hχ₂ hl₀ hχ₂b
  have h₁ (x) : φ₁.grad x = χ x • φ.grad x + φ.toFun x • classicalGradient χ x := rfl
  have h₂ (x) : φ₂.grad x = χ₂ x • φ.grad x + φ.toFun x • classicalGradient χ₂ x := rfl
  have hdiff : ∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ χ x :=
    ae_mono Measure.restrict_le_self (hχ.ae_differentiableAt hl₀)
  refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h₁, h₂]
    have hG : classicalGradient χ₂ x = -classicalGradient χ x := by
      funext i
      simp only [classicalGradient_apply, χ₂, fderiv_const_sub (1 : ℝ),
        neg_apply, Pi.neg_apply]
    rw [hG]
    dsimp only [χ₂]
    rw [smul_neg, sub_smul, one_smul]
    abel
  · have hEq : EqOn χ (fun _ => (1 : ℝ)) R := fun x hx => by
      obtain ⟨b, hb, he⟩ := exists_mem_frontier_infDist_compl_eq_dist (hRU hx) hU'
      exact poissonInteriorCutoff_eq_one hl (he.symm ▸ hDepth x hx b hb)
    intro x hx
    rw [h₁, hEq hx, classicalGradient_eq_zero_of_eqOn_open hR hEq hx, one_smul, smul_zero, add_zero]
  · let O := {x : Vec d | Metric.infDist x Uᶜ < l}
    have hO : IsOpen O := isOpen_lt (Metric.continuous_infDist_pt Uᶜ) continuous_const
    have hEq : EqOn χ (fun _ => (0 : ℝ)) O := fun x hx =>
      poissonInteriorCutoff_eq_zero hl (show Metric.infDist x Uᶜ < l from hx).le
    intro x hx
    have hm : x ∈ O := by
      change Metric.infDist x Uᶜ < l
      rw [infDist_compl_eq_infDist_frontier hU hU' hx.1]
      exact lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    rw [h₁, hEq hm, classicalGradient_eq_zero_of_eqOn_open hO hEq hm, zero_smul, smul_zero, zero_add]
  · let O := {x : Vec d | 2 * l < Metric.infDist x Uᶜ}
    have hO : IsOpen O := isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hEq : EqOn χ₂ (fun _ => (0 : ℝ)) O := fun x hx => by
      change 1 - poissonInteriorCutoff U l x = 0
      rw [poissonInteriorCutoff_eq_one hl (show 2 * l < Metric.infDist x Uᶜ from hx).le, sub_self]
    intro x hx
    have hm : x ∈ O := by
      change 2 * l < Metric.infDist x Uᶜ
      rw [infDist_compl_eq_infDist_frontier hU hU' hx.1]
      exact (show 2 * l < 3 * l by linarith only [hl]).trans_le
        (le_of_not_gt fun h => hx.2 ⟨hx.1, h⟩)
    rw [h₂, hEq hm, classicalGradient_eq_zero_of_eqOn_open hO hEq hm, zero_smul, smul_zero, zero_add]
  · filter_upwards [hdiff] with x hx
    have hest {f : Vec d → ℝ} (hf : EucLip l⁻¹ f) (hfb : ∀ x, |f x| ≤ 1)
        (hfd : DifferentiableAt ℝ f x) :
        vecEuclideanNorm (f x • φ.grad x + φ.toFun x • classicalGradient f x) ≤
          vecEuclideanNorm (φ.grad x) + l⁻¹ * |φ.toFun x| := by
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, mul_comm l⁻¹]
      exact add_le_add (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hfb x))
        (mul_le_mul_of_nonneg_left (hf.vecEuclideanNorm_classicalGradient_le hl₀ hfd) (abs_nonneg _))
    rw [h₁, h₂]
    exact ⟨hest hχ hχb hx, hest hχ₂ hχ₂b ((differentiableAt_const (c := (1 : ℝ))).sub hx)⟩

end IsotropicDrift.Foundations.ConstitutiveCore

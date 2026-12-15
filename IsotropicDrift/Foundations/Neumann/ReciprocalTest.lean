/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ReflectedEquation
public import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.W1p.Smooth

/-!
# Dividing test functions by the conformal weight

On a spherical collar from the Neumann problem, the inverse weight is constant on the
physical side and polynomial on the reflected side. The polynomials
match at the wall, so the reciprocal-weighted smooth test lies in
(H^1_0) and has the piecewise product gradient.
-/

@[expose] public section

open MeasureTheory PDE Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

open IsotropicDrift.Foundations.Gluing

noncomputable section

variable {d : ℕ}

/-- On the reflected side, the inverse conformal coefficient is a
globally smooth polynomial. -/
def inverseWeightPolynomial (d : ℕ) (r : ℝ) (x : Vec d) : ℝ :=
  (vecNormSq x / r ^ 2) ^ (d - 2)

/-- The reciprocal test multiplier on the two sides of the wall. -/
def inverseWeight (d : ℕ) (r a : ℝ) (b : Bool) (x : Vec d) : ℝ := by
  classical
  exact if x ∈ signedSphereSide b r a false then inverseWeightPolynomial d r x else 1

/-- The weak gradient of the test multiplier is zero on the physical side. -/
def inverseWeightGradient (d : ℕ) (r a : ℝ) (b : Bool) (x : Vec d) : Vec d :=
  (signedSphereSide b r a false).indicator (classicalGradient (inverseWeightPolynomial d r)) x

/-- The polynomial reciprocal multiplier is smooth, including at the center. -/
theorem contDiff_inverseWeightPolynomial (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (inverseWeightPolynomial d r) :=
  (contDiff_vecNormSq.div_const (r ^ 2)).pow _

private theorem inverseWeightPolynomial_wall {r : ℝ} (hr : 0 < r) {x : Vec d}
    (h : vecNormSq x = r ^ 2) : inverseWeightPolynomial d r x = 1 := by
  simp only [inverseWeightPolynomial, h, div_self (pow_ne_zero _ hr.ne'), one_pow]

private theorem volumeOn_collar_ae_mem_side {r a : ℝ} (hr : 0 < r) (b : Bool) :
    ∀ᵐ x ∂volumeOn (sphereCollar (d := d) r a),
      x ∈ signedSphereSide b r a true ∨ x ∈ signedSphereSide b r a false := by
  rw [volumeOn_sphereCollar_eq_add hr a b, ae_add_measure_iff]
  exact ⟨(ae_restrict_mem (isOpen_signedSphereSide b r a true).measurableSet).mono
      (fun _ hx => Or.inl hx),
    (ae_restrict_mem (isOpen_signedSphereSide b r a false).measurableSet).mono
      (fun _ hx => Or.inr hx)⟩

/-- On either strict side the multiplier cancels the scalar coefficient. -/
theorem ae_reflectedWeight_mul_inverseWeight {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    ∀ᵐ x ∂volumeOn (sphereCollar (d := d) r a),
      reflectedWeight d r a b x * inverseWeight d r a b x = 1 := by
  have hr := ha.trans har
  filter_upwards [volumeOn_collar_ae_mem_side hr b] with x hx
  rcases hx with hx | hx
  · have hnot := Set.disjoint_left.mp (disjoint_signedSphereSides (d := d) b r a) hx
    simp only [reflectedWeight_of_true hx, inverseWeight, ite_eq_right hnot, mul_one]
  · have hax : a < vecEuclideanNorm x := by simpa only [sub_zero] using hx.1.1
    have hn : vecNormSq x ≠ 0 := by
      rw [← vecEuclideanNorm_sq]
      exact pow_ne_zero _ (ha.trans hax).ne'
    rw [reflectedWeight_of_false hx, inverseWeight, ite_eq_left hx, inverseWeightPolynomial,
      ← mul_pow, inversionFactor]
    rw [div_mul_div_comm, mul_comm (vecNormSq x) (r ^ 2), div_self
      (mul_ne_zero (pow_ne_zero _ hr.ne') hn), one_pow]

/-- A smooth test multiplied by the inverse conformal weight admits a
zero-boundary Sobolev test with the piecewise product gradient. -/
theorem exists_h10_inverseWeight_test {r a : ℝ} (hr : 0 < r) (b : Bool)
    (φ : WeakTestFunction (sphereCollar (d := d) r a))
    (hb : Bornology.IsBounded (sphereCollar (d := d) r a)) :
    ∃ ψ : H10Function (sphereCollar r a),
      ψ.toH1Function.toFun =ᵐ[volumeOn (sphereCollar r a)]
        (fun x => inverseWeight d r a b x * φ.toFun x) ∧
      ψ.toH1Function.grad =ᵐ[volumeOn (sphereCollar r a)]
        (fun x => inverseWeight d r a b x • classicalGradient φ.toFun x +
          φ.toFun x • inverseWeightGradient d r a b x) := by
  let U := sphereCollar (d := d) r a
  let V := signedSphereSide (d := d) b r a
  let m := inverseWeightPolynomial d r
  have ho : IsOpen U := isOpen_roundAnnulus ..
  let hU : IsSobolevRegularDomain U := ⟨ho.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hb⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  let lift : W1pFunction U 2 := W1pFunction.ofContDiffOnIsSobolevRegularDomain hU
    (φ.contDiff.of_le (by simp))
  let lift' : W1pFunction U 2 := W1pFunction.ofContDiffOnIsSobolevRegularDomain hU
    (((contDiff_inverseWeightPolynomial r).mul φ.contDiff).of_le (by simp))
  have hV (s : Bool) : V s ⊆ U := levelSide_subset _ _ s
  let u : ∀ s, W1pFunction (V s) 2
    | false => lift'.restrict (isOpen_signedSphereSide b r a false) (hV false)
    | true => lift.restrict (isOpen_signedSphereSide b r a true) (hV true)
  have hcont : Continuous (signedSqRadius b : Vec d → ℝ) := by
    cases b
    · exact continuous_vecNormSq.neg
    · exact continuous_vecNormSq
  have htrace (s : Bool) (x : Vec d) (hx : x ∈ U) (he : signedSqRadius b x = signedSqWall b r) :
      Tendsto (fun y => (u s).toFun y - lift.toFun y) (𝓝[V s] x) (𝓝 0) := by
    cases s
    · have he' : vecNormSq x = r ^ 2 := by cases b <;> simpa [signedSqRadius, signedSqWall] using he
      change Tendsto (fun y => m y * φ.toFun y - φ.toFun y) (𝓝[V false] x) (𝓝 0)
      have hc := ((contDiff_inverseWeightPolynomial (d := d) r).continuous.mul φ.contDiff.continuous).sub
        φ.contDiff.continuous
      have h := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := V false))
      change Tendsto (fun y => m y * φ.toFun y - φ.toFun y) (𝓝[V false] x)
        (𝓝 (m x * φ.toFun x - φ.toFun x)) at h
      simpa only [m, inverseWeightPolynomial_wall hr he', one_mul, sub_self] using h
    · change Tendsto (fun y => φ.toFun y - φ.toFun y) (𝓝[V true] x) (𝓝 0)
      simp only [sub_self, tendsto_const_nhds]
  obtain ⟨v, hv⟩ := exists_w1p_glued_across_level (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ho hcont (signedSqWall b r) u lift htrace
  have hvVal : v.toFun =ᵐ[volumeOn U] fun x => inverseWeight d r a b x * φ.toFun x := by
    filter_upwards [volumeOn_collar_ae_mem_side hr b] with x hx
    rcases hx with hx | hx
    · have hnot := Set.disjoint_left.mp (disjoint_signedSphereSides (d := d) b r a) hx
      rw [(hv true).1 hx, inverseWeight, ite_eq_right hnot, one_mul]
      rfl
    · rw [(hv false).1 hx, inverseWeight, ite_eq_left hx]
      rfl
  let w : H1Function U :=
    { toFun := fun x => inverseWeight d r a b x * φ.toFun x
      grad := v.grad
      memL2 := v.memLp.ae_eq hvVal
      gradMemL2 := v.gradMemLp
      hasWeakGradient := by
        intro i t ht htc hts
        rw [← integral_congr_ae (hvVal.mono fun x hx => congrArg (· * fderiv ℝ t x (basisVec i)) hx)]
        exact v.hasWeakGradient i t ht htc hts }
  let ψ := PDE.Ch4Infra.toH10OfCompact ho w φ.tsupport_subset φ.hasCompactSupport
    (fun x _ hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))
  refine ⟨ψ, Filter.EventuallyEq.rfl, ?_⟩
  change v.grad =ᵐ[volumeOn U] _
  filter_upwards [volumeOn_collar_ae_mem_side hr b] with x hx
  rcases hx with hx | hx
  · have hnot := Set.disjoint_left.mp (disjoint_signedSphereSides (d := d) b r a) hx
    rw [(hv true).2 hx, inverseWeight, ite_eq_right hnot, inverseWeightGradient, indicator_of_notMem hnot,
      one_smul, smul_zero, add_zero]
    rfl
  · rw [(hv false).2 hx, inverseWeight, ite_eq_left hx, inverseWeightGradient, indicator_of_mem hx]
    change classicalGradient (fun y => m y * φ.toFun y) x =
      m x • classicalGradient φ.toFun x + φ.toFun x • classicalGradient m x
    ext i
    have hm := ((contDiff_inverseWeightPolynomial (d := d) r).differentiable (by simp) x).hasFDerivAt
    have hφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    simp only [classicalGradient_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (fderiv ℝ (m * φ.toFun) x) (basisVec i) = _
    rw [(hm.mul hφ).fderiv]
    simp [m]

end

end IsotropicDrift.Foundations.Neumann

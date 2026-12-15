/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.PoincareForms.Wirtinger
import IsotropicDrift.Foundations.PoincareForms.Shells
import IsotropicDrift.Foundations.Extension.PatchExtension
import IsotropicDrift.Foundations.Extension.SphericalWalls
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Geometry.C1BoundaryBall
import PDEFoundation.Sobolev.W1p.LinearChangeAffine
import PDEFoundation.Sobolev.W1p.Mean
import PDEFoundation.Sobolev.Trace.Defs

/-! # Scale-invariant extension from balls and round shells

For `1 < p < ∞`, every `u ∈ W^{1,p}` of a ball or of a round shell of fixed ratio
has an extension `w` of `u - (u)` to the whole space with
`‖∇w‖_{L^p(ℝ^d)} + r⁻¹ ‖w‖_{L^p(ℝ^d)} ≤ C ‖∇u‖_{L^p}`, where `C` does not depend
on the centre or the radius (Section 8).

Wraps `Foundations.Extension.exists_w1p_extension_of_lipschitz_graph_boundary` at
unit scale, with `Foundations.Extension.hasLipschitzGraphBoundary_of_hasC1Boundary`
for the ball and `Foundations.Extension.hasLipschitzGraphBoundary_sphericalWallDomain`
for the shell, and rescales with `Foundations.Scaling.affineW1p`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal NNReal
open IsotropicDrift.Foundations (roundAnnulus)

variable {d : ℕ}

private theorem affineDomain_univ (c : Vec d) {r : ℝ} (hr : 0 < r) :
    Scaling.affineDomain c r (univ : Set (Vec d)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rw [Scaling.mem_affineDomain_iff hr.ne']
  exact mem_univ _

/-- Rescaling of a unit-scale extension to the domain `c + r V`. -/
private theorem exists_extension_scaled {V : Set (Vec d)} {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (h : ∀ u : W1pFunction V (ENNReal.ofReal p),
      ∃ w : W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
        EqOn w.toFun (fun x => u.toFun x - integralAverage V u.toFun) V ∧
        EqOn w.grad u.grad V ∧
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volume.restrict V) ∧
        eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
          C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volume.restrict V))
    (c : Vec d) {r : ℝ} (hr : 0 < r) (U : Set (Vec d))
    (hU : Scaling.affineDomain c r V = U) (u : W1pFunction U (ENNReal.ofReal p)) :
    ∃ w : W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
      EqOn w.toFun (fun x => u.toFun x - integralAverage U u.toFun) U ∧
      EqOn w.grad u.grad U ∧
      eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
          (volume.restrict U) ∧
      eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
        C * ENNReal.ofReal r *
          eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volume.restrict U) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have hback : Scaling.affineDomain (-(r⁻¹ • c)) r⁻¹ U = V := by
    rw [← hU]
    exact Scaling.affineDomain_inverse V c hr
  let u0 := W1pFunction.congrSet hback (Scaling.affineW1p u (-(r⁻¹ • c)) hri)
  have hpt (y : Vec d) : (r⁻¹)⁻¹ • (y - -(r⁻¹ • c)) = r • y + c := by
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne']
  have hu0f (x : Vec d) : u0.toFun (r⁻¹ • (x - c)) = r⁻¹ * u.toFun x := by
    simp only [u0, W1pFunction.congrSet_toFun, Scaling.affineW1p_toFun, hpt,
      smul_inv_smul₀ hr.ne', sub_add_cancel]
  have hu0g (x : Vec d) : u0.grad (r⁻¹ • (x - c)) = u.grad x := by
    simp only [u0, W1pFunction.congrSet_grad, Scaling.affineW1p_grad, hpt,
      smul_inv_smul₀ hr.ne', sub_add_cancel]
  have hmean : integralAverage U u.toFun = r * integralAverage V u0.toFun := by
    have h1 := Scaling.integralAverage_comp_affineInv c hr V u0.toFun
    rw [hU] at h1
    simp only [hu0f] at h1
    rw [← h1, integralAverage, integralAverage, integral_const_mul]
    rw [mul_left_comm r, mul_inv_cancel_left₀ hr.ne']
  obtain ⟨w0, hw0f, hw0g, hG, hV⟩ := h u0
  let w := W1pFunction.congrSet (affineDomain_univ c hr)
    (Scaling.affineW1p w0 c hr)
  have hwf (x : Vec d) : w.toFun x = r * w0.toFun (r⁻¹ • (x - c)) := by
    simp only [w, W1pFunction.congrSet_toFun, Scaling.affineW1p_toFun]
  have hwg (x : Vec d) : w.grad x = w0.grad (r⁻¹ • (x - c)) := by
    simp only [w, W1pFunction.congrSet_grad, Scaling.affineW1p_grad]
  have hmem {x : Vec d} (hx : x ∈ U) : r⁻¹ • (x - c) ∈ V := by
    rw [← hU, Scaling.mem_affineDomain_iff hr.ne'] at hx
    exact hx
  set J := ENNReal.ofReal (r ^ d) ^ (1 / ENNReal.ofReal p).toReal with hJ
  have huG : eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
        (volume.restrict U) =
      J * eLpNorm (fun x => vecEuclideanNorm (u0.grad x)) (ENNReal.ofReal p)
        (volume.restrict V) := by
    have h2 := Scaling.eLpNormOn_comp_affineInv c hr (ENNReal.ofReal p)
      (aestronglyMeasurable_vecEuclideanNorm_grad u0)
    rw [hU] at h2
    simp only [hu0g] at h2
    exact h2
  have hwG : eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume =
      J * eLpNorm (fun x => vecEuclideanNorm (w0.grad x)) (ENNReal.ofReal p) volume := by
    have h2 := Scaling.eLpNormOn_comp_affineInv c hr (ENNReal.ofReal p)
      (aestronglyMeasurable_vecEuclideanNorm_grad w0)
    rw [affineDomain_univ c hr] at h2
    unfold eLpNormOn volumeOn at h2
    simp only [Measure.restrict_univ] at h2
    simp only [hwg]
    exact h2
  have hwV : eLpNorm w.toFun (ENNReal.ofReal p) volume =
      ENNReal.ofReal r * (J * eLpNorm w0.toFun (ENNReal.ofReal p) volume) := by
    have h2 := Scaling.eLpNormOn_comp_affineInv c hr (ENNReal.ofReal p)
      w0.memLp.aestronglyMeasurable
    rw [affineDomain_univ c hr] at h2
    unfold eLpNormOn volumeOn at h2
    simp only [Measure.restrict_univ] at h2
    have hfun : w.toFun = r • fun x => w0.toFun (r⁻¹ • (x - c)) := by
      funext x
      rw [hwf, Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hr.le, h2]
  refine ⟨w, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hwf, hw0f (hmem hx)]
    change r * (u0.toFun (r⁻¹ • (x - c)) - integralAverage V u0.toFun) =
      u.toFun x - integralAverage U u.toFun
    rw [hu0f, hmean, mul_sub, mul_inv_cancel_left₀ hr.ne']
  · rw [hwg, hw0g (hmem hx), hu0g]
  · rw [hwG, huG, mul_left_comm C]
    exact mul_le_mul_right hG J
  · rw [hwV, huG]
    refine (mul_le_mul_right (mul_le_mul_right hV J) _).trans_eq ?_
    ring

/-- The unit-scale extension on a bounded domain with Lipschitz graph boundary
satisfying a Poincaré inequality. -/
private theorem exists_extension_unit {n : ℕ} {V : Set (Vec (n + 1))} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V)
    (hcharts : Extension.HasLipschitzGraphBoundary V) {p : ℝ} (hp : 1 ≤ p)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hP : ∀ u : W1pFunction V (ENNReal.ofReal p),
      eLpNorm (fun x => u.toFun x - integralAverage V u.toFun) (ENNReal.ofReal p)
          (volume.restrict V) ≤
        K * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
          (volume.restrict V)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : W1pFunction V (ENNReal.ofReal p),
      ∃ w : W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p),
        EqOn w.toFun (fun x => u.toFun x - integralAverage V u.toFun) V ∧
        EqOn w.grad u.grad V ∧
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volume.restrict V) ∧
        eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
          C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
            (volume.restrict V) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have : IsFiniteMeasure (volumeOn V) :=
    isFiniteMeasure_restrict.mpr
      (measure_ne_top_of_subset subset_closure hVb.isCompact_closure.measure_ne_top)
  obtain ⟨C, E, hE⟩ :=
    Extension.exists_w1p_extension_of_lipschitz_graph_boundary hVo hVb hcharts hp
  refine ⟨(C : ℝ≥0∞) * (K + 1), ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨hK, ENNReal.one_ne_top⟩), fun u => ?_⟩
  obtain ⟨hf, hg, hnorm⟩ := hE u.subAverage
  have hsf : u.subAverage.toFun = fun x => u.toFun x - integralAverage V u.toFun := by
    funext x
    exact W1pFunction.subAverage_apply u x
  have hsg : u.subAverage.grad = u.grad := by
    funext x
    exact W1pFunction.subAverage_grad u x
  have hbound : w1pNorm V p u.subAverage ≤
      (K + 1) * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
        (volume.restrict V) := by
    unfold w1pNorm w1pPairNorm volumeOn
    rw [hsf, hsg, add_mul, one_mul]
    exact add_le_add (hP u) le_rfl
  have htot : w1pNorm univ p (E u.subAverage) ≤ (C : ℝ≥0∞) * (K + 1) *
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
        (volume.restrict V) := by
    rw [mul_assoc]
    exact hnorm.trans (mul_le_mul_right hbound _)
  unfold w1pNorm w1pPairNorm volumeOn at htot
  simp only [Measure.restrict_univ] at htot
  refine ⟨E u.subAverage, ?_, ?_, le_add_self.trans htot, le_self_add.trans htot⟩
  · rwa [hsf] at hf
  · rwa [hsg] at hg

/-- Extension from a Euclidean ball, `1 ≤ p < ∞`, with scale-invariant bounds. -/
theorem exists_extension_euclideanBall (d : ℕ) (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (c : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (euclideanBall c r) (ENNReal.ofReal p),
        ∃ w : W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          EqOn w.toFun (fun x => u.toFun x - integralAverage (euclideanBall c r) u.toFun)
            (euclideanBall c r) ∧
          EqOn w.grad u.grad (euclideanBall c r) ∧
          eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
            C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volume.restrict (euclideanBall c r)) ∧
          eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
            C * ENNReal.ofReal r *
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
                (volume.restrict (euclideanBall c r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let B := euclideanBall (0 : Vec (n + 1)) 1
  have hBo : IsOpen B := isOpen_euclideanBall _ _
  have hBb : Bornology.IsBounded B :=
    Metric.isBounded_ball.subset (euclideanBall_subset_supBall one_pos)
  have hcharts : Extension.HasLipschitzGraphBoundary B :=
    Extension.hasLipschitzGraphBoundary_of_hasC1Boundary hBo (hasC1Boundary_euclideanBall 0 1)
  obtain ⟨C, hC, h⟩ := exists_extension_unit hBo hBb hcharts hp
    (K := ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2 * 1))) ENNReal.ofReal_ne_top
    (fun u => poincareWirtinger_ball hp 0 one_pos u)
  refine ⟨C, hC, fun c r hr u => ?_⟩
  exact exists_extension_scaled hp h c hr _
    (euclideanBall_eq_translateSet_smul_unit_of_pos c hr).symm u

private theorem hasLipschitzGraphBoundary_unitShell {n : ℕ} {q : ℝ} (hq : 1 < q) :
    Extension.HasLipschitzGraphBoundary (roundAnnulus (0 : Vec (n + 1)) 1 q) := by
  let c : Fin 2 → Vec (n + 1) := fun _ => 0
  let ρ : Fin 2 → ℝ := ![1, q]
  let σ : Fin 2 → ℝ := ![1, -1]
  let s : Unit → Finset (Fin 2) := fun _ => Finset.univ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hset : Extension.sphericalWallDomain c ρ σ s = roundAnnulus (0 : Vec (n + 1)) 1 q := by
    ext x
    rw [Foundations.mem_roundAnnulus one_pos.le hq0]
    simp only [Extension.sphericalWallDomain, s, mem_iUnion, mem_ofPred_eq, Finset.mem_univ,
      true_implies, exists_const, Fin.forall_fin_two, c, ρ, σ, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, neg_one_mul, neg_pos, sub_neg, sub_pos,
      euclideanSqDist, sub_zero]
    have hx := vecEuclideanNorm_nonneg x
    have hsq : vecEuclideanNorm x ^ 2 = vecNormSq x := Real.sq_sqrt (vecNormSq_nonneg x)
    rw [← hsq, sq_lt_sq₀ zero_le_one hx, sq_lt_sq₀ hx hq0.le]
  rw [← hset]
  refine Extension.hasLipschitzGraphBoundary_sphericalWallDomain c ρ σ s ?_ ?_
  · intro k
    fin_cases k <;> simp [σ]
  · intro x _
    by_cases hx : euclideanSqDist x 0 = 1
    · have hx0 : x ≠ 0 := by
        rintro rfl
        simp [euclideanSqDist, vecNormSq_eq_sum_sq] at hx
      refine ⟨x, hx0, fun k hk => ?_⟩
      have hdot : vecDot x x = 1 := by
        simpa only [euclideanSqDist, sub_zero, vecNormSq] using hx
      fin_cases k
      · simp [c, σ, hdot]
      · exfalso
        have : euclideanSqDist x 0 = q ^ 2 := by simpa [c, ρ] using hk
        rw [hx] at this
        exact (one_lt_pow₀ hq two_ne_zero).ne this
    · by_cases hx0 : x = 0
      · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun k hk => ?_⟩
        exfalso
        have h0 : euclideanSqDist x 0 = 0 := by
          simp [hx0, euclideanSqDist, vecNormSq_eq_sum_sq]
        have hk' : euclideanSqDist x 0 = ρ k ^ 2 := hk
        rw [h0] at hk'
        have : ρ k ≠ 0 := by
          fin_cases k <;> simp [ρ, hq0.ne']
        exact this (pow_eq_zero_iff two_ne_zero |>.mp hk'.symm)
      · refine ⟨-x, neg_ne_zero.mpr hx0, fun k hk => ?_⟩
        fin_cases k
        · exfalso
          apply hx
          simpa [c, ρ] using hk
        · have hdot : vecDot x x = q ^ 2 := by
            have : euclideanSqDist x 0 = q ^ 2 := by simpa [c, ρ] using hk
            simpa only [euclideanSqDist, sub_zero, vecNormSq] using this
          have hneg : vecDot x (-x) = -vecDot x x := by
            simp [vecDot, Finset.sum_neg_distrib]
          simp only [c, σ, sub_zero, hneg, hdot]
          simpa using pow_pos hq0 2

/-- Extension from a round shell of ratio `q`, `1 < p < ∞`, with scale-invariant
bounds. -/
theorem exists_extension_shell (d : ℕ) (hd : 2 ≤ d) {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (c : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (roundAnnulus c r (q * r)) (ENNReal.ofReal p),
        ∃ w : W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
          EqOn w.toFun
            (fun x => u.toFun x - integralAverage (roundAnnulus c r (q * r)) u.toFun)
            (roundAnnulus c r (q * r)) ∧
          EqOn w.grad u.grad (roundAnnulus c r (q * r)) ∧
          eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
            C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
              (volume.restrict (roundAnnulus c r (q * r))) ∧
          eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
            C * ENNReal.ofReal r *
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
                (volume.restrict (roundAnnulus c r (q * r))) := by
  obtain ⟨K, hK, hP⟩ := exists_poincare_shell hd hq hp
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let S := roundAnnulus (0 : Vec (n + 1)) 1 q
  have hSo : IsOpen S := isOpen_shell _ _ _
  have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  have hSb : Bornology.IsBounded S :=
    (Metric.isBounded_ball.subset
      (euclideanBall_subset_supBall (zero_lt_one.trans hq))).subset fun x hx => hx.1
  have hSpos : 0 < volume S := Foundations.volume_roundAnnulus_pos (by omega) 0 zero_le_one hq
  have hSfin : volume S < ∞ := Foundations.volume_roundAnnulus_lt_top 0 1 hq0
  have hPoinc (u : W1pFunction S (ENNReal.ofReal p)) :
      eLpNorm (fun x => u.toFun x - integralAverage S u.toFun) (ENNReal.ofReal p)
          (volume.restrict S) ≤
        ENNReal.ofReal K * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
          (volume.restrict S) := by
    have h := hP 0 1 one_pos
    rw [mul_one, mul_one] at h
    have h1 := h u
    rw [avgLpNorm_eq_mul_eLpNorm _ hSfin.ne, avgLpNorm_eq_mul_eLpNorm _ hSfin.ne,
      mul_left_comm (ENNReal.ofReal K)] at h1
    have hinv0 : (volume S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hSfin.ne
    have hinvt : (volume S)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hSpos.ne'
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hinv0) hinvt).ne'
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hinvt)).mp h1
  obtain ⟨C, hC, h⟩ := exists_extension_unit hSo hSb
    (hasLipschitzGraphBoundary_unitShell hq) hp.le (K := ENNReal.ofReal K)
    ENNReal.ofReal_ne_top hPoinc
  refine ⟨C, hC, fun c r hr u => ?_⟩
  have hshell : Scaling.affineDomain c r S = roundAnnulus c r (q * r) := by
    have := Foundations.roundAnnulus_eq_translate_dilate c hr (q * r)
    rw [mul_div_assoc, div_self hr.ne', mul_one] at this
    exact this.symm
  exact exists_extension_scaled hp.le h c hr _ hshell u

end IsotropicDrift.Foundations.PoincareForms

end

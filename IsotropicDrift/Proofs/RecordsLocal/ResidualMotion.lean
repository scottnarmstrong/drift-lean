/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.KitNotation
public import Homogenization.Geometry.SignedPermutation
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import PDEFoundation.Sobolev.WeakDerivative.Affine
import PDEFoundation.Sobolev.W1p.LinearChange

/-!
# The residual of the updated pair in translated and permuted realizations (Section 13)

If the values `ρ, h` of two representative pairs correspond under an integer translation or a
signed permutation, then their weak gradients correspond a.e., and so do their residuals.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recLoc_locallyIntegrable_of_bounded (hd : 1 ≤ d) {f : PDE.Vec d → ℝ}
    (hf : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      MemLp f (2 * d : ℕ) (volume.restrict K)) : LocallyIntegrable f volume := by
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  apply locallyIntegrable_iff.mpr
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hf K hK.isBounded).integrable hp

private theorem recLoc_locallyIntegrable_comp (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : MeasurePreserving e volume volume) {f : PDE.Vec d → ℝ}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun x => f (e x)) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have h := (he.integrableOn_image e.measurableEmbedding (f := f) (s := K)).mp
    (hf.integrableOn_isCompact (hK.image e.continuous))
  exact h

private theorem recLoc_locallyIntegrable_sum {ι : Type*} (s : Finset ι)
    {f : ι → PDE.Vec d → ℝ} (hf : ∀ k, LocallyIntegrable (f k) volume) :
    LocallyIntegrable (fun x => ∑ k ∈ s, f k x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact locallyIntegrable_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private theorem recLoc_weakPartial_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {i : Fin d}
    {u g : ι → PDE.Vec d → ℝ} (h : ∀ k ∈ s, PDE.HasWeakPartialDerivOn Set.univ i (u k) (g k))
    (hu : ∀ k ∈ s, LocallyIntegrable (u k) volume)
    (hg : ∀ k ∈ s, LocallyIntegrable (g k) volume) :
    PDE.HasWeakPartialDerivOn Set.univ i (fun x => ∑ k ∈ s, c k * u k x)
        (fun x => ∑ k ∈ s, c k * g k x) ∧
      LocallyIntegrable (fun x => ∑ k ∈ s, c k * u k x) volume ∧
      LocallyIntegrable (fun x => ∑ k ∈ s, c k * g k x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨PDE.HasWeakPartialDerivOn.zero, locallyIntegrable_zero, locallyIntegrable_zero⟩
  | insert a s ha ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      (fun k hk => hu k (Finset.mem_insert_of_mem hk))
      (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    have hu' : LocallyIntegrable (fun x => c a * u a x) volume :=
      (hu a (Finset.mem_insert_self a s)).smul (c a)
    have hg' : LocallyIntegrable (fun x => c a * g a x) volume :=
      (hg a (Finset.mem_insert_self a s)).smul (c a)
    simp only [Finset.sum_insert ha]
    refine ⟨?_, hu'.add h₂, hg'.add h₃⟩
    have hres : PDE.volumeOn (Set.univ : Set (PDE.Vec d)) = volume := Measure.restrict_univ
    exact PDE.HasWeakPartialDerivOn.add
      ((h a (Finset.mem_insert_self a s)).smul (c a)) h₁
      (by rw [hres]; exact hu') (by rw [hres]; exact h₂)
      (by rw [hres]; exact hg') (by rw [hres]; exact h₃)

private theorem recLoc_pair_locallyIntegrable (hd : 1 ≤ d) {F : FieldPair d}
    (hF : F.IsRepresentative) :
    (∀ i, LocallyIntegrable (fun x => F.drho x i) volume) ∧
      ∀ i j k, LocallyIntegrable (fun x => F.dh i j x k) volume :=
  ⟨fun i => recLoc_locallyIntegrable_of_bounded hd fun K hK => (hF.2.2.2.2 K hK).1 i,
    fun i j k => recLoc_locallyIntegrable_of_bounded hd fun K hK => (hF.2.2.2.2 K hK).2 i j k⟩

/-- Translation of the residual of a representative pair (Section 13). -/
theorem recLoc_residual_shift (hd : 1 ≤ d) (z : Fin d → ℤ) {F G : FieldPair d}
    (hF : F.IsRepresentative) (hG : G.IsRepresentative)
    (hρ : G.rho = shiftField z F.rho) (hh : G.h = shiftField z F.h)
    (ω : Realization d) (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      G.residual (ω.shift z) m (x - latticePoint z) = F.residual ω m x := by
  obtain ⟨hFl, hFll⟩ := recLoc_pair_locallyIntegrable hd hF
  obtain ⟨hGl, hGll⟩ := recLoc_pair_locallyIntegrable hd hG
  let v : PDE.Vec d := latticePoint z
  have htr : PDE.translateSet (-v) (Set.univ : Set (PDE.Vec d)) = Set.univ := by
    ext x
    simp only [PDE.mem_translateSet_iff_sub_mem, mem_univ]
  have hshift {u : PDE.Vec d → ℝ} {Du : PDE.Vec d → PDE.Vec d}
      (h : PDE.HasWeakGradientOn Set.univ u Du) :
      PDE.HasWeakGradientOn Set.univ (fun x => u (x + v)) (fun x => Du (x + v)) := by
    have h' := h.translate (-v)
    rw [htr] at h'
    simpa only [sub_neg_eq_add] using h'
  have hloc {f : PDE.Vec d → ℝ} (hf : LocallyIntegrable f volume) :
      LocallyIntegrable (fun x => f (x + v)) volume :=
    recLoc_locallyIntegrable_comp (Homeomorph.addRight v) (measurePreserving_add_right volume v) hf
  have h1 : G.drho =ᵐ[volume] fun x => F.drho (x + v) := by
    refine updRes_grad_ae_eq (u := G.rho) hG.2.2.1 ?_ hGl (fun i => hloc (hFl i))
    rw [hρ]
    exact hshift hF.2.2.1
  have h2 (i j : Fin d) : G.dh i j =ᵐ[volume] fun x => F.dh i j (x + v) := by
    refine updRes_grad_ae_eq (u := fun x => G.h x i j) (hG.2.2.2.1 i j) ?_ (hGll i j)
      (fun k => hloc (hFll i j k))
    rw [hh]
    exact hshift (hF.2.2.2.1 i j)
  have h12 : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)),
      G.drho y = F.drho (y + v) ∧ ∀ i j, G.dh i j y = F.dh i j (y + v) :=
    h1.and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h2 i j)
  have h' := (measurePreserving_add_right volume (-v)).quasiMeasurePreserving.ae h12
  filter_upwards [h'] with x hx
  have hxv : x + -v + v = x := neg_add_cancel_right x v
  rw [hxv, ← sub_eq_add_neg] at hx
  have hxv' : x - v + v = x := sub_add_cancel x v
  funext j
  change PDE.matVecMul (ω.a (x - v + v)).transpose (G.drho (x - v)) j +
      G.rho (x - v) * ω.b m (x - v + v) j - ∑ i, G.dh i j (x - v) i =
    PDE.matVecMul (ω.a x).transpose (F.drho x) j + F.rho x * ω.b m x j - ∑ i, F.dh i j x i
  have hr : G.rho (x - v) = F.rho x := by
    rw [hρ]
    exact congrArg F.rho hxv'
  rw [hx.1, hr, hxv']
  simp only [hx.2]

private theorem recLoc_sum_orthogonal {R : PDE.Mat d} (hR : R * R.transpose = 1)
    (g : Fin d → Fin d → Fin d → ℝ) (j : Fin d) :
    ∑ i, (∑ k, ∑ l, (R k i * R l j) * ∑ m, R m i * g k l m) =
      ∑ l, R l j * ∑ k, g k l k := by
  have horth (k m : Fin d) : ∑ i, R k i * R m i = if k = m then 1 else 0 := by
    have h := congrFun (congrFun hR k) m
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  calc
    _ = ∑ k, ∑ l, ∑ i, (R k i * R l j) * ∑ m, R m i * g k l m := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, R l j * g k l k := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      calc
        _ = ∑ i, ∑ m, (R k i * R m i) * (R l j * g k l m) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m, (∑ i, R k i * R m i) * (R l j * g k l m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
        _ = R l j * g k l k := by
          simp only [horth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]

/-- The residual of a representative pair under a signed permutation (Section 13). -/
theorem recLoc_residual_perm (hd : 1 ≤ d) {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) {F G : FieldPair d}
    (hF : F.IsRepresentative) (hG : G.IsRepresentative)
    (hρ : G.rho = actScalar R.transpose 0 F.rho) (hh : G.h = actMat R.transpose 0 F.h)
    (ω : Realization d) (m : ℕ) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      G.residual (ω.perm R) m (PDE.matVecMul R.transpose x) =
        PDE.matVecMul R.transpose (F.residual ω m x) := by
  obtain ⟨hFl, hFll⟩ := recLoc_pair_locallyIntegrable hd hF
  obtain ⟨hGl, hGll⟩ := recLoc_pair_locallyIntegrable hd hG
  have hRR : R.transpose * R = 1 := hR.transpose_mul_self
  have hRR' : R * R.transpose = 1 := hR.mul_transpose_self
  let T : PDE.Vec d ≃L[ℝ] PDE.Vec d :=
    (Matrix.toLinearEquiv' R.transpose
      (invertibleOfRightInverse R.transpose R hRR)).toContinuousLinearEquiv
  have hTs (y : PDE.Vec d) : T.symm y = R *ᵥ y := by
    apply T.injective
    rw [T.apply_symm_apply]
    change y = R.transpose *ᵥ (R *ᵥ y)
    rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have hact (u : PDE.Vec d → ℝ) : actScalar R.transpose 0 u = fun y => u (R *ᵥ y) := by
    funext y
    have h0 : (latticePoint (0 : Fin d → ℤ)) = 0 := by
      funext i
      exact Int.cast_zero
    change u (R.transpose.transpose *ᵥ (y - latticePoint 0)) = u (R *ᵥ y)
    rw [Matrix.transpose_transpose, h0, sub_zero]
  have hta (w : PDE.Vec d) : PDE.transposeAction T.symm w = R.transpose *ᵥ w := by
    funext i
    rw [PDE.transposeAction_apply, hTs]
    change ∑ k, w k * (R *ᵥ Pi.single i 1) k = ∑ k, R k i * w k
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    exact mul_comm _ _
  have hmp : MeasurePreserving (fun y : PDE.Vec d => R *ᵥ y) volume volume :=
    Homogenization.measurePreserving_matVecMul_signedPermutation hR
  have hloc {f : PDE.Vec d → ℝ} (hf : LocallyIntegrable f volume) :
      LocallyIntegrable (fun y => f (R *ᵥ y)) volume :=
    recLoc_locallyIntegrable_comp (Homogenization.signedPermutationHomeomorph R hR) hmp hf
  have hcomp {u : PDE.Vec d → ℝ} {Du : PDE.Vec d → PDE.Vec d}
      (h : PDE.HasWeakGradientOn Set.univ u Du) (hu : LocallyIntegrable u volume)
      (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume) :
      PDE.HasWeakGradientOn Set.univ (fun y => u (R *ᵥ y))
        (fun y => R.transpose *ᵥ Du (R *ᵥ y)) := by
    have hres : PDE.volumeOn (Set.univ : Set (PDE.Vec d)) = volume := Measure.restrict_univ
    have h' := h.comp_linearEquiv_symm (by rw [hres]; exact hu)
      (fun j => by rw [hres]; exact hDu j) T
    rw [image_univ_of_surjective T.surjective] at h'
    simpa only [hta, hTs] using h'
  have hlocT {Du : PDE.Vec d → PDE.Vec d}
      (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume) (i : Fin d) :
      LocallyIntegrable (fun y => (R.transpose *ᵥ Du (R *ᵥ y)) i) volume := by
    exact recLoc_locallyIntegrable_sum Finset.univ fun k =>
      (hloc (hDu k)).smul (R.transpose i k)
  have h1 : G.drho =ᵐ[volume] fun y => R.transpose *ᵥ F.drho (R *ᵥ y) := by
    refine updRes_grad_ae_eq (u := G.rho) hG.2.2.1 ?_ hGl (hlocT hFl)
    rw [hρ, hact]
    exact hcomp hF.2.2.1 hF.1.locallyIntegrable hFl
  have h2 (i j : Fin d) : G.dh i j =ᵐ[volume] fun y =>
      (FieldPair.perm R F).dh i j y := by
    have hentry (k l : Fin d) : Continuous fun x => F.h x k l :=
      (continuous_apply l).comp ((continuous_apply k).comp hF.2.1)
    have hsum (a : Fin d) := recLoc_weakPartial_sum (i := a)
      (Finset.univ : Finset (Fin d × Fin d)) (fun q => R q.1 i * R q.2 j)
      (u := fun q y => F.h (R *ᵥ y) q.1 q.2)
      (g := fun q y => (R.transpose *ᵥ F.dh q.1 q.2 (R *ᵥ y)) a)
      (fun q _ => hcomp (hF.2.2.2.1 q.1 q.2) (hentry q.1 q.2).locallyIntegrable
        (hFll q.1 q.2) a)
      (fun q _ => hloc (hentry q.1 q.2).locallyIntegrable)
      (fun q _ => hlocT (hFll q.1 q.2) a)
    have hval : (fun y => G.h y i j) = fun y =>
        ∑ q : Fin d × Fin d, (R q.1 i * R q.2 j) * F.h (R *ᵥ y) q.1 q.2 := by
      funext y
      have h0 : (latticePoint (0 : Fin d → ℤ)) = 0 := by
        funext a
        exact Int.cast_zero
      rw [hh]
      change (R.transpose * F.h (R.transpose.transpose *ᵥ (y - latticePoint 0)) *
        R.transpose.transpose) i j = _
      rw [Matrix.transpose_transpose, h0, sub_zero, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Matrix.transpose_apply]
        ring
    have hgrad (a : Fin d) : (fun y => (FieldPair.perm R F).dh i j y a) = fun y =>
        ∑ q : Fin d × Fin d, (R q.1 i * R q.2 j) *
          (R.transpose *ᵥ F.dh q.1 q.2 (R *ᵥ y)) a := by
      funext y
      change (∑ k : Fin d, ∑ l : Fin d,
        (R k i * R l j) • (R.transpose *ᵥ F.dh k l (R *ᵥ y))) a = _
      rw [Fintype.sum_prod_type, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_apply]
      rfl
    refine updRes_grad_ae_eq (u := fun x => G.h x i j) (hG.2.2.2.1 i j) ?_ (hGll i j) ?_
    · intro a
      rw [hval, hgrad]
      exact (hsum a).1
    · intro a
      rw [hgrad]
      exact (hsum a).2.2
  have h12 : ∀ᵐ y ∂(volume : Measure (PDE.Vec d)),
      G.drho y = R.transpose *ᵥ F.drho (R *ᵥ y) ∧
        ∀ i j, G.dh i j y = (FieldPair.perm R F).dh i j y :=
    h1.and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h2 i j)
  have hmp' : MeasurePreserving (fun y : PDE.Vec d => R.transpose *ᵥ y) volume volume :=
    Homogenization.measurePreserving_matVecMul_signedPermutation hR.transpose
  have h' := hmp'.quasiMeasurePreserving.ae h12
  filter_upwards [h'] with x hx
  have hRx : R *ᵥ (R.transpose *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
  rw [hRx] at hx
  have hr : G.rho (R.transpose *ᵥ x) = F.rho x := by
    rw [hρ, hact]
    exact congrArg F.rho hRx
  funext j
  change ((R.transpose * ω.a (R *ᵥ (R.transpose *ᵥ x)) * R).transpose *ᵥ
        G.drho (R.transpose *ᵥ x)) j +
      G.rho (R.transpose *ᵥ x) * (R.transpose *ᵥ ω.b m (R *ᵥ (R.transpose *ᵥ x))) j -
      ∑ i, G.dh i j (R.transpose *ᵥ x) i =
    (R.transpose *ᵥ fun j => ((ω.a x).transpose *ᵥ F.drho x) j + F.rho x * ω.b m x j -
      ∑ i, F.dh i j x i) j
  have hfirst : (R.transpose * ω.a x * R).transpose *ᵥ (R.transpose *ᵥ F.drho x) =
      R.transpose *ᵥ ((ω.a x).transpose *ᵥ F.drho x) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRR',
      Matrix.mul_one]
  have hdiv : ∑ i, G.dh i j (R.transpose *ᵥ x) i =
      (R.transpose *ᵥ fun l => ∑ k, F.dh k l x k) j := by
    have hterm (i : Fin d) : G.dh i j (R.transpose *ᵥ x) i =
        ∑ k, ∑ l, (R k i * R l j) * ∑ a, R a i * F.dh k l x a := by
      rw [hx.2]
      change (∑ k : Fin d, ∑ l : Fin d,
        (R k i * R l j) • (R.transpose *ᵥ F.dh k l (R *ᵥ (R.transpose *ᵥ x)))) i = _
      rw [hRx, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_apply]
      rfl
    simp only [hterm]
    exact recLoc_sum_orthogonal hRR' (fun k l a => F.dh k l x a) j
  have hsplit : (fun j => ((ω.a x).transpose *ᵥ F.drho x) j + F.rho x * ω.b m x j -
        ∑ i, F.dh i j x i) =
      (ω.a x).transpose *ᵥ F.drho x + F.rho x • ω.b m x - fun l => ∑ k, F.dh k l x k := rfl
  rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hRx, hx.1, hfirst, hr,
    hdiv]
  rfl

end IsotropicDrift.Construction

end

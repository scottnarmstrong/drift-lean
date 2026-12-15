/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_holes_semialgebraic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The positive index of a symmetric matrix depends semialgebraically on its entries

Support for the proof step `s.holes#measurability` (Section 7).  The positive index of
a real symmetric matrix is the largest dimension of a subspace on which its quadratic form is
positive.  It can be read from any representation `c·Mc = ∑_j w_j (L c)_j²` with `L` surjective
(Sylvester), and symmetric elimination shows that it is a semialgebraically measurable function
of a symmetric matrix of polynomials.
-/

public section

open Set Matrix MvPolynomial Module

namespace IsotropicDrift.GraphNodesB

/-- The positive index of a real matrix. -/
@[expose] noncomputable def graphNodeBPosIndex {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ (ι → ℝ), finrank ℝ W = k ∧
    ∀ c ∈ W, c ≠ 0 → 0 < c ⬝ᵥ (M *ᵥ c)}

/-- A representation `c·Mc = ∑_j w_j (L c)_j²` with surjective `L`. -/
@[expose] def GraphNodeBRep {ι J : Type*} [Fintype ι] [Fintype J] (M : Matrix ι ι ℝ)
    (w : J → ℝ) (L : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) : Prop :=
  Function.Surjective L ∧ ∀ c, c ⬝ᵥ (M *ᵥ c) = ∑ j, w j * L c j ^ 2

/-- **Sylvester's law of inertia**: the positive index is the number of positive weights of any
representation. -/
theorem graphNodeB_posIndex_of_rep {ι J : Type*} [Fintype ι] [Fintype J]
    {M : Matrix ι ι ℝ} {w : J → ℝ} {L : (ι → ℝ) →ₗ[ℝ] (J → ℝ)}
    (h : GraphNodeBRep M w L) :
    graphNodeBPosIndex M = Fintype.card {j // 0 < w j} := by
  classical
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.1)
    let E : ({j // 0 < w j} → ℝ) →ₗ[ℝ] (J → ℝ) :=
      { toFun := fun v j => if hj : 0 < w j then v ⟨j, hj⟩ else 0
        map_add' := fun u v => by
          funext j
          by_cases hj : 0 < w j <;> simp [hj]
        map_smul' := fun a v => by
          funext j
          by_cases hj : 0 < w j <;> simp [hj] }
    have hLS (v : J → ℝ) : L (S v) = v := LinearMap.congr_fun hS v
    have hinj : Function.Injective (S.comp E) := by
      intro u v huv
      have h1 : E u = E v := by
        have := congrArg L huv
        simpa only [LinearMap.comp_apply, hLS] using this
      funext ⟨j, hj⟩
      have h2 := congrFun h1 j
      simpa [E, hj] using h2
    refine ⟨LinearMap.range (S.comp E), ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card]
    · rintro c ⟨v, rfl⟩ hc
      have hv : v ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
      obtain ⟨⟨j, hj⟩, hvj⟩ := Function.ne_iff.mp hv
      rw [h.2, LinearMap.comp_apply, hLS]
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hk : 0 < w k
        · exact mul_nonneg hk.le (sq_nonneg _)
        · simp [E, hk]
      · have e : E v j = v ⟨j, hj⟩ := by simp [E, hj]
        rw [e]
        exact mul_pos hj (sq_pos_of_ne_zero hvj)
  · rintro k ⟨W, rfl, hW⟩
    let P : W →ₗ[ℝ] ({j // 0 < w j} → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Subtype.val : {j // 0 < w j} → J)).comp (L.comp W.subtype)
    have hinj : Function.Injective P := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      by_contra h0
      have h1 := hW c.1 c.2 fun h => h0 (Subtype.ext h)
      rw [h.2] at h1
      refine absurd h1 (not_lt.mpr (Finset.sum_nonpos fun j _ => ?_))
      by_cases hj : 0 < w j
      · have h2 : L c.1 j = 0 := congrFun hc ⟨j, hj⟩
        rw [h2, zero_pow two_ne_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (sq_nonneg _)
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [finrank_fintype_fun_eq_card] at h

/-- A real symmetric matrix has a representation, from its eigenvectors. -/
theorem graphNodeB_exists_rep {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : Mᵀ = M) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (L : (ι → ℝ) →ₗ[ℝ] (J → ℝ)),
      GraphNodeBRep M w L := by
  classical
  have hH : M.IsHermitian := isHermitian_iff_isSymm.2 hM
  let U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hdec : M = U * diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    have e : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℝ) = hH.eigenvalues := rfl
    rwa [e] at h
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let J := {k : Fin n // hH.eigenvalues (e.symm k) ≠ 0}
  let L : (ι → ℝ) →ₗ[ℝ] (J → ℝ) :=
    (LinearMap.funLeft ℝ ℝ fun j : J => e.symm j.1).comp (Matrix.toLin' Uᵀ)
  refine ⟨J, inferInstance, fun j => hH.eigenvalues (e.symm j.1), L, ?_, fun c => ?_⟩
  · intro t
    let y : ι → ℝ := fun i =>
      if h : hH.eigenvalues (e.symm (e i)) ≠ 0 then t ⟨e i, h⟩ else 0
    refine ⟨U *ᵥ y, ?_⟩
    have h : Uᵀ *ᵥ (U *ᵥ y) = y := by rw [mulVec_mulVec, hU, one_mulVec]
    funext j
    change (Uᵀ *ᵥ (U *ᵥ y)) (e.symm j.1) = t j
    rw [h]
    have h1 : hH.eigenvalues (e.symm (e (e.symm j.1))) ≠ 0 := by
      rw [Equiv.apply_symm_apply]
      exact j.2
    simp only [y, dite_eq_left h1]
    congr 1
    exact Subtype.ext (e.apply_symm_apply j.1)
  · set z : ι → ℝ := Uᵀ *ᵥ c with hz
    have hq : c ⬝ᵥ (M *ᵥ c) = ∑ i, hH.eigenvalues i * z i ^ 2 := by
      conv_lhs => rw [hdec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, ← hz]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_diagonal]
        ring
    have hsplit : ∑ i, hH.eigenvalues i * z i ^ 2 =
        ∑ k : Fin n, hH.eigenvalues (e.symm k) * z (e.symm k) ^ 2 :=
      (e.symm.sum_comp fun i => hH.eigenvalues i * z i ^ 2).symm
    rw [hq, hsplit]
    change _ = ∑ j : J, hH.eigenvalues (e.symm j.1) * z (e.symm j.1) ^ 2
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => hH.eigenvalues (e.symm k) ≠ 0)
      (fun k => by simp) fun k => hH.eigenvalues (e.symm k) * z (e.symm k) ^ 2,
      Finset.sum_filter_of_ne]
    intro k _ hk h0
    exact hk (by rw [h0, zero_mul])

/-- Positive multiples have the same positive index. -/
theorem graphNodeB_posIndex_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) {t : ℝ}
    (ht : 0 < t) : graphNodeBPosIndex (t • M) = graphNodeBPosIndex M := by
  unfold graphNodeBPosIndex
  congr 1
  ext k
  refine exists_congr fun W => and_congr_right fun _ => forall_congr' fun c =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pos_iff_of_pos_left ht]

/-- Congruent symmetric matrices have the same positive index. -/
theorem graphNodeB_posIndex_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} (hM : Mᵀ = M) (hA : IsUnit A.det) :
    graphNodeBPosIndex (Aᵀ * M * A) = graphNodeBPosIndex M := by
  obtain ⟨J, hJ, w, L, h⟩ := graphNodeB_exists_rep hM
  have h' : GraphNodeBRep (Aᵀ * M * A) w (L.comp (Matrix.toLin' A)) := by
    refine ⟨h.1.comp fun y => ⟨A⁻¹ *ᵥ y, ?_⟩, fun c => ?_⟩
    · change A *ᵥ (A⁻¹ *ᵥ y) = y
      rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
    · have e : c ⬝ᵥ ((Aᵀ * M * A) *ᵥ c) = (A *ᵥ c) ⬝ᵥ (M *ᵥ (A *ᵥ c)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [e, h.2]
      rfl
  rw [graphNodeB_posIndex_of_rep h', graphNodeB_posIndex_of_rep h]

/-- **Symmetric elimination**: splitting off a nonzero diagonal entry. -/
theorem graphNodeB_posIndex_pivot {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : Mᵀ = M) (i : Fin (m + 1)) (hi : M i i ≠ 0) :
    graphNodeBPosIndex M = (if 0 < M i i then 1 else 0) +
      graphNodeBPosIndex (Matrix.of fun j k : Fin m =>
        M (i.succAbove j) (i.succAbove k) -
          M (i.succAbove j) i * M i (i.succAbove k) / M i i) := by
  classical
  have hsym (a b : Fin (m + 1)) : M a b = M b a := by
    have h := congrFun (congrFun hM b) a
    exact h
  set N : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k : Fin m =>
    M (i.succAbove j) (i.succAbove k) - M (i.succAbove j) i * M i (i.succAbove k) / M i i
    with hN
  have hNs : Nᵀ = N := by
    ext j k
    simp only [hN, transpose_apply, of_apply, hsym (i.succAbove k) (i.succAbove j),
      hsym (i.succAbove k) i, hsym i (i.succAbove j)]
    ring
  obtain ⟨J, hJ, w, L, h⟩ := graphNodeB_exists_rep hNs
  let β : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ k : Fin m, (M i (i.succAbove k)) • LinearMap.proj (i.succAbove k)
  have hβ (c : Fin (m + 1) → ℝ) : β c = ∑ k, M i (i.succAbove k) * c (i.succAbove k) := by
    simp [β, LinearMap.sum_apply]
  let R : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.funLeft ℝ ℝ i.succAbove
  let ℓ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i + (M i i)⁻¹ • β
  let L' : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Option J → ℝ) :=
    LinearMap.pi fun o => o.elim ℓ fun j => (LinearMap.proj j).comp (L.comp R)
  let w' : Option J → ℝ := fun o => o.elim (M i i) w
  have h' : GraphNodeBRep M w' L' := by
    refine ⟨fun t => ?_, fun c => ?_⟩
    · obtain ⟨v, hv⟩ := h.1 fun j => t (some j)
      let c : Fin (m + 1) → ℝ := i.insertNth
        (t none - (M i i)⁻¹ * ∑ k, M i (i.succAbove k) * v k) v
      have hR : R c = v := by
        funext k
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i _ v k
      refine ⟨c, funext fun o => ?_⟩
      cases o with
      | none =>
        change c i + (M i i)⁻¹ * β c = t none
        have h1 : β c = ∑ k, M i (i.succAbove k) * v k := by
          rw [hβ]
          exact Finset.sum_congr rfl fun k _ => by rw [← congrFun hR k]; rfl
        have h2 : c i = t none - (M i i)⁻¹ * ∑ k, M i (i.succAbove k) * v k :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) i _ v
        rw [h1, h2, sub_add_cancel]
      | some j =>
        change L (R c) j = t (some j)
        rw [hR, hv]
    · have hsum : ∑ o, w' o * L' c o ^ 2 =
          M i i * ℓ c ^ 2 + ∑ j, w j * L (R c) j ^ 2 := by
        rw [Fintype.sum_option]
        rfl
      rw [hsum, ← h.2]
      set v : Fin m → ℝ := R c with hv
      have hvk (k : Fin m) : v k = c (i.succAbove k) := rfl
      have hb : β c = ∑ k, M i (i.succAbove k) * v k := hβ c
      have hl : ℓ c = c i + (M i i)⁻¹ * β c := rfl
      have hMc : c ⬝ᵥ (M *ᵥ c) = M i i * c i ^ 2 + 2 * c i * β c +
          ∑ j, ∑ k, v j * (M (i.succAbove j) (i.succAbove k) * v k) := by
        unfold dotProduct mulVec dotProduct
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
        have h1 : ∑ x, c (i.succAbove x) * ∑ k, M (i.succAbove x) k * c k =
            c i * β c +
              ∑ j, ∑ k, v j * (M (i.succAbove j) (i.succAbove k) * v k) := by
          rw [hb, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_succAbove _ i, mul_add, Finset.mul_sum]
          congr 1
          rw [hsym (i.succAbove j) i, hvk]
          ring
        rw [h1, ← hb.trans (Finset.sum_congr rfl fun k _ => by rw [hvk])]
        simp only [hvk]
        ring
      have hNv : v ⬝ᵥ (N *ᵥ v) =
          (∑ j, ∑ k, v j * (M (i.succAbove j) (i.succAbove k) * v k)) -
            β c ^ 2 / M i i := by
        have hb2 : β c ^ 2 / M i i =
            ∑ j, ∑ k, v j * (M (i.succAbove j) i * M i (i.succAbove k) / M i i * v k) := by
          rw [hb, sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsym (i.succAbove j) i]
          ring
        rw [hb2, ← Finset.sum_sub_distrib]
        unfold dotProduct mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hN, of_apply]
        ring
      rw [hMc, hNv, hl]
      field_simp
      ring
  rw [graphNodeB_posIndex_of_rep h', graphNodeB_posIndex_of_rep h, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fintype.sum_option]
  rfl

variable {n : ℕ}

/-- Elimination step on the set where a diagonal entry does not vanish. -/
private theorem graphNodeB_saFun_posIndex_step {m : ℕ}
    (ih : ∀ M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ), Mᵀ = M →
      GraphNodeBSAFun fun x => graphNodeBPosIndex (M.map (eval x)))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) ℝ)) (hM : Mᵀ = M)
    (i : Fin (m + 1)) :
    ∃ g : (Fin n → ℝ) → ℕ, GraphNodeBSAFun g ∧
      ∀ x, eval x (M i i) ≠ 0 → graphNodeBPosIndex (M.map (eval x)) = g x := by
  classical
  have hsym (a b : Fin (m + 1)) : M a b = M b a := congrFun (congrFun hM b) a
  let N : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) := Matrix.of fun j k =>
    M i i * (M i i * M (i.succAbove j) (i.succAbove k) -
      M (i.succAbove j) i * M i (i.succAbove k))
  have hN : Nᵀ = N := by
    ext1 j k
    simp only [N, transpose_apply, of_apply, hsym (i.succAbove k) (i.succAbove j),
      hsym (i.succAbove k) i, hsym i (i.succAbove j)]
    ring
  refine ⟨fun x => (if SignType.sign (eval x (M i i)) = 1 then 1 else 0) +
    graphNodeBPosIndex (N.map (eval x)), ?_, fun x hx => ?_⟩
  · exact graphNodeB_saFun_comp (graphNodeB_saFun_prod (graphNodeB_saFun_sign (M i i))
      (ih N hN)) fun v => (if v.1 = 1 then 1 else 0) + v.2
  have hMx : (M.map (eval x))ᵀ = M.map (eval x) := by
    rw [← transpose_map, hM]
  have h := graphNodeB_posIndex_pivot hMx i (by simpa using hx)
  have e : N.map (eval x) = (eval x (M i i)) ^ 2 • Matrix.of fun j k : Fin m =>
      (M.map (eval x)) (i.succAbove j) (i.succAbove k) -
        (M.map (eval x)) (i.succAbove j) i * (M.map (eval x)) i (i.succAbove k) /
          (M.map (eval x)) i i := by
    ext1 j k
    simp only [N, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub]
    field_simp
  simp only [sign_eq_one_iff]
  rw [h, e, graphNodeB_posIndex_smul _ (by positivity)]
  simp only [map_apply]
  rfl

/-- **The positive index of a symmetric polynomial matrix is semialgebraically measurable.** -/
theorem graphNodeB_saFun_posIndex (m : ℕ)
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (hM : Mᵀ = M) :
    GraphNodeBSAFun fun x => graphNodeBPosIndex (M.map (eval x)) := by
  classical
  induction m with
  | zero =>
    have h : (fun x => graphNodeBPosIndex (M.map (eval x))) = fun _ => 0 := by
      funext x
      have hr : GraphNodeBRep (M.map (eval x)) (fun j : Fin 0 => (0 : ℝ)) 0 :=
        ⟨fun t => ⟨0, Subsingleton.elim _ _⟩, fun c => by simp [dotProduct]⟩
      rw [graphNodeB_posIndex_of_rep hr, Fintype.card_eq_zero]
    rw [h]
    exact graphNodeB_saFun_const 0
  | succ m ih =>
    let κ (x : Fin n → ℝ) (i j : Fin (m + 1)) : Bool := decide (eval x (M i j) = 0)
    have hκ : GraphNodeBSAFun κ := graphNodeB_saFun_pi fun i =>
      graphNodeB_saFun_pi fun j => graphNodeB_saFun_isZero (M i j)
    refine graphNodeB_saFun_cases hκ fun k _ => ?_
    by_cases hdiag : ∃ i, k i i = false
    · obtain ⟨i, hi⟩ := hdiag
      obtain ⟨g, hg, he⟩ := graphNodeB_saFun_posIndex_step ih M hM i
      refine ⟨g, hg, fun x hx => he x fun h0 => ?_⟩
      have h1 : κ x i i = false := by rw [hx]; exact hi
      simp [κ, h0] at h1
    by_cases hoff : ∃ i j, k i j = false
    · obtain ⟨i, j, hij⟩ := hoff
      have hne : i ≠ j := fun h => hdiag ⟨i, h ▸ hij⟩
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.transvection j i 1
      let AP : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) ℝ) := A.map C
      let M' := APᵀ * M * AP
      have hM' : M'ᵀ = M' := by
        simp only [M', transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
      obtain ⟨g, hg, he⟩ := graphNodeB_saFun_posIndex_step ih M' hM' i
      refine ⟨g, hg, fun x hx => ?_⟩
      have hMx : (M.map (eval x))ᵀ = M.map (eval x) := by rw [← transpose_map, hM]
      have hA : AP.map (eval x) = A := by
        ext a b
        simp [AP]
      have hmap : M'.map (eval x) = Aᵀ * M.map (eval x) * A := by
        simp only [M', Matrix.map_mul, transpose_map, hA]
      have hdet : IsUnit A.det := by
        rw [show A.det = 1 from Matrix.det_transvection_of_ne j i hne.symm 1]
        exact isUnit_one
      have hzero (a : Fin (m + 1)) : eval x (M a a) = 0 := by
        have h1 : κ x a a = k a a := by rw [hx]
        have h2 : k a a = true := by
          rcases Bool.eq_false_or_eq_true (k a a) with h | h
          · exact h
          · exact absurd ⟨a, h⟩ hdiag
        rw [h2] at h1
        simpa [κ] using h1
      have hMij : eval x (M i j) ≠ 0 := by
        have h1 : κ x i j = false := by rw [hx]; exact hij
        simpa [κ] using h1
      have hsym : eval x (M j i) = eval x (M i j) := by
        rw [show M j i = M i j from congrFun (congrFun hM i) j]
      have hentry : eval x (M' i i) = 2 * eval x (M i j) := by
        have h1 : eval x (M' i i) = (Aᵀ * M.map (eval x) * A) i i := by
          rw [← hmap]
          rfl
        have hcol : A *ᵥ Pi.single i 1 = Pi.single i 1 + Pi.single j 1 := by
          unfold A Matrix.transvection
          rw [add_mulVec, one_mulVec]
          congr 1
          funext a
          rw [single_mulVec]
          simp [Function.update_apply, Pi.single_apply]
        have h2 (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
            B i i = Pi.single i 1 ⬝ᵥ (B *ᵥ Pi.single i 1) := by
          simp [col_apply]
        rw [h1, h2 (Aᵀ * M.map (eval x) * A), ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose, hcol, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
          mulVec_single_one, mulVec_single_one]
        simp only [single_one_dotProduct, col_apply, map_apply, hzero, hsym]
        ring
      have h := he x (by
        rw [hentry]
        exact mul_ne_zero two_ne_zero hMij)
      rw [← h, hmap, graphNodeB_posIndex_congr hMx hdet]
    · refine ⟨fun _ => 0, graphNodeB_saFun_const 0, fun x hx => ?_⟩
      have h0 : M.map (eval x) = 0 := by
        ext a b
        have h1 : κ x a b = k a b := by rw [hx]
        have h2 : k a b = true := by
          rcases Bool.eq_false_or_eq_true (k a b) with h | h
          · exact h
          · exact absurd ⟨a, b, h⟩ hoff
        rw [h2] at h1
        simpa [κ] using h1
      have hr : GraphNodeBRep (M.map (eval x)) (fun j : Fin 0 => (0 : ℝ)) 0 :=
        ⟨fun t => ⟨0, Subsingleton.elim _ _⟩, fun c => by simp [h0]⟩
      rw [graphNodeB_posIndex_of_rep hr, Fintype.card_eq_zero]

end IsotropicDrift.GraphNodesB

end

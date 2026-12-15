/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.Vtilde
public import IsotropicDrift.Proofs.UpdateStage2.Defs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Proofs.UpdateStage2b.Components
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The data of the correction inside the components, and `w⁰_i` (Section 11)

* `S2bData`: the geometry, the fill operator of `p.fill`(ii), the cell solutions on `2W`
  (solenoidal for `A`), the coefficient `A` and the obstacle `Z`;
* `s2b_w0_h1`: `w⁰_i ∈ H¹(D_i)` with gradient `s2DWi`, and `∇h_i` is solenoidal for `A` in `D_i`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

/-- The data of the correction inside the components: the geometry, the fill operator of
`p.fill`(ii), the cell solutions on `2W` (solenoidal for `A`), the coefficient `A`, and the
obstacle `Z`. -/
structure S2bData (p : ConstructionParams d) (κ : KitConstants d) (kit : Kit d) (st : State d)
    (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (dlam : Label d → Vec d → Vec d)
    (V : Vec d → Vec d) (π : Vec d → ℝ) (u : (Fin d → ℤ) → Vec d → ℝ)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (A : Vec d → Mat d) (Z : Set (Vec d)) : Prop where
  dim : 3 ≤ d
  standing : κ.Standing p
  fill : FillIISpec κ p kit.fillComp
  adm : IsAdmissibleHierarchy p.S n st.labels
  field : S2bField p st (p.rShifted (n + 1)) (substepScale p n (ν + 1)) z0 dlam V
  bounded : ∀ x ∈ fillBalls st.labels 3.6, Bornology.IsBounded (comp st x)
  /-- a component whose part in `U` misses `Σ_H` is whole, and lies in `3W/2` for every cell
  with `π_W ≠ 0` on it -/
  whole : ∀ x ∈ fillBalls st.labels 3.6,
    (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ comp st x).Nonempty →
    s2Whole st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1)) x →
    comp st x ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∧
      ∀ k : Fin d → ℤ, (∃ y ∈ comp st x,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0) →
        comp st x ⊆ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ∧
          k ∈ cmpCells p n ν z z0 Pm
  cells : ∀ k ∈ cmpCells p n ν z z0 Pm,
    MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
      VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Du k) ∧
      HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (u k) (Du k)
  solenoidal : ∀ k ∈ cmpCells p n ν z z0 Pm,
    ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
      ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
        vecDot (matVecMul (A y) (Du k y)) (ψ.grad y) = 0
  coercive : ∀ B : Set (Vec d), IsOpen B → Bornology.IsBounded B →
    ∃ μ M : ℝ, 0 < μ ∧ IsBoundedCoercive A B μ M
  obstacle_meas : MeasurableSet Z
  obstacle_plateau : ∀ᵐ y ∂volume, y ∈ Z → y ∈ fillBalls st.labels 3.20
  obstacle_pi : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
    y ∈ Z → piAnn p st y = 0 ∧
      ∀ i ∈ oldRoots p st, (eBall i.center (1.62 * i.radius) ∩
        eBall (latticePoint z0) (6 * substepScale p n (ν + 1))).Nonempty → dlam i y = 0
  near : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
    y ∉ Z → (∀ ξ, vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (A y) ξ)) ∧
      ∀ ξ, vecEuclideanNorm (matVecMul (A y) ξ) ≤ 2 * vecEuclideanNorm ξ

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d} {n ν : ℕ}
  {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d}
  {π : Vec d → ℝ} {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d}
  {A : Vec d → Mat d} {Z : Set (Vec d)}

theorem s2b_isOpen_window (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem s2b_isBounded_window (z : Vec d) (r : ℝ) : Bornology.IsBounded (eBall z r) := by
  refine Metric.isBounded_closedBall.subset (t := Metric.closedBall z r) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans (le_of_lt hy)

private theorem s2b_finsum_cells_eq_sum {M : Type*} [AddCommMonoid M] {x : Vec d}
    (J : Finset (Fin d → ℤ))
    (hJ : ∀ k, k ∈ J ↔ k ∈ cmpCells p n ν z z0 Pm ∧
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x ≠ 0) (f : (Fin d → ℤ) → M)
    (hf : ∀ k, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x = 0 → f k = 0) :
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm, f k = ∑ k ∈ J, f k := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext k
  constructor
  · rintro ⟨hk, hne⟩
    exact ⟨(hJ k).mpr ⟨hk, fun h => hne (hf k h)⟩, hne⟩
  · rintro ⟨hk, hne⟩
    exact ⟨((hJ k).mp hk).1, hne⟩

/-- `w⁰_i ∈ H¹(D_i)` and `∇w⁰_i = s2DWi`; `∇h_i` is solenoidal for `A` in `D_i`. -/
theorem s2b_w0_h1 (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z) {x : Vec d}
    (hx : x ∈ fillBalls st.labels 3.6)
    (hxU : x ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    ∃ w : H1Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ comp st x),
      (∀ y, w.toFun y = s2Wi p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) V u x y) ∧
      (∀ y, w.grad y = s2DWi p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) V Du x y) ∧
      ∀ ψ : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ comp st x),
        ∫ y in eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ comp st x,
          vecDot (matVecMul (A y) (open scoped Classical in
            if s2Whole st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
                (p.rShifted (n + 1)) x then s2DH p π n ν z z0 Pm Du x y else 0))
            (ψ.grad y) = 0 := by
  classical
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  set B := U ∩ comp st x with hB
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hBo : IsOpen B := hUo.inter (s2b_isOpen_comp st x)
  have hBb : Bornology.IsBounded B := (s2b_isBounded_window _ _).subset inter_subset_left
  by_cases hw : s2Whole st U Pm (p.rShifted (n + 1)) x
  swap
  · refine ⟨0, fun y => ?_, fun y => ?_, fun ψ => ?_⟩
    · rw [s2Wi, ite_eq_right hw]
      exact congrFun H1Function.zero_toFun y
    · rw [s2DWi, ite_eq_right hw]
      exact congrFun H1Function.zero_grad y
    · simp only [ite_eq_right hw]
      have h0 : ∀ y, vecDot (matVecMul (A y) (0 : Vec d)) (ψ.grad y) = 0 := fun y => by
        simp [matVecMul, vecDot]
      simp only [h0, integral_zero]
  have hmeet : (U ∩ comp st x).Nonempty := ⟨x, hxU, s2b_mem_comp_self hx⟩
  obtain ⟨hCU, hcells⟩ := D.whole x hx hmeet hw
  have hfin := finite_cmpCells p n ν z z0 Pm
  set J := hfin.toFinset.filter fun k =>
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x ≠ 0 with hJdef
  have hJ : ∀ k, k ∈ J ↔ k ∈ cmpCells p n ν z z0 Pm ∧
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x ≠ 0 := fun k => by
    rw [hJdef, Finset.mem_filter, hfin.mem_toFinset]
  have hsub : ∀ k ∈ J, B ⊆ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) := by
    intro k hk y hy
    have h := (hcells k ⟨x, s2b_mem_comp_self hx, ((hJ k).mp hk).2⟩).1 hy.2
    have hH := D.field.side_pos
    exact cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h i).trans_le (by linarith only [hH])
  -- the cell functions on `B`
  have hpiece : ∀ k ∈ J, ∃ v : H1Function B, v.toFun = u k ∧ v.grad = Du k := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := D.cells k ((hJ k).mp hk).1
    let v : H1Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) :=
      ⟨u k, Du k, h1, h2, h3⟩
    exact ⟨v.restrict hBo (hsub k hk), H1Function.restrict_toFun v hBo (hsub k hk),
      H1Function.restrict_grad v hBo (hsub k hk)⟩
  choose v hv hvg using hpiece
  set a := s2A p π n ν z z0 Pm V x with ha
  have haff : CmpBLip B (s2Aff p st a) :=
    s2b_aff_bLip D.field.geom (s2b_isBounded_window _ _) inter_subset_left a
  let hh : H1Function B := ∑ k ∈ J.attach,
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k.1) x • v k.1 k.2
  have hhf : ∀ y, hh.toFun y = s2H p π n ν z z0 Pm u x y := by
    intro y
    have e : s2H p π n ν z z0 Pm u x y = ∑ k ∈ J,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x * u k y := by
      unfold s2H
      exact s2b_finsum_cells_eq_sum (x := x) J hJ _ fun k hk => by rw [hk, zero_mul]
    rw [e, ← Finset.sum_attach J]
    refine (cmp_H1_sum_toFun _ _ y).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [H1Function.smul_toFun]
    change _ * (v k.1 k.2).toFun y = _
    rw [hv]
  have hhg : ∀ y, hh.grad y = s2DH p π n ν z z0 Pm Du x y := by
    intro y
    have e : s2DH p π n ν z z0 Pm Du x y = ∑ k ∈ J,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x • Du k y := by
      unfold s2DH
      exact s2b_finsum_cells_eq_sum (x := x) J hJ _ fun k hk => by rw [hk, zero_smul]
    rw [e, ← Finset.sum_attach J]
    refine (cmp_H1_sum_grad _ _ y).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [H1Function.smul_grad]
    change _ • (v k.1 k.2).grad y = _
    rw [hvg]
  refine ⟨hh - cmpH1 hBo hBb haff, fun y => ?_, fun y => ?_, fun ψ => ?_⟩
  · rw [H1Function.sub_toFun]
    change hh.toFun y - (cmpH1 hBo hBb haff).toFun y = _
    rw [hhf, cmpH1_toFun, s2Wi, ite_eq_left hw, s2W0]
  · rw [H1Function.sub_grad]
    change hh.grad y - (cmpH1 hBo hBb haff).grad y = _
    rw [hhg, cmpH1_grad, s2DWi, ite_eq_left hw]
  · simp only [ite_eq_left hw]
    obtain ⟨μ, M, hμ, hco⟩ := D.coercive B hBo hBb
    have hterm : ∀ k ∈ J, IntegrableOn
        (fun y => vecDot (matVecMul (A y) (Du k y)) (ψ.grad y)) B ∧
        ∫ y in B, vecDot (matVecMul (A y) (Du k y)) (ψ.grad y) = 0 := by
      intro k hk
      have hDuk : MemVectorL2On B (Du k) := by
        have h := (v k hk).gradMemL2
        rw [hvg k hk] at h
        exact h
      refine ⟨integrableOn_vecDot_of_memVectorL2On (hco.memVectorL2On_matVecMul hDuk)
        ψ.toH1Function.gradMemL2, ?_⟩
      have hQo : IsOpen (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have h := D.solenoidal k ((hJ k).mp hk).1 (ψ.zeroExtend hQo hBo (hsub k hk))
      have e : (fun y => vecDot (matVecMul (A y) (Du k y))
            ((ψ.zeroExtend hQo hBo (hsub k hk)).grad y)) =
          B.indicator fun y => vecDot (matVecMul (A y) (Du k y)) (ψ.grad y) := by
        funext y
        change vecDot _ (B.indicator ψ.grad y) = _
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy, indicator_of_mem hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy]
          simp [vecDot]
      rw [e, integral_indicator hBo.measurableSet, Measure.restrict_restrict hBo.measurableSet,
        inter_eq_left.mpr (hsub k hk)] at h
      exact h
    have e : (fun y => vecDot (matVecMul (A y) (s2DH p π n ν z z0 Pm Du x y)) (ψ.grad y)) =
        fun y => ∑ k ∈ J, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x *
          vecDot (matVecMul (A y) (Du k y)) (ψ.grad y) := by
      funext y
      have e1 : s2DH p π n ν z z0 Pm Du x y = ∑ k ∈ J,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x • Du k y := by
        unfold s2DH
        exact s2b_finsum_cells_eq_sum (x := x) J hJ _ fun k hk => by rw [hk, zero_smul]
      have e2 : matVecMul (A y) (∑ k ∈ J,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x • Du k y) =
          ∑ k ∈ J, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x •
            matVecMul (A y) (Du k y) := by
        change (A y).mulVec _ = _
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_smul _ _ _
      rw [e1, e2]
      simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [e, integral_finsetSum _ fun k hk => (hterm k hk).1.const_mul _]
    exact Finset.sum_eq_zero fun k hk => by
      rw [integral_const_mul, (hterm k hk).2, mul_zero]

end IsotropicDrift.UpdateStage2b

end

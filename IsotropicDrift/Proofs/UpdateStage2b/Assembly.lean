/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.Local
import IsotropicDrift.Proofs.UpdateStage2b.Sobolev
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Foundations.SweepCore.DisjointLp
import IsotropicDrift.Foundations.DirichletDual.DualBridge

/-!
# `Ψ_#` on all the components (Section 11)

* `s2bRoot`: a root point `x_i` in `U ∩ D̂_i` for each component;
* `s2b_assembly`: with this root, there are solutions `m_i` such that `Ψ_# = s2Psi …` lies in
  `H¹₀(U)`, equals `Ψ⁰` off `⋃ D_i`, differs from `Ψ⁰` by an element of `H¹₀(⋃ D_i)`, satisfies
  `∇·A(Ṽ + ∇Ψ_#) = 0` in `⋃ D_i`, and
  `‖∇(Ψ_# - Ψ⁰)‖_{L²(⋃D_i ∖ Z)} ≤ (5 C_f + 5)(‖∇d + k‖_{L²(⋃D_i∖Z)} + ‖k‖_{L²(⋃D_i∖Z)})`,
  `C_f = C^{n+1}` the constant of `p.fill`(ii)(a).
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

open scoped Classical in
/-- The root `x_i` of the component `C`: a point of `U ∩ C`. -/
noncomputable def s2bRoot (U C : Set (Vec d)) : Vec d :=
  if h : (U ∩ C).Nonempty then h.choose else 0

theorem s2bRoot_mem {U C : Set (Vec d)} (h : (U ∩ C).Nonempty) : s2bRoot U C ∈ U ∩ C := by
  rw [s2bRoot, dite_eq_left h]
  exact h.choose_spec

/-- The root of a listed component is a point of `H(3.6) ∩ U` with that component. -/
theorem s2bRoot_spec {st : State d} {U C : Set (Vec d)} (hC : C ∈ s2bComps st U) :
    s2bRoot U C ∈ fillBalls st.labels 3.6 ∧ s2bRoot U C ∈ U ∧
      comp st (s2bRoot U C) = C := by
  have h := s2bRoot_mem (s2b_nonempty_inter hC)
  have h2 := s2b_eq_comp_of_mem hC h.2
  obtain ⟨x, hx, rfl⟩ := hC
  exact ⟨s2b_comp_subset st x h.2, h.1, h2⟩

private theorem s2b_vecLpNorm_le_of_sq {S : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : VecMemLp 2 S F) (hG : VecMemLp 2 S G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ x in S, vecNormSq (F x) ≤ c ^ 2 * ∫ x in S, vecNormSq (G x)) :
    vecLpNorm 2 S F ≤ ENNReal.ofReal c * vecLpNorm 2 S G := by
  have hfin : ∀ W : Vec d → Vec d, VecMemLp 2 S W → vecLpNorm 2 S W ≠ ⊤ := fun W hW =>
    (show MemVectorL2On S W from hW).memLp_vecEuclideanNorm.eLpNorm_ne_top
  have hF' := Foundations.DirichletDual.vecLpNorm_two_toReal (U := S) (F := F) hF
  have hG' := Foundations.DirichletDual.vecLpNorm_two_toReal (U := S) (F := G) hG
  rw [← ENNReal.ofReal_toReal (hfin F hF), ← ENNReal.ofReal_toReal (hfin G hG),
    ← ENNReal.ofReal_mul hc, hF', hG']
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem s2b_aemeasurable_vec {S : Set (Vec d)} {F : Vec d → Vec d}
    (hF : VecMemLp 2 S F) : AEMeasurable F (volume.restrict S) :=
  AEMeasurable.of_eval fun i => (hF i).aestronglyMeasurable.aemeasurable

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d} {n ν : ℕ}
  {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d}
  {π : Vec d → ℝ} {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d}
  {A : Vec d → Mat d} {Z : Set (Vec d)}

/-- **`Ψ_#`**, its membership, its equation and the reduction of `e.upd.local` to the local
errors. -/
theorem s2b_assembly (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) :
    let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
    let S := substepScale p n (ν + 1)
    let root := s2bRoot U
    let X := fun y => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root (comp st y)) y +
      s2Ki p st π n ν z z0 Pm U dlam S V (root (comp st y)) y
    let K := fun y => s2Ki p st π n ν z z0 Pm U dlam S V (root (comp st y)) y
    ∃ (mf : Set (Vec d) → Vec d → ℝ) (DΨs : Vec d → Vec d),
      let Ψs := s2Psi p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u root mf
      IsW10pIn 2 U Ψs DΨs ∧
      IsW10pIn 2 (testHoleSet st U) (fun y => Ψs y - Ψ0.toH1Function.toFun y)
        (fun y => DΨs y - Ψ0.toH1Function.grad y) ∧
      (∀ y, y ∉ testHoleSet st U →
        Ψs y = Ψ0.toH1Function.toFun y ∧ DΨs y = Ψ0.toH1Function.grad y) ∧
      (∀ ψ : H10Function (testHoleSet st U),
        IntegrableOn (fun y => vecDot (matVecMul (A y)
          (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y)) (testHoleSet st U) ∧
        ∫ y in testHoleSet st U, vecDot (matVecMul (A y)
          (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) = 0) ∧
      (∀ C ∈ s2bComps st U, ∃ Dm : Vec d → Vec d,
        ∃ DF : Vec d → Vec d,
        IsDirichletSolution (U ∩ C) A (fun y => matVecMul (A y)
          (s2Ki p st π n ν z z0 Pm U dlam S V (root C) y + DF y)) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (mf C) Dm ∧
        IsW10pIn 2 (U ∩ C)
          (fun y => s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u (root C) y -
            s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (root C) y)
          (fun y => DF y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root C) y) ∧
        (∀ᵐ y ∂volume.restrict (U ∩ C),
          (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧ (y ∈ Z → DF y = 0))) ∧
      vecLpNorm 2 (testHoleSet st U \ Z) (fun y => DΨs y - Ψ0.toH1Function.grad y) ≤
        ENNReal.ofReal (5 * κ.C ^ (n + 1) + 5) *
          (vecLpNorm 2 (testHoleSet st U \ Z) X + vecLpNorm 2 (testHoleSet st U \ Z) K) ∧
      AEMeasurable X (volume.restrict (testHoleSet st U)) ∧
      AEMeasurable K (volume.restrict (testHoleSet st U)) := by
  classical
  intro U S root X K
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  have hfin : (s2bComps st U).Finite := s2b_finite_comps D.adm hUb
  set T := testHoleSet st U with hT
  have hTo : IsOpen T := s2b_isOpen_testHoleSet hUo
  have hTU : T ⊆ U := s2b_testHoleSet_subset st U
  -- the local solutions
  have hloc : ∀ C : Set (Vec d), ∃ (DF : Vec d → Vec d) (m : Vec d → ℝ) (Dm : Vec d → Vec d),
      C ∈ s2bComps st U →
      LocalConcl p κ kit st n ν z z0 Pm dlam V π u Du A Z Ψ0 (root C) (U ∩ C) DF m Dm := by
    intro C
    by_cases hC : C ∈ s2bComps st U
    swap
    · exact ⟨0, 0, 0, fun h => absurd h hC⟩
    obtain ⟨h1, h2, h3⟩ := s2bRoot_spec hC
    have key : ∀ (x : Vec d), x ∈ fillBalls st.labels 3.6 → x ∈ U → ∀ B : Set (Vec d),
        comp st x = B → ∃ (DF : Vec d → Vec d) (m : Vec d → ℝ) (Dm : Vec d → Vec d),
          LocalConcl p κ kit st n ν z z0 Pm dlam V π u Du A Z Ψ0 x (U ∩ B) DF m Dm := by
      intro x hx hxU B hB
      subst hB
      exact s2b_local D Ψ0 hx hxU
    obtain ⟨DF, m, Dm, h⟩ := key (root C) h1 h2 C h3
    exact ⟨DF, m, Dm, fun _ => h⟩
  choose DF mf Dm hl using hloc
  set DΨs : Vec d → Vec d := fun y => if y ∈ T then
    s2DWi p st π n ν z z0 Pm U V Du (root (comp st y)) y + DF (comp st y) y + Dm (comp st y) y
    else Ψ0.toH1Function.grad y with hDΨs
  set Ψs := s2Psi p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u root mf with hΨs
  -- on one piece
  have hpiece : ∀ C ∈ s2bComps st U, ∀ y ∈ U ∩ C,
      comp st y = C ∧ y ∈ T ∧
      Ψs y - Ψ0.toH1Function.toFun y =
        (s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u (root C) y -
          s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (root C) y) + mf C y ∧
      DΨs y - Ψ0.toH1Function.grad y =
        (DF C y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root C) y) + Dm C y := by
    intro C hC y hy
    have hc : comp st y = C := s2b_eq_comp_of_mem hC hy.2
    have hyT : y ∈ T := s2b_piece_subset hC hy
    refine ⟨hc, hyT, ?_, ?_⟩
    · have e : Ψs y = s2Wi p st π n ν z z0 Pm U V u (root C) y +
          s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u (root C) y +
            mf C y := by
        rw [hΨs, s2Psi, ite_eq_left hyT, hc]
      rw [e, s2D]
      ring
    · have e : DΨs y = s2DWi p st π n ν z z0 Pm U V Du (root C) y + DF C y + Dm C y := by
        simp only [hDΨs, ite_eq_left hyT, hc]
      rw [e, s2DD]
      abel
  have hoff : ∀ y, y ∉ T → Ψs y = Ψ0.toH1Function.toFun y ∧ DΨs y = Ψ0.toH1Function.grad y := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [hΨs, s2Psi, ite_eq_right hy]
    · simp only [hDΨs, ite_eq_right hy]
  -- `Ψ_# - Ψ⁰ ∈ H¹₀(⋃ D_i)`
  set t := hfin.toFinset with ht
  have htm : ∀ C, C ∈ t ↔ C ∈ s2bComps st U := fun C => hfin.mem_toFinset
  have hsum := s2b_isW10pIn_sum_indicator t (U := T) hTo (S := fun C => U ∩ C)
    (fun C hC => hUo.inter (s2b_isOpen_of_mem ((htm C).mp hC)))
    (fun C hC => s2b_piece_subset ((htm C).mp hC))
    (g := fun C y => (s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
      (root C) y - s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (root C) y) + mf C y)
    (Dg := fun C y => (DF C y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root C) y)
      + Dm C y)
    (fun C hC => by
      have hC' := (htm C).mp hC
      have h := hl C hC'
      have h1 := h.2.2.1
      have h2 := h.2.2.2.2.2.1.2.2.2.2.2.2.1
      have h3 := Foundations.PatchB.isW10pIn_comb h1 h2 1
      simpa only [sub_zero, one_mul, one_smul] using h3)
  have hsingle : ∀ y ∈ T, ∀ {M : Type} [AddCommMonoid M] (f : Set (Vec d) → Vec d → M),
      ∑ C ∈ t, (U ∩ C).indicator (f C) y = f (comp st y) y := by
    intro y hy M _ f
    have hy' : y ∈ U ∩ fillBalls st.labels 3.6 := by
      rwa [hT, s2b_testHoleSet_eq] at hy
    have hC : comp st y ∈ s2bComps st U := s2b_comp_mem hy'.2 hy'.1
    have hyC : y ∈ U ∩ comp st y := ⟨hy'.1, s2b_mem_comp_self hy'.2⟩
    rw [Finset.sum_eq_single_of_mem _ ((htm _).mpr hC) fun C hCt hne => ?_,
      indicator_of_mem hyC]
    refine indicator_of_notMem (fun h => hne ?_) _
    exact (s2b_eq_comp_of_mem ((htm C).mp hCt) h.2).symm
  have hsingle' : ∀ y ∈ T, ∀ f : Set (Vec d) → Vec d → Vec d,
      ∑ C ∈ t, (U ∩ C).indicator (f C) y = f (comp st y) y := fun y hy f =>
    hsingle y hy f
  have hdiff : IsW10pIn 2 T (fun y => Ψs y - Ψ0.toH1Function.toFun y)
      (fun y => DΨs y - Ψ0.toH1Function.grad y) := by
    obtain ⟨v, hv, hv1, hv2⟩ := hsum
    refine ⟨v, hv, ?_, ?_⟩
    · refine hv1.trans ?_
      filter_upwards [ae_restrict_mem hTo.measurableSet] with y hy
      have hy' : y ∈ U ∩ fillBalls st.labels 3.6 := by
        rwa [hT, s2b_testHoleSet_eq] at hy
      have hC : comp st y ∈ s2bComps st U := s2b_comp_mem hy'.2 hy'.1
      rw [hsingle y hy]
      exact ((hpiece _ hC y ⟨hy'.1, s2b_mem_comp_self hy'.2⟩).2.2.1).symm
    · refine hv2.trans ?_
      filter_upwards [ae_restrict_mem hTo.measurableSet] with y hy
      have hy' : y ∈ U ∩ fillBalls st.labels 3.6 := by
        rwa [hT, s2b_testHoleSet_eq] at hy
      have hC : comp st y ∈ s2bComps st U := s2b_comp_mem hy'.2 hy'.1
      rw [hsingle' y hy]
      exact ((hpiece _ hC y ⟨hy'.1, s2b_mem_comp_self hy'.2⟩).2.2.2).symm
  have hΨsU : IsW10pIn 2 U Ψs DΨs := by
    have h1 := s2b_isW10pIn_sum_indicator ({()} : Finset Unit) (U := U) hUo (S := fun _ => T)
      (fun _ _ => hTo) (fun _ _ => hTU) (fun _ _ => hdiff)
    simp only [Finset.sum_singleton] at h1
    have h0 : IsW10pIn 2 U Ψ0.toH1Function.toFun Ψ0.toH1Function.grad :=
      ⟨Ψ0.toH1Function.toW1pFunction, Ψ0.hasSupportedSmoothApproximation, EventuallyEq.rfl,
        EventuallyEq.rfl⟩
    have h2 := Foundations.PatchB.isW10pIn_comb h0 h1 1
    have e1 : (fun x => Ψ0.toH1Function.toFun x +
        1 * T.indicator (fun y => Ψs y - Ψ0.toH1Function.toFun y) x) = Ψs := by
      funext x
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx]
        ring
      · rw [indicator_of_notMem hx, (hoff x hx).1, mul_zero, add_zero]
    have e2 : (fun x => Ψ0.toH1Function.grad x +
        (1 : ℝ) • T.indicator (fun y => DΨs y - Ψ0.toH1Function.grad y) x) = DΨs := by
      funext x
      by_cases hx : x ∈ T
      · rw [indicator_of_mem hx, one_smul]
        abel
      · rw [indicator_of_notMem hx, (hoff x hx).2, smul_zero, add_zero]
    rwa [e1, e2] at h2
  -- the pieces as a disjoint decomposition
  have : Countable (s2bComps st U) := hfin.countable.to_subtype
  have hTeq : T = ⋃ C : s2bComps st U, U ∩ (C : Set (Vec d)) := s2b_testHoleSet_eq_iUnion st U
  have hmeasC : ∀ C : s2bComps st U, MeasurableSet (U ∩ (C : Set (Vec d))) := fun C =>
    (hUo.inter (s2b_isOpen_of_mem C.2)).measurableSet
  have hglue : ∀ f : Set (Vec d) → Vec d → Vec d,
      (∀ C ∈ s2bComps st U, AEMeasurable (f C) (volume.restrict (U ∩ C))) →
      AEMeasurable (fun y => f (comp st y) y) (volume.restrict T) := by
    intro f hf
    rw [hTeq]
    refine AEMeasurable.iUnion fun C => ?_
    refine (hf C C.2).congr ?_
    filter_upwards [ae_restrict_mem (hmeasC C)] with y hy
    rw [(hpiece C C.2 y hy).1]
  have hDDm : AEMeasurable (fun y => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
      (root (comp st y)) y) (volume.restrict T) :=
    hglue (fun C => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root C))
      fun C hC => s2b_aemeasurable_vec (hl C hC).1
  have hDFm : AEMeasurable (fun y => DF (comp st y) y) (volume.restrict T) :=
    hglue DF fun C hC => s2b_aemeasurable_vec (hl C hC).2.1
  have hKm : AEMeasurable K (volume.restrict T) :=
    hglue (fun C => s2Ki p st π n ν z z0 Pm U dlam S V (root C))
      fun C _ => s2b_aemeasurable_vec (s2b_Ki_memLp D (root C) inter_subset_left)
  have hDmm : AEMeasurable (fun y => Dm (comp st y) y) (volume.restrict T) :=
    hglue Dm fun C hC => s2b_aemeasurable_vec (hl C hC).2.2.2.2.2.1.2.2.2.2.1
  have hXm : AEMeasurable X (volume.restrict T) := hDDm.add hKm
  -- the equation
  have heq : ∀ ψ : H10Function T,
      IntegrableOn (fun y => vecDot (matVecMul (A y)
        (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y)) T ∧
      ∫ y in T, vecDot (matVecMul (A y)
        (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) = 0 := by
    intro ψ
    have hC : ∀ C : s2bComps st U,
        IntegrableOn (fun y => vecDot (matVecMul (A y)
          (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y))
          (U ∩ (C : Set (Vec d))) ∧
        ∫ y in U ∩ (C : Set (Vec d)), vecDot (matVecMul (A y)
          (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) = 0 := by
      intro C
      set S1 := U ∩ (C : Set (Vec d)) with hS1
      set S2 := ⋃ C' : {C' : s2bComps st U // C' ≠ C}, U ∩ ((C' : s2bComps st U) : Set (Vec d))
        with hS2
      have hS1o : IsOpen S1 := hUo.inter (s2b_isOpen_of_mem C.2)
      have hS2o : IsOpen S2 := isOpen_iUnion fun C' => hUo.inter (s2b_isOpen_of_mem C'.1.2)
      have hdisj : Disjoint S1 S2 := disjoint_iUnion_right.mpr fun C' =>
        s2b_pairwise_disjoint st U C'.2.symm
      have hunion : T = S1 ∪ S2 := by
        rw [hTeq]
        apply Subset.antisymm
        · refine iUnion_subset fun C' => ?_
          by_cases h : C' = C
          · rw [h]
            exact subset_union_left
          · exact (subset_iUnion (fun C'' : {C' : s2bComps st U // C' ≠ C} =>
              U ∩ ((C'' : s2bComps st U) : Set (Vec d))) ⟨C', h⟩).trans subset_union_right
        · refine union_subset (subset_iUnion (fun C'' : s2bComps st U =>
            U ∩ (C'' : Set (Vec d))) C) (iUnion_subset fun C' => ?_)
          exact subset_iUnion (fun C'' : s2bComps st U => U ∩ (C'' : Set (Vec d))) C'.1
      obtain ⟨φ, -, hφg⟩ := s2b_h10_restrict hS1o hS2o hdisj hunion ψ
      have h := (hl C C.2).2.2.2.2.2.2.1 φ
      have e : (fun y => vecDot (matVecMul (A y)
            (cmpVtilde p st dlam S z0 V y + (s2DWi p st π n ν z z0 Pm U V Du (root C) y +
              DF C y + Dm C y))) (φ.grad y)) =ᵐ[volume.restrict S1]
          fun y => vecDot (matVecMul (A y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) := by
        filter_upwards [ae_restrict_mem hS1o.measurableSet] with y hy
        have hp := hpiece C C.2 y hy
        have e' : DΨs y = s2DWi p st π n ν z z0 Pm U V Du (root C) y + DF C y + Dm C y := by
          simp only [hDΨs, ite_eq_left hp.2.1, hp.1]
        rw [e', show φ.grad y = ψ.toH1Function.grad y from hφg y]
      exact ⟨h.1.congr e, (integral_congr_ae e).symm.trans h.2⟩
    have : Fintype (s2bComps st U) := hfin.fintype
    have hglobal : ∀ g : Vec d → ℝ, (∀ C : s2bComps st U,
        IntegrableOn g (U ∩ (C : Set (Vec d))) ∧ ∫ y in U ∩ (C : Set (Vec d)), g y = 0) →
        IntegrableOn g T ∧ ∫ y in T, g y = 0 := by
      intro g hg
      rw [hTeq]
      refine ⟨integrableOn_finite_iUnion.mpr fun C => (hg C).1, ?_⟩
      rw [integral_iUnion_fintype hmeasC (s2b_pairwise_disjoint st U) fun C => (hg C).1]
      exact Finset.sum_eq_zero fun C _ => (hg C).2
    exact hglobal _ hC
  -- the norm bound
  have hCf : (0 : ℝ) ≤ κ.C ^ (n + 1) := pow_nonneg (zero_le_one.trans κ.one_le_C) _
  have hbound : vecLpNorm 2 (T \ Z) (fun y => DΨs y - Ψ0.toH1Function.grad y) ≤
      ENNReal.ofReal (5 * κ.C ^ (n + 1) + 5) *
        (vecLpNorm 2 (T \ Z) X + vecLpNorm 2 (T \ Z) K) := by
    set gDD : Vec d → Vec d := fun y => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
      (root (comp st y)) y with hgDD
    set gDF : Vec d → Vec d := fun y => DF (comp st y) y with hgDF
    set gDm : Vec d → Vec d := fun y => Dm (comp st y) y with hgDm
    have hZm : MeasurableSet Z := D.obstacle_meas
    have hUZ : (⋃ C : s2bComps st U, (U ∩ (C : Set (Vec d))) \ Z) = T \ Z := by
      rw [hTeq, iUnion_sdiff]
    have hUH : (⋃ C : s2bComps st U, (U ∩ (C : Set (Vec d))) \ fillBalls st.labels 3.20) =
        T \ fillBalls st.labels 3.20 := by
      rw [hTeq, iUnion_sdiff]
    have hdZ : Pairwise (Function.onFun Disjoint fun C : s2bComps st U =>
        (U ∩ (C : Set (Vec d))) \ Z) := fun a b h =>
      (s2b_pairwise_disjoint st U h).mono sdiff_subset sdiff_subset
    have hdH : Pairwise (Function.onFun Disjoint fun C : s2bComps st U =>
        (U ∩ (C : Set (Vec d))) \ fillBalls st.labels 3.20) := fun a b h =>
      (s2b_pairwise_disjoint st U h).mono sdiff_subset sdiff_subset
    have hcongr : ∀ (C : s2bComps st U) (S' : Set (Vec d)), S' ⊆ U ∩ (C : Set (Vec d)) →
        MeasurableSet S' → ∀ f : Set (Vec d) → Vec d → Vec d,
        vecLpNorm 2 S' (fun y => f (comp st y) y) = vecLpNorm 2 S' (f C) := by
      intro C S' hS' hS'm f
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hS'm] with y hy
      rw [(hpiece C C.2 y (hS' hy)).1]
    have hHm : MeasurableSet (fillBalls st.labels 3.20) :=
      (s2b_isOpen_fill st.labels 3.20).measurableSet
    -- (N1) the fill
    have hN1 : vecLpNorm 2 T gDF ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
        vecLpNorm 2 (T \ fillBalls st.labels 3.20) gDD := by
      have h := Foundations.SweepCore.vecLpNorm_iUnion_le (ι := s2bComps st U) (p := 2)
        (by norm_num) (by norm_num) (U := fun C => U ∩ (C : Set (Vec d)))
        (V := fun C => (U ∩ (C : Set (Vec d))) \ fillBalls st.labels 3.20) hmeasC
        (fun C => (hmeasC C).diff hHm) (s2b_pairwise_disjoint st U) hdH (F := gDD) (G := gDF)
        (by
          rw [hUH]
          exact hDDm.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        (by
          rw [← hTeq]
          exact hDFm)
        (K := ENNReal.ofReal (κ.C ^ (n + 1))) fun C => by
          rw [hcongr C _ Subset.rfl (hmeasC C) DF,
            hcongr C _ sdiff_subset ((hmeasC C).diff hHm)
              (fun C => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root C))]
          exact (hl C C.2).2.2.2.1
      rwa [← hTeq, hUH] at h
    -- (N2) the correction `m`
    have hN2 : vecLpNorm 2 (T \ Z) gDm ≤ ENNReal.ofReal 4 *
        vecLpNorm 2 (T \ Z) (fun y => K y + gDF y) := by
      have h := Foundations.SweepCore.vecLpNorm_iUnion_le (ι := s2bComps st U) (p := 2)
        (by norm_num) (by norm_num) (U := fun C => (U ∩ (C : Set (Vec d))) \ Z)
        (V := fun C => (U ∩ (C : Set (Vec d))) \ Z) (fun C => (hmeasC C).diff hZm)
        (fun C => (hmeasC C).diff hZm) hdZ hdZ (F := fun y => K y + gDF y) (G := gDm)
        (by
          rw [hUZ]
          exact (hKm.add hDFm).mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        (by
          rw [hUZ]
          exact hDmm.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        (K := ENNReal.ofReal 4) fun C => by
          rw [hcongr C _ sdiff_subset ((hmeasC C).diff hZm) Dm,
            show vecLpNorm 2 ((U ∩ (C : Set (Vec d))) \ Z) (fun y => K y + gDF y) =
              vecLpNorm 2 ((U ∩ (C : Set (Vec d))) \ Z)
                (fun y => s2Ki p st π n ν z z0 Pm U dlam S V (root C) y + DF C y) from
              hcongr C _ sdiff_subset ((hmeasC C).diff hZm)
                (fun C y => s2Ki p st π n ν z z0 Pm U dlam S V (root C) y + DF C y)]
          have hDm2 : VecMemLp 2 (U ∩ (C : Set (Vec d))) (Dm C) :=
            (hl C C.2).2.2.2.2.2.1.2.2.2.2.1
          have hKD : VecMemLp 2 (U ∩ (C : Set (Vec d)))
              (fun y => s2Ki p st π n ν z z0 Pm U dlam S V (root C) y + DF C y) := fun i =>
            (s2b_Ki_memLp D (root C) inter_subset_left i).add ((hl C C.2).2.1 i)
          refine s2b_vecLpNorm_le_of_sq
            (fun i => (hDm2 i).mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
            (fun i => (hKD i).mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
            (by norm_num) ?_
          have h := (hl C C.2).2.2.2.2.2.2.2
          norm_num
          exact h
      rwa [hUZ] at h
    -- assembly
    have hmZ : ∀ f : Vec d → Vec d, AEMeasurable f (volume.restrict T) →
        AEMeasurable f (volume.restrict (T \ Z)) := fun f hf =>
      hf.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
    have hE : vecLpNorm 2 (T \ Z) (fun y => DΨs y - Ψ0.toH1Function.grad y) =
        vecLpNorm 2 (T \ Z) (fun y => (gDF y + -gDD y) + gDm y) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (hTo.measurableSet.diff hZm)] with y hy
      have hy' : y ∈ U ∩ fillBalls st.labels 3.6 := by
        have h := hy.1
        rwa [hT, s2b_testHoleSet_eq] at h
      have hC : comp st y ∈ s2bComps st U := s2b_comp_mem hy'.2 hy'.1
      rw [(hpiece _ hC y ⟨hy'.1, s2b_mem_comp_self hy'.2⟩).2.2.2]
      change _ = vecEuclideanNorm (DF (comp st y) y +
        -s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du (root (comp st y)) y +
          Dm (comp st y) y)
      rw [← sub_eq_add_neg]
    have hneg : vecLpNorm 2 (T \ Z) (fun y => -gDD y) = vecLpNorm 2 (T \ Z) gDD := by
      unfold vecLpNorm
      congr 1
      funext y
      exact vecEuclideanNorm_neg _
    have hDDX : vecLpNorm 2 (T \ Z) gDD ≤
        vecLpNorm 2 (T \ Z) X + vecLpNorm 2 (T \ Z) K := by
      have e : gDD = fun y => X y + -K y := by
        funext y
        change gDD y = gDD y + K y + -K y
        abel
      have hnegK : vecLpNorm 2 (T \ Z) (fun y => -K y) = vecLpNorm 2 (T \ Z) K := by
        unfold vecLpNorm
        congr 1
        funext y
        exact vecEuclideanNorm_neg _
      rw [← hnegK]
      conv_lhs => rw [e]
      exact Foundations.SweepCore.vecLpNorm_add_le (by norm_num) (hmZ X hXm)
        (hmZ (fun y => -K y) hKm.neg)
    have hDFA : vecLpNorm 2 (T \ Z) gDF ≤ vecLpNorm 2 T gDF :=
      eLpNorm_mono_measure _ (Measure.restrict_mono sdiff_subset le_rfl)
    have hHZ : vecLpNorm 2 (T \ fillBalls st.labels 3.20) gDD ≤ vecLpNorm 2 (T \ Z) gDD := by
      refine eLpNorm_mono_measure _ (Measure.restrict_mono_ae ?_)
      filter_upwards [D.obstacle_plateau] with y hy hyT
      exact ⟨hyT.1, fun h => hyT.2 (hy h)⟩
    set Cf := ENNReal.ofReal (κ.C ^ (n + 1)) with hCfdef
    set a := vecLpNorm 2 (T \ Z) X with ha
    set b := vecLpNorm 2 (T \ Z) K with hb
    have hF : vecLpNorm 2 T gDF ≤ Cf * (a + b) :=
      hN1.trans (mul_le_mul_right (hHZ.trans hDDX) _)
    have hm : vecLpNorm 2 (T \ Z) gDm ≤ ENNReal.ofReal 4 * (b + Cf * (a + b)) := by
      refine hN2.trans (mul_le_mul_right ?_ _)
      refine (Foundations.SweepCore.vecLpNorm_add_le (by norm_num) (hmZ K hKm)
        (hmZ gDF hDFm)).trans ?_
      exact add_le_add le_rfl (hDFA.trans hF)
    have htot : vecLpNorm 2 (T \ Z) (fun y => (gDF y + -gDD y) + gDm y) ≤
        (Cf * (a + b) + (a + b)) + ENNReal.ofReal 4 * (b + Cf * (a + b)) := by
      refine (Foundations.SweepCore.vecLpNorm_add_le (by norm_num)
        (hmZ (fun y => gDF y + -gDD y) (hDFm.add hDDm.neg)) (hmZ gDm hDmm)).trans
        (add_le_add ?_ hm)
      refine (Foundations.SweepCore.vecLpNorm_add_le (by norm_num) (hmZ gDF hDFm)
        (hmZ (fun y => -gDD y) hDDm.neg)).trans (add_le_add (hDFA.trans hF) ?_)
      rw [hneg]
      exact hDDX
    rw [hE]
    refine htot.trans ?_
    have h4 : ENNReal.ofReal 4 * (b + Cf * (a + b)) ≤
        ENNReal.ofReal 4 * ((a + b) + Cf * (a + b)) :=
      mul_le_mul_right (add_le_add le_add_self le_rfl) _
    refine (add_le_add le_rfl h4).trans (le_of_eq ?_)
    have h5 : ENNReal.ofReal (5 * κ.C ^ (n + 1) + 5) = 5 * Cf + 5 := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num [hCfdef]
    have h6 : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h5, h6]
    ring
  refine ⟨mf, DΨs, hΨsU, hdiff, hoff, heq, fun C hC => ?_, hbound, hXm, hKm⟩
  have h := hl C hC
  exact ⟨Dm C, DF C, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.1⟩

end IsotropicDrift.UpdateStage2b

end

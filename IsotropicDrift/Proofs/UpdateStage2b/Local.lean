/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage2.MStep
import IsotropicDrift.Proofs.UpdateSolve.Unique
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The correction inside one component (Section 11)

For the component `D̂ = comp x` of `H(3.6)` through `x`, with `D = U ∩ D̂`:

* `s2b_local`: the fill `d̃_i` of `d_i = Ψ⁰ - w⁰_i` (`p.fill`(ii) on `D`, whole components or
  components cut by `∂U`, where `d_i = Ψ⁰` extends by zero), the solution `m_i ∈ H¹₀(D)` of
  `-∇·A∇m_i = ∇·A(k_i + ∇d̃_i)`, the equation `∇·A(Ṽ + ∇Ψ_#) = 0` in `D`, the vanishing of
  `k_i` and `∇d̃_i` on `𝒦_n`, the fill bound and the energy bound for `m_i`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2
open IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d} {n ν : ℕ}
  {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d}
  {π : Vec d → ℝ} {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d}
  {A : Vec d → Mat d} {Z : Set (Vec d)}

/-- `k_i = Ṽ - ∇(a' · y - B_{a'})` with `a' = a_i` on a whole component and `a' = 0` on a
component meeting `Σ_H`. -/
theorem s2b_Ki_eq (S : ℝ) (U : Set (Vec d)) (x : Vec d) :
    ∃ a : Vec d, ∀ y, s2Ki p st π n ν z z0 Pm U dlam S V x y =
      cmpVtilde p st dlam S z0 V y - classicalGradient (s2Aff p st a) y := by
  classical
  by_cases hw : s2Whole st U Pm (p.rShifted (n + 1)) x
  · refine ⟨s2A p π n ν z z0 Pm V x, fun y => ?_⟩
    rw [s2Ki, ite_eq_left hw, s2K]
  · refine ⟨0, fun y => ?_⟩
    rw [s2Ki, ite_eq_right hw, s2b_cgrad_aff_zero, sub_zero]

/-- `Ṽ - ∇(a · y - B_a) ∈ L²(U)`. -/
theorem s2b_diff_memLp (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z) (a : Vec d)
    {B : Set (Vec d)} (hB : B ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    VecMemLp 2 B (fun y => cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y -
      classicalGradient (s2Aff p st a) y) := by
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  obtain ⟨I, hI⟩ := D.field.exists_roots
  -- a bound for `V` on `U`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ closure U, ‖V y‖ ≤ M :=
    hUb.isCompact_closure.exists_bound_of_continuousOn D.field.cont.continuousOn
  intro j
  have hbound : ∀ᵐ y ∂volume.restrict U, ‖(cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y -
        classicalGradient (s2Aff p st a) y) j‖ ≤
      17 * (vecEuclideanNorm a + Real.sqrt d * max M 0) := by
    filter_upwards [D.field.ae_bound hI, ae_restrict_mem
      (s2b_isOpen_window _ _).measurableSet] with y hy hyU
    have hV : ‖V y‖ ≤ max M 0 := (hM y (subset_closure hyU)).trans (le_max_left _ _)
    have hM0 : 0 ≤ vecEuclideanNorm a + Real.sqrt d * max M 0 :=
      add_nonneg (vecEuclideanNorm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))
    have hMn' : ∀ v : Vec d, ‖v‖ ≤ max M 0 → vecEuclideanNorm (a - v) ≤
        vecEuclideanNorm a + Real.sqrt d * max M 0 := by
      intro v hv
      have h := vecEuclideanNorm_add_le a (-v)
      rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
      exact h.trans (add_le_add le_rfl ((vecEuclideanNorm_le_sqrt_natCast_mul_norm v).trans
        (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))))
    have h := hy a (vecEuclideanNorm a + Real.sqrt d * max M 0)
      (vecEuclideanNorm a + Real.sqrt d * max M 0) hM0
      (by rw [vecEuclideanNorm_sub_comm]; exact hMn' _ hV)
      (fun i hi _ => by
        refine hMn' _ ?_
        by_cases hVi : V i.center = 0
        · rw [hVi, norm_zero]
          exact le_max_right _ _
        refine (hM _ (subset_closure ?_)).trans (le_max_left _ _)
        have hp : vecEuclideanNorm (i.center - latticePoint z0) <
            2 * substepScale p n (ν + 1) :=
          D.field.support (subset_tsupport _ hVi)
        exact hp.trans_le (by linarith only [D.field.scale_pos]))
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ j).trans (h.trans (le_of_eq (by ring)))
  have hmeas : AEStronglyMeasurable (fun y =>
      (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y -
        classicalGradient (s2Aff p st a) y) j) (volume.restrict U) := by
    refine AEStronglyMeasurable.sub ?_
      (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
    exact (continuous_apply j).comp_aestronglyMeasurable D.field.aesm_vtilde.restrict
  exact (MemLp.of_bound hmeas _ hbound).mono_measure (Measure.restrict_mono hB le_rfl)

/-- `k_i ∈ L²(U)`. -/
theorem s2b_Ki_memLp (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z) (x : Vec d)
    {B : Set (Vec d)} (hB : B ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    VecMemLp 2 B (s2Ki p st π n ν z z0 Pm
      (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
      (substepScale p n (ν + 1)) V x) := by
  obtain ⟨a, ha⟩ := s2b_Ki_eq (p := p) (st := st) (π := π) (n := n) (ν := ν) (z := z)
    (z0 := z0) (Pm := Pm) (dlam := dlam) (V := V) (substepScale p n (ν + 1))
    (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) x
  have e := funext ha
  rw [e]
  exact s2b_diff_memLp D a hB

/-- `Ṽ ∈ L²(U)`. -/
theorem s2b_vtilde_memLp (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    {B : Set (Vec d)} (hB : B ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    VecMemLp 2 B (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V) := by
  have h := s2b_diff_memLp D 0 hB
  simpa only [s2b_cgrad_aff_zero, sub_zero] using h

/-- `k_i = 0` on `𝒦_n`. -/
theorem s2b_Ki_zero (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z) (x : Vec d) :
    ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      y ∈ Z → s2Ki p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V x y = 0 := by
  obtain ⟨a, ha⟩ := s2b_Ki_eq (p := p) (st := st) (π := π) (n := n) (ν := ν) (z := z)
    (z0 := z0) (Pm := Pm) (dlam := dlam) (V := V) (substepScale p n (ν + 1))
    (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) x
  obtain ⟨I, hI⟩ := D.field.exists_roots
  filter_upwards [D.field.ae_formula hI, D.obstacle_pi] with y h hZ hyZ
  obtain ⟨hf, _⟩ := h
  obtain ⟨hpi, hdl⟩ := hZ hyZ
  rw [ha y, hf a, hpi, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := (hI i).mp hi
  rw [hdl i hi'.1 hi'.2, smul_zero]

/-- The conclusions of the correction inside one component, for the domain `B = U ∩ D̂`:
the fill gradient `DF` of `d̃`, the correction `m` with gradient `Dm`. -/
@[expose] def LocalConcl (p : ConstructionParams d) (κ : KitConstants d) (kit : Kit d)
    (st : State d) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d))
    (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d) (π : Vec d → ℝ)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d) (A : Vec d → Mat d)
    (Z : Set (Vec d))
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) (x : Vec d)
    (B : Set (Vec d)) (DF : Vec d → Vec d) (m : Vec d → ℝ) (Dm : Vec d → Vec d) : Prop :=
  let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
  let S := substepScale p n (ν + 1)
  let DD := s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du x
  let K := s2Ki p st π n ν z z0 Pm U dlam S V x
  let dt := s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u x
  let di := s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u x
  VecMemLp 2 B DD ∧ VecMemLp 2 B DF ∧
    IsW10pIn 2 B (fun y => dt y - di y) (fun y => DF y - DD y) ∧
    vecLpNorm 2 B DF ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
      vecLpNorm 2 (B \ fillBalls st.labels 3.20) DD ∧
    (∀ᵐ y ∂volume.restrict B,
      (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧ (y ∈ Z → DF y = 0)) ∧
    IsDirichletSolution B A (fun y => matVecMul (A y) (K y + DF y)) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) m Dm ∧
    (∀ ψ : H10Function B,
      IntegrableOn (fun y => vecDot (matVecMul (A y)
        (cmpVtilde p st dlam S z0 V y +
          (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y))) (ψ.grad y)) B ∧
      ∫ y in B, vecDot (matVecMul (A y)
        (cmpVtilde p st dlam S z0 V y +
          (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y))) (ψ.grad y) = 0) ∧
    ∫ y in B \ Z, vecNormSq (Dm y) ≤ 16 * ∫ y in B \ Z, vecNormSq (K y + DF y)

/-- **The correction inside one component** (Section 11). -/
private theorem s2b_local_aux (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) {x : Vec d}
    (hx : x ∈ fillBalls st.labels 3.6)
    (hxU : x ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
    let B := U ∩ comp st x
    let DD := s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du x
    let K := s2Ki p st π n ν z z0 Pm U dlam (substepScale p n (ν + 1)) V x
    let dt := s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u x
    let di := s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u x
    ∃ (DF : Vec d → Vec d) (m : Vec d → ℝ) (Dm : Vec d → Vec d),
      VecMemLp 2 B DD ∧ VecMemLp 2 B DF ∧
      IsW10pIn 2 B (fun y => dt y - di y) (fun y => DF y - DD y) ∧
      vecLpNorm 2 B DF ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
        vecLpNorm 2 (B \ fillBalls st.labels 3.20) DD ∧
      (∀ᵐ y ∂volume.restrict B,
        (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧ (y ∈ Z → DF y = 0)) ∧
      IsDirichletSolution B A (fun y => matVecMul (A y) (K y + DF y)) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) m Dm ∧
      (∀ ψ : H10Function B,
        IntegrableOn (fun y => vecDot (matVecMul (A y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
            (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y))) (ψ.grad y)) B ∧
        ∫ y in B, vecDot (matVecMul (A y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
            (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y))) (ψ.grad y) = 0) ∧
      ∫ y in B \ Z, vecNormSq (Dm y) ≤ 16 * ∫ y in B \ Z, vecNormSq (K y + DF y) := by
  classical
  intro U B DD K dt di
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hBo : IsOpen B := hUo.inter (s2b_isOpen_comp st x)
  have hBU : B ⊆ U := inter_subset_left
  have hBb : Bornology.IsBounded B := (s2b_isBounded_window _ _).subset hBU
  have hcb := D.bounded x hx
  have hfw : IsFillWindow U := ⟨hUo, Or.inr ⟨latticePoint z0, 6 * substepScale p n (ν + 1),
    by linarith only [D.field.scale_pos], rfl⟩⟩
  obtain ⟨w, hw, hwg, hsol⟩ := s2b_w0_h1 D hx hxU
  set dH : H1Function B := Ψ0.toH1Function.restrict hBo hBU - w with hdH
  have hdf : dH.toFun = di := by
    funext y
    rw [hdH, H1Function.sub_toFun]
    change (Ψ0.toH1Function.restrict hBo hBU).toFun y - w.toFun y = _
    rw [H1Function.restrict_toFun, hw]
    rfl
  have hdg : dH.grad = DD := by
    funext y
    rw [hdH, H1Function.sub_grad]
    change (Ψ0.toH1Function.restrict hBo hBU).grad y - w.grad y = _
    rw [H1Function.restrict_grad, hwg]
    rfl
  have hEq := s2b_fill_compLabels D.adm x
  have hin : FillIIInput (compLabels st x) B dH := by
    by_cases hwh : s2Whole st U Pm (p.rShifted (n + 1)) x
    · have hCU := (D.whole x hx ⟨x, hxU, s2b_mem_comp_self hx⟩ hwh).1
      left
      rw [hEq]
      exact inter_eq_right.mpr hCU
    · have h := Foundations.DirichletCore.fillIIInput_of_h10 hUo (s2b_isOpen_comp st x) hEq Ψ0
        (f := Ψ0.toH1Function.toFun) EventuallyEq.rfl
      have e : dH.toFun = Ψ0.toH1Function.toFun := by
        funext y
        rw [hdf]
        change Ψ0.toH1Function.toFun y - s2Wi p st π n ν z z0 Pm U V u x y = _
        rw [s2Wi, ite_eq_right hwh, sub_zero]
      rw [e]
      exact h
  have hhyp : FillHypII p n (compLabels st x) B := s2b_fillHypII D.adm hfw hcb
  obtain ⟨DF, -, hDF2, hDFg, hDFW, -, hnorm, hplat, -⟩ :=
    (D.fill D.standing n (compLabels st x) B hhyp).2.2.2 dH hin
  have hΦ : kit.fillComp (compLabels st x) B dH = dt := by
    rw [hdf]
    rfl
  have hDFW' : IsW10pIn 2 B (fun y => dt y - di y) (fun y => DF y - DD y) := by
    rw [hΦ, hdf, hdg] at hDFW
    exact hDFW
  have hnorm' : vecLpNorm 2 B DF ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
      vecLpNorm 2 (B \ fillBalls st.labels 3.20) DD := by
    rw [hdg] at hnorm
    refine hnorm.trans (mul_le_mul_right ?_ _)
    refine eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)
    rintro y ⟨hyB, hy⟩
    refine ⟨hyB, fun h => hy ?_⟩
    exact s2b_comp_inter_plateau D.adm x ⟨hyB.2, h⟩
  -- `∇d̃ = 0` on the plateaux
  have hfin : (compLabels st x).Finite := s2b_finite_compLabels D.adm hcb
  have hzeroP : ∀ᵐ y ∂volume.restrict B, y ∈ fillBalls (compLabels st x) 3.20 → DF y = 0 := by
    have hball : ∀ β ∈ compLabels st x, ∀ᵐ y ∂volume.restrict B,
        y ∈ eBall β.center (3.20 * (cRad d * β.radius)) → DF y = 0 := by
      intro β hβ
      obtain ⟨c, hc⟩ := hplat β hβ
      set Q := B ∩ eBall β.center (3.20 * (cRad d * β.radius)) with hQ
      have hQo : IsOpen Q := hBo.inter (s2b_isOpen_window _ _)
      have hQB : Q ⊆ B := inter_subset_left
      have hQb : Bornology.IsBounded Q := hBb.subset hQB
      have hfm : IsFiniteMeasure (volume.restrict Q) :=
        isFiniteMeasure_restrict.mpr hQb.measure_lt_top.ne
      have hdtm : MemLp (kit.fillComp (compLabels st x) B dH) 2 (volume.restrict B) := by
        obtain ⟨v, hv, -⟩ := Foundations.PatchB.exists_h10_of_isW10pIn hDFW
        have e : kit.fillComp (compLabels st x) B dH =ᵐ[volume.restrict B]
            fun y => v.toFun y + dH.toFun y := by
          filter_upwards [hv] with y hy
          rw [hy, sub_add_cancel]
        exact (v.toH1Function.memL2.add dH.memL2).ae_eq e.symm
      let G : H1Function B := ⟨kit.fillComp (compLabels st x) B dH, DF, hdtm, hDF2, hDFg⟩
      have hGQ : (G.restrict hQo hQB).toFun =ᵐ[volume.restrict Q] fun _ => c := by
        rw [H1Function.restrict_toFun]
        filter_upwards [ae_restrict_mem hQo.measurableSet, ae_restrict_of_ae hc] with y hy hcy
        have h := hcy hy.2
        rwa [indicator_of_mem hy.1] at h
      have h := grad_ae_eq_of_ae_eq hQo (G.restrict hQo hQB) (H1Function.const (U := Q) c)
        (by
          filter_upwards [hGQ] with y hy
          rw [hy]
          exact (H1Function.const_apply (U := Q) c y).symm)
      rw [H1Function.restrict_grad] at h
      rw [ae_restrict_iff' hBo.measurableSet]
      filter_upwards [(ae_restrict_iff' hQo.measurableSet).mp h] with y hy hyB hyb
      exact (hy ⟨hyB, hyb⟩).trans (H1Function.grad_const c y)
    have hall := (ae_ball_iff hfin.countable).mpr hball
    filter_upwards [hall] with y hy hyP
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hyP
    exact hy β hβ hyβ
  have hDFZ : ∀ᵐ y ∂volume.restrict B, y ∈ Z → DF y = 0 := by
    filter_upwards [hzeroP, ae_restrict_of_ae D.obstacle_plateau,
      ae_restrict_mem hBo.measurableSet] with y hy hZP hyB hyZ
    exact hy (s2b_comp_inter_plateau D.adm x ⟨hyB.2, hZP hyZ⟩)
  -- `m_i`
  have hK2 : VecMemLp 2 B K := s2b_Ki_memLp D x hBU
  have hh2 : VecMemLp 2 B (fun y => K y + DF y) := fun i => (hK2 i).add (hDF2 i)
  obtain ⟨μ, M, hμ, hco⟩ := D.coercive B hBo hBb
  have hF : MemVectorL2On B (fun y => matVecMul (A y) (K y + DF y)) :=
    hco.memVectorL2On_matVecMul hh2
  obtain ⟨m, Dm, hm⟩ := exists_isDirichletSolution_zero D.dim hBo hBb hμ hco hF
  have henergy : ∫ y in B \ Z, vecNormSq (Dm y) ≤ 16 * ∫ y in B \ Z, vecNormSq (K y + DF y) := by
    refine m_step_bound hBo D.obstacle_meas hm hh2 hF ?_ ?_ ?_ ?_
    · filter_upwards [hco.coercive] with y hy ξ
      exact (mul_nonneg hμ.le (vecNormSq_nonneg ξ)).trans (hy ξ)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hBU D.near] with y hy hyZ
      exact (hy hyZ).1
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hBU D.near] with y hy hyZ
      exact (hy hyZ).2
    · filter_upwards [hDFZ, ae_restrict_of_ae_restrict_of_subset hBU (s2b_Ki_zero D x)]
        with y h1 h2 hyZ
      rw [h1 hyZ, show K y = 0 from h2 hyZ, add_zero]
  have hDD2 : VecMemLp 2 B DD := hdg ▸ dH.gradMemL2
  have hDFH : ∀ᵐ y ∂volume.restrict B,
      (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧ (y ∈ Z → DF y = 0) := by
    filter_upwards [hzeroP, hDFZ, ae_restrict_mem hBo.measurableSet] with y h1 h2 hyB
    exact ⟨fun h => h1 (s2b_comp_inter_plateau D.adm x ⟨hyB.2, h⟩), h2⟩
  refine ⟨DF, m, Dm, hDD2, hDF2, hDFW', hnorm', hDFH, hm, fun ψ => ?_, henergy⟩
  have hDm2 : MemVectorL2On B Dm := hm.2.2.2.2.1
  set DH : Vec d → Vec d := fun y => if s2Whole st U Pm (p.rShifted (n + 1)) x then
    s2DH p π n ν z z0 Pm Du x y else 0 with hDH
  have hsplit : ∀ y, cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
      (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y) = (Dm y + (K y + DF y)) + DH y := by
    intro y
    change _ = (Dm y + (s2Ki p st π n ν z z0 Pm U dlam (substepScale p n (ν + 1)) V x y +
      DF y)) + DH y
    simp only [hDH, s2DWi, s2Ki, s2K]
    split_ifs
    · abel
    · abel
  have hDH2 : MemVectorL2On B DH := by
    have e : DH = fun y => (w.grad y + cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y) -
        K y := by
      funext y
      rw [hwg]
      have h := hsplit y
      have h' : s2DWi p st π n ν z z0 Pm U V Du x y +
          cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y =
          K y + DH y := by
        have h2 : cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
            (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y) =
            (s2DWi p st π n ν z z0 Pm U V Du x y +
              cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y) + (DF y + Dm y) := by abel
        have h3 : (Dm y + (K y + DF y)) + DH y = (K y + DH y) + (DF y + Dm y) := by abel
        rw [h2, h3] at h
        exact add_right_cancel h
      rw [h']
      abel
    rw [e]
    intro i
    have hsum : MemLp (fun y => w.grad y i +
        cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y i) 2 (volumeOn B) :=
      (w.gradMemL2 i).add (s2b_vtilde_memLp D hBU i)
    exact hsum.sub (hK2 i)
  have hFD : MemVectorL2On B (fun y => matVecMul (A y) (DH y)) := hco.memVectorL2On_matVecMul hDH2
  obtain ⟨hint, -, hzero⟩ := hm.2.2.2.2.2.2.2 ψ
  have hint2 : IntegrableOn (fun y => vecDot (matVecMul (A y) (DH y)) (ψ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On hFD ψ.toH1Function.gradMemL2
  have e : (fun y => vecDot (matVecMul (A y)
        (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
          (s2DWi p st π n ν z z0 Pm U V Du x y + DF y + Dm y))) (ψ.grad y)) =
      fun y => vecDot (matVecMul (A y) (Dm y) + matVecMul (A y) (K y + DF y)) (ψ.grad y) +
        vecDot (matVecMul (A y) (DH y)) (ψ.grad y) := by
    funext y
    have e1 : ∀ a b : Vec d, matVecMul (A y) (a + b) =
        matVecMul (A y) a + matVecMul (A y) b := fun a b => Matrix.mulVec_add _ _ _
    have e2 : ∀ a b c : Vec d, vecDot (a + b) c = vecDot a c + vecDot b c := fun a b c => by
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hsplit y, e1, e1, e2]
  rw [e]
  refine ⟨hint.add hint2, ?_⟩
  rw [integral_add hint hint2, hzero]
  have h2 := hsol ψ
  change ∫ y in B, vecDot (matVecMul (A y) (DH y)) (ψ.grad y) = 0 at h2
  rw [h2, add_zero]
  simp only [zero_mul, integral_zero]

/-- **The correction inside one component** (Section 11). -/
theorem s2b_local (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) {x : Vec d}
    (hx : x ∈ fillBalls st.labels 3.6)
    (hxU : x ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) :
    ∃ (DF : Vec d → Vec d) (m : Vec d → ℝ) (Dm : Vec d → Vec d),
      LocalConcl p κ kit st n ν z z0 Pm dlam V π u Du A Z Ψ0 x
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ comp st x) DF m Dm :=
  s2b_local_aux D Ψ0 hx hxU

end IsotropicDrift.UpdateStage2b

end

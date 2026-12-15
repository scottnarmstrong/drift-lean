/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Motion
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.W1p.ZeroBoundary

/-!
# Transport of weak derivatives and of the weak problems of `d.update` under a motion (Section 11)

Weak gradients, zero-boundary-value spaces, the Dirichlet relation `IsDirichletSolution`, the weak
divergence and the weakly divergence-free relation commute with `x ↦ O x + z`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-! ### Vector fields -/

/-- Componentwise `L^p` membership is transported by the motion. -/
theorem vecMemLp_move {p : ℝ≥0∞} {U : Set (Vec d)} {F F' : Vec d → Vec d}
    (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y)) (h : VecMemLp p U F) :
    VecMemLp p (g.T '' U) F' := by
  intro k
  obtain ⟨i, rfl⟩ := g.perm.surjective k
  rw [g.memLp_image]
  refine MemLp.ae_eq (Eventually.of_forall fun y => ?_) ((h i).const_mul (g.sgn i))
  change g.sgn i * F y i = F' (g.T y) (g.perm i)
  rw [hF, g.coord_O]

/-- Membership of a moved scalar field. -/
theorem memLp_move {p : ℝ≥0∞} {U : Set (Vec d)} {f f' : Vec d → ℝ}
    (hf : ∀ y, f' (g.T y) = f y) (h : MemLp f p (volume.restrict U)) :
    MemLp f' p (volume.restrict (g.T '' U)) := by
  rw [g.memLp_image]
  exact h.ae_eq (Eventually.of_forall fun y => (hf y).symm)

/-! ### Smooth test functions -/

theorem hasFDerivAt_T (y : Vec d) :
    HasFDerivAt (g.T : Vec d → Vec d) (LinearMap.toContinuousLinearMap g.O.mulVecLin) y := by
  have h : (g.T : Vec d → Vec d) =
      fun x => LinearMap.toContinuousLinearMap g.O.mulVecLin x + latticePoint g.z := by
    funext x
    exact g.T_eq_add x
  rw [h]
  exact (LinearMap.toContinuousLinearMap g.O.mulVecLin).hasFDerivAt.add_const _

theorem contDiff_T {n : WithTop ℕ∞} : ContDiff ℝ n (g.T : Vec d → Vec d) := by
  have h : (g.T : Vec d → Vec d) =
      fun x => LinearMap.toContinuousLinearMap g.O.mulVecLin x + latticePoint g.z := by
    funext x
    exact g.T_eq_add x
  rw [h]
  exact (LinearMap.toContinuousLinearMap g.O.mulVecLin).contDiff.add contDiff_const

theorem contDiff_comp {n : WithTop ℕ∞} {φ : Vec d → ℝ} (h : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun y => φ (g.T y)) :=
  h.comp g.contDiff_T

theorem hasCompactSupport_comp {φ : Vec d → ℝ} (h : HasCompactSupport φ) :
    HasCompactSupport (fun y => φ (g.T y)) :=
  h.comp_homeomorph g.T

theorem tsupport_comp_subset {φ : Vec d → ℝ} {U : Set (Vec d)} (h : tsupport φ ⊆ g.T '' U) :
    tsupport (fun y => φ (g.T y)) ⊆ U := by
  have e : tsupport (fun y => φ (g.T y)) = g.T ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ g.T
  rw [e]
  intro y hy
  exact g.mem_image_T.mp (h hy)

/-- The chain rule along the motion, in the coordinate direction `i`. -/
theorem fderiv_comp_basisVec {φ : Vec d → ℝ} (h : Differentiable ℝ φ) (y : Vec d) (i : Fin d) :
    fderiv ℝ (fun y => φ (g.T y)) y (basisVec i) =
      g.sgn i * fderiv ℝ φ (g.T y) (basisVec (g.perm i)) := by
  have hc : HasFDerivAt (fun y => φ (g.T y))
      ((fderiv ℝ φ (g.T y)).comp (LinearMap.toContinuousLinearMap g.O.mulVecLin)) y :=
    (h (g.T y)).hasFDerivAt.comp y (g.hasFDerivAt_T y)
  rw [hc.fderiv]
  change fderiv ℝ φ (g.T y) (matVecMul g.O (basisVec i)) = _
  rw [g.O_basisVec, map_smul, smul_eq_mul]

/-! ### Weak gradients -/

/-- Weak gradients commute with the motion. -/
theorem hasWeakGradientOn_move {U : Set (Vec d)} {u u' : Vec d → ℝ} {Du Du' : Vec d → Vec d}
    (hu : ∀ y, u' (g.T y) = u y) (hDu : ∀ y, Du' (g.T y) = matVecMul g.O (Du y))
    (h : HasWeakGradientOn U u Du) : HasWeakGradientOn (g.T '' U) u' Du' := by
  intro k φ hφ hc hs
  obtain ⟨i, rfl⟩ := g.perm.surjective k
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have key := h i (fun y => φ (g.T y)) (g.contDiff_comp hφ) (g.hasCompactSupport_comp hc)
    (g.tsupport_comp_subset hs)
  have hl : (∫ x in g.T '' U, u' x * fderiv ℝ φ x (basisVec (g.perm i))) =
      g.sgn i * ∫ y in U, u y * fderiv ℝ (fun y => φ (g.T y)) y (basisVec i) := by
    rw [g.setIntegral_image, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [g.fderiv_comp_basisVec hφd, hu]
    linear_combination (-(u y * fderiv ℝ φ (g.T y) (basisVec (g.perm i)))) * g.sgn_mul_self i
  have hr : (∫ x in g.T '' U, Du' x (g.perm i) * φ x) =
      g.sgn i * ∫ y in U, Du y i * φ (g.T y) := by
    rw [g.setIntegral_image, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hDu, g.coord_O]
    ring
  rw [hl, hr, key, mul_neg]

/-- A coordinate sign does not change an `L^p` norm. -/
theorem eLpNorm_sgn_mul {p : ℝ≥0∞} {μ : Measure (Vec d)} (i : Fin d) (f : Vec d → ℝ) :
    eLpNorm (fun y => g.sgn i * f y) p μ = eLpNorm f p μ := by
  rcases g.sgn_cases i with h | h
  · simp only [h, one_mul]
  · simp only [h, neg_one_mul]
    exact eLpNorm_neg f p μ

/-- Move a `W^{1,p}` function with a supported smooth approximation. -/
theorem exists_w1p_move {p : ℝ≥0∞} {U : Set (Vec d)} (w : W1pFunction U p)
    (hw : w.HasSupportedSmoothApproximation) :
    ∃ v : W1pFunction (g.T '' U) p, v.HasSupportedSmoothApproximation ∧
      (∀ y, v.toFun (g.T y) = w.toFun y) ∧ ∀ y, v.grad (g.T y) = matVecMul g.O (w.grad y) := by
  obtain ⟨A⟩ := hw
  let u' : Vec d → ℝ := fun x => w.toFun (g.T.symm x)
  let Du' : Vec d → Vec d := fun x => matVecMul g.O (w.grad (g.T.symm x))
  have hu (y : Vec d) : u' (g.T y) = w.toFun y := by
    change w.toFun (g.T.symm (g.T y)) = _
    rw [g.T.symm_apply_apply]
  have hDu (y : Vec d) : Du' (g.T y) = matVecMul g.O (w.grad y) := by
    change matVecMul g.O (w.grad (g.T.symm (g.T y))) = _
    rw [g.T.symm_apply_apply]
  have hm : MemLpOn (g.T '' U) p u' := g.memLp_move hu w.memLp
  have hDm : GradMemLpOn (g.T '' U) p Du' := g.vecMemLp_move hDu w.gradMemLp
  let v : W1pFunction (g.T '' U) p :=
    ⟨u', Du', hm, hDm, g.hasWeakGradientOn_move hu hDu w.hasWeakGradient⟩
  refine ⟨v, ⟨?_⟩, hu, hDu⟩
  let a : ℕ → Vec d → ℝ := fun n x => A.approx n (g.inv.T x)
  have ha (n : ℕ) (y : Vec d) : a n (g.T y) = A.approx n y := by
    change A.approx n (g.inv.T (g.T y)) = _
    rw [g.inv_T_T]
  have haS (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) := g.inv.contDiff_comp (A.approx_smooth n)
  refine
    { approx := a
      approx_smooth := haS
      approx_hasCompactSupport := fun n =>
        g.inv.hasCompactSupport_comp (A.approx_hasCompactSupport n)
      approx_tsupport_subset := fun n => g.inv.tsupport_comp_subset (by
        rw [g.inv_image_image]
        exact A.approx_tsupport_subset n)
      tendsto_value := ?_
      tendsto_grad := ?_ }
  · refine A.tendsto_value.congr fun n => ?_
    change eLpNorm (A.approx n - w.toFun) p (volume.restrict U) =
      eLpNorm (a n - u') p (volume.restrict (g.T '' U))
    rw [g.eLpNorm_image]
    refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, ha, hu]
  · intro k
    obtain ⟨i, rfl⟩ := g.perm.surjective k
    refine (A.tendsto_grad i).congr fun n => ?_
    change eLpNorm (fun y => fderiv ℝ (A.approx n) y (basisVec i) - w.grad y i) p
        (volume.restrict U) =
      eLpNorm (fun x => fderiv ℝ (a n) x (basisVec (g.perm i)) - Du' x (g.perm i)) p
        (volume.restrict (g.T '' U))
    rw [g.eLpNorm_image, ← g.eLpNorm_sgn_mul i (fun y =>
      fderiv ℝ (a n) (g.T y) (basisVec (g.perm i)) - Du' (g.T y) (g.perm i))]
    refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
    have hd : fderiv ℝ (A.approx n) y (basisVec i) =
        g.sgn i * fderiv ℝ (a n) (g.T y) (basisVec (g.perm i)) := by
      have h := g.fderiv_comp_basisVec ((haS n).differentiable (by simp)) y i
      have e : (fun y => a n (g.T y)) = A.approx n := funext (ha n)
      rwa [e] at h
    have hD : Du' (g.T y) (g.perm i) = g.sgn i * w.grad y i := by rw [hDu, g.coord_O]
    change fderiv ℝ (A.approx n) y (basisVec i) - w.grad y i =
      g.sgn i * (fderiv ℝ (a n) (g.T y) (basisVec (g.perm i)) - Du' (g.T y) (g.perm i))
    rw [hd, hD]
    linear_combination (w.grad y i) * g.sgn_mul_self i

/-- `W^{1,p}_0` membership commutes with the motion. -/
theorem isW10pIn_move {p : ℝ≥0∞} {U : Set (Vec d)} {f f' : Vec d → ℝ} {Df Df' : Vec d → Vec d}
    (hf : ∀ y, f' (g.T y) = f y) (hDf : ∀ y, Df' (g.T y) = matVecMul g.O (Df y))
    (h : IsW10pIn p U f Df) : IsW10pIn p (g.T '' U) f' Df' := by
  obtain ⟨w, hw, hwf, hwD⟩ := h
  obtain ⟨v, hv, hvf, hvD⟩ := g.exists_w1p_move w hw
  refine ⟨v, hv, (g.ae_restrict_iff _ _).mpr ?_, (g.ae_restrict_iff _ _).mpr ?_⟩
  · filter_upwards [hwf] with y hy
    rw [hvf, hf, hy]
  · filter_upwards [hwD] with y hy
    rw [hvD, hDf, hy]

/-- Pull an `H¹₀` test function of the moved domain back to the original domain. -/
theorem exists_h10_pull {U : Set (Vec d)} (ψ' : H10Function (g.T '' U)) :
    ∃ ψ : H10Function U, (∀ y, ψ.toH1Function.toFun y = ψ'.toH1Function.toFun (g.T y)) ∧
      ∀ y, ψ'.toH1Function.grad (g.T y) = matVecMul g.O (ψ.toH1Function.grad y) := by
  have key : ∀ V : Set (Vec d), V = g.inv.T '' (g.T '' U) → ∃ ψ : H10Function V,
      (∀ y, ψ.toH1Function.toFun (g.inv.T (g.T y)) = ψ'.toH1Function.toFun (g.T y)) ∧
      ∀ y, ψ.toH1Function.grad (g.inv.T (g.T y)) =
        matVecMul g.inv.O (ψ'.toH1Function.grad (g.T y)) := by
    rintro V rfl
    obtain ⟨v, ⟨hv⟩, h1, h2⟩ := g.inv.exists_w1p_move ψ'.toH1Function.toW1pFunction
      ⟨ψ'.supportedSmoothApproximation⟩
    refine ⟨⟨⟨v.toFun, v.grad, v.memLp, v.gradMemLp, v.hasWeakGradient⟩, hv.approx,
      hv.approx_smooth, hv.approx_hasCompactSupport, hv.approx_tsupport_subset,
      hv.tendsto_value, hv.tendsto_grad⟩, fun y => h1 _, fun y => h2 _⟩
  obtain ⟨ψ, h1, h2⟩ := key U (g.inv_image_image U).symm
  refine ⟨ψ, fun y => ?_, fun y => ?_⟩
  · have h := h1 y
    rwa [g.inv_T_T] at h
  · have h := h2 y
    rw [g.inv_T_T] at h
    rw [h]
    change _ = g.O.mulVec (g.O.transpose.mulVec _)
    rw [Matrix.mulVec_mulVec, g.mul_transpose, Matrix.one_mulVec]

/-! ### The weak problems -/

theorem integrableOn_image {U : Set (Vec d)} {f f' : Vec d → ℝ} (hf : ∀ y, f' (g.T y) = f y)
    (h : IntegrableOn f U) : IntegrableOn f' (g.T '' U) := by
  have h1 : MemLp f' 1 (volume.restrict (g.T '' U)) :=
    g.memLp_move hf (memLp_one_iff_integrable.mpr h)
  exact memLp_one_iff_integrable.mp h1

/-- The Dirichlet relation commutes with the motion (Section 11). -/
theorem isDirichletSolution_move {B : Set (Vec d)} {A A' : Vec d → Mat d}
    {F F' Dg Dg' Du Du' : Vec d → Vec d} {s s' b b' u u' : Vec d → ℝ}
    (hA : ∀ y, A' (g.T y) = g.O * A y * g.O.transpose)
    (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y))
    (hs : ∀ y, s' (g.T y) = s y) (hb : ∀ y, b' (g.T y) = b y)
    (hDg : ∀ y, Dg' (g.T y) = matVecMul g.O (Dg y))
    (hu : ∀ y, u' (g.T y) = u y) (hDu : ∀ y, Du' (g.T y) = matVecMul g.O (Du y))
    (h : IsDirichletSolution B A F s b Dg u Du) :
    IsDirichletSolution (g.T '' B) A' F' s' b' Dg' u' Du' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨g.memLp_move hb h1, g.vecMemLp_move hDg h2, g.hasWeakGradientOn_move hb hDg h3,
    g.memLp_move hu h4, g.vecMemLp_move hDu h5, g.hasWeakGradientOn_move hu hDu h6, ?_, ?_⟩
  · refine g.isW10pIn_move (fun y => by simp only [hu, hb]) (fun y => ?_) h7
    rw [hDu, hDg, g.matVecMul_O_sub]
  · intro ψ'
    obtain ⟨ψ, hψ, hψD⟩ := g.exists_h10_pull ψ'
    obtain ⟨i1, i2, e⟩ := h8 ψ
    have c1 (y : Vec d) : vecDot (matVecMul (A' (g.T y)) (Du' (g.T y)) + F' (g.T y))
        (ψ'.toH1Function.grad (g.T y)) =
        vecDot (matVecMul (A y) (Du y) + F y) (ψ.toH1Function.grad y) := by
      rw [hA, hDu, hF, hψD, g.matVecMul_conj, ← g.matVecMul_O_add, g.dot_O]
    have c2 (y : Vec d) : s' (g.T y) * ψ'.toH1Function.toFun (g.T y) =
        s y * ψ.toH1Function.toFun y := by rw [hs, hψ]
    refine ⟨g.integrableOn_image c1 i1, g.integrableOn_image c2 i2, ?_⟩
    rw [g.setIntegral_image, g.setIntegral_image]
    simp only [c1, c2]
    exact e

/-! ### Divergences -/

theorem locallyIntegrable_scalar {f f' : Vec d → ℝ} (hf : ∀ y, f' (g.T y) = f y)
    (h : LocallyIntegrable f volume) : LocallyIntegrable f' volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have e : g.T '' (g.T.symm '' K) = K := g.T.toEquiv.image_symm_image K
  rw [← e]
  exact g.integrableOn_image hf (h.integrableOn_isCompact (hK.image g.T.symm.continuous))

theorem integrableOn_vec_image {U : Set (Vec d)} {F F' : Vec d → Vec d}
    (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y)) (h : IntegrableOn F U) :
    IntegrableOn F' (g.T '' U) := by
  refine Integrable.of_eval fun k => ?_
  obtain ⟨i, rfl⟩ := g.perm.surjective k
  have hi : IntegrableOn (fun y => g.sgn i * F y i) U := (h.eval i).const_mul _
  exact g.integrableOn_image (f := fun y => g.sgn i * F y i)
    (f' := fun x => F' x (g.perm i)) (fun y => by rw [hF, g.coord_O]) hi

theorem locallyIntegrable_vec {F F' : Vec d → Vec d}
    (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y)) (h : LocallyIntegrable F volume) :
    LocallyIntegrable F' volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have e : g.T '' (g.T.symm '' K) = K := g.T.toEquiv.image_symm_image K
  rw [← e]
  exact g.integrableOn_vec_image hF (h.integrableOn_isCompact (hK.image g.T.symm.continuous))

theorem locallyIntegrableOn_vec {S : Set (Vec d)} {F F' : Vec d → Vec d}
    (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y)) (h : LocallyIntegrableOn F S volume) :
    LocallyIntegrableOn F' (g.T '' S) volume := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hi⟩ := h x hx
  refine ⟨g.T '' V, ?_, g.integrableOn_vec_image hF hi⟩
  have e : 𝓝[g.T '' S] (g.T x) = Filter.map g.T (𝓝[S] x) :=
    (g.T.isEmbedding.map_nhdsWithin_eq S x).symm
  rw [e]
  exact Filter.image_mem_map hV

/-- The pairing of a moved current with the gradient of a test function. -/
theorem dot_grad_move {J J' : Vec d → Vec d} (hJ : ∀ y, J' (g.T y) = matVecMul g.O (J y))
    {φ : Vec d → ℝ} (hφ : Differentiable ℝ φ) (y : Vec d) :
    vecDot (J' (g.T y)) (fun i => fderiv ℝ φ (g.T y) (basisVec i)) =
      vecDot (J y) (fun i => fderiv ℝ (fun y => φ (g.T y)) y (basisVec i)) := by
  rw [hJ]
  unfold vecDot
  rw [← Equiv.sum_comp g.perm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.coord_O]
  change g.sgn i * J y i * fderiv ℝ φ (g.T y) (basisVec (g.perm i)) =
    J y i * fderiv ℝ (fun y => φ (g.T y)) y (basisVec i)
  rw [g.fderiv_comp_basisVec hφ]
  ring

/-- The weak divergence commutes with the motion (Section 11). -/
theorem isWeakDivergence_move {J J' : Vec d → Vec d} {D D' : Vec d → ℝ}
    (hJ : ∀ y, J' (g.T y) = matVecMul g.O (J y)) (hD : ∀ y, D' (g.T y) = D y)
    (h : IsWeakDivergence J D) : IsWeakDivergence J' D' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨g.locallyIntegrable_vec hJ h1, g.locallyIntegrable_scalar hD h2, fun φ hφ hc => ?_⟩
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have key := h3 (fun y => φ (g.T y)) (g.contDiff_comp hφ) (g.hasCompactSupport_comp hc)
  rw [g.integral_comp, g.integral_comp
    (fun x => vecDot (J' x) (fun i => fderiv ℝ φ x (basisVec i)))]
  simp only [hD, g.dot_grad_move hJ hφd]
  exact key

/-- The weak equation `∇·J = 0` commutes with the motion (Section 8). -/
theorem isDivFreeOn_move {S : Set (Vec d)} {J J' : Vec d → Vec d}
    (hJ : ∀ y, J' (g.T y) = matVecMul g.O (J y)) (h : IsDivFreeOn S J) :
    IsDivFreeOn (g.T '' S) J' := by
  refine ⟨g.locallyIntegrableOn_vec hJ h.1, fun φ hφ hc hs => ?_⟩
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have key := h.2 (fun y => φ (g.T y)) (g.contDiff_comp hφ) (g.hasCompactSupport_comp hc)
    (g.tsupport_comp_subset hs)
  rw [g.setIntegral_image]
  simp only [g.dot_grad_move hJ hφd]
  exact key

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

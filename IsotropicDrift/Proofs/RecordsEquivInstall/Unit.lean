/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Tests
public import IsotropicDrift.Proofs.RecordsEquivInstall.Push
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitNotation

/-!
# The unit-trace problem and its witnesses under a motion (`p.records`(v), Section 13)

`InstMoved g M c cz n` says that the history `cz` is the history `c` moved by the motion `g`
(`x ↦ O x + z`, the point action of `M`) as far as the data of the installation at step `n` are
concerned. Under it, the solutions of the unit-trace problem of a group `γ` move to solutions for
the moved group, and witnesses move to witnesses.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The data of the installation at step `n` of `cz` are those of `c` moved by `g`. -/
structure RepairCtx.InstMoved (g : UpdCovMotion d) (M : Motion d) (c cz : RepairCtx d) (n : ℕ) :
    Prop where
  point : ∀ x, g.T x = M.e x
  params : cz.p = c.p
  labels : (cz.st n).labels = mapLabel M.e '' (c.st n).labels
  newLabels : cz.newLabels n = mapLabel M.e '' c.newLabels n
  admitted : cz.admitted n = M.moveGroup '' c.admitted n
  aNew : ∀ y, cz.aNew n (g.T y) = g.O * c.aNew n y * g.O.transpose
  eNew : ∀ᵐ y ∂(volume : Measure (Vec d)), cz.eNew n (g.T y) = matVecMul g.O (c.eNew n y)
  rho : ∀ y, (cz.upd n).rho (g.T y) = (c.upd n).rho y
  h : ∀ y, (cz.upd n).h (g.T y) = g.O * (c.upd n).h y * g.O.transpose

/-- The witness moved by `g`. -/
noncomputable def moveWitness (g : UpdCovMotion d) (w : InstallWitness d) : InstallWitness d :=
  ⟨actScalar g.O g.z w.u, actVec g.O g.z w.du, actVec g.O g.z w.dzeta⟩

namespace RepairCtx.InstMoved

variable {g : UpdCovMotion d} {M : Motion d} {c cz : RepairCtx d} {n : ℕ}

theorem eq_T (hm : InstMoved g M c cz n) : (M.e : Vec d → Vec d) = g.T :=
  funext fun x => (hm.point x).symm

theorem repairBall_eq (hm : InstMoved g M c cz n) (γ : GroupBall d) :
    repairBall (M.moveGroup γ) = g.T '' repairBall γ := by
  rw [Motion.repairBall_move, hm.eq_T]

theorem zeta_move (hm : InstMoved g M c cz n) (γ : GroupBall d) (x : Vec d) :
    cz.zeta n (M.moveGroup γ) (g.T x) = c.zeta n γ x := by
  unfold RepairCtx.zeta
  rw [hm.point, hm.params, hm.labels]
  change min 1 (max (1.47 * γ.radius - distN c.p (mapLabel M.e '' (c.st n).labels) (M.e x)
    (M.e γ.center)) 0 / (0.21 * γ.radius)) = _
  rw [M.distN_move]

theorem theta_move' (hm : InstMoved g M c cz n) (γ : GroupBall d) (x : Vec d) :
    cz.theta n (M.moveGroup γ) (g.T x) = c.theta n γ x := by
  rw [hm.point]
  exact RepairCtx.theta_move hm.params hm.labels γ x


/-- The flux of the unit-trace problem is moved by `g`, almost everywhere. -/
theorem flux_move (hm : InstMoved g M c cz n) (γ : GroupBall d) (u : Vec d → ℝ)
    (du : Vec d → Vec d) :
    (fun x => matVecMul (cz.aNew n x).transpose (actVec g.O g.z du x) +
        (actScalar g.O g.z u x * cz.theta n (M.moveGroup γ) x) • cz.eNew n x) =ᵐ[volume]
      actVec g.O g.z (fun y => matVecMul (c.aNew n y).transpose (du y) +
        (u y * c.theta n γ y) • c.eNew n y) := by
  refine g.ae_eq_of_T ?_
  filter_upwards [hm.eNew] with y hy
  simp only [UpdCovMotion.actVec_T, UpdCovMotion.actScalar_T, hy, hm.aNew, hm.theta_move',
    g.transpose_conj, g.matVecMul_conj, g.matVecMul_O_add, g.matVecMul_O_smul]

theorem isUnitSolution (hm : InstMoved g M c cz n) {γ : GroupBall d} {u : Vec d → ℝ}
    {du : Vec d → Vec d} (h : c.IsUnitSolution n γ u du) :
    cz.IsUnitSolution n (M.moveGroup γ) (actScalar g.O g.z u) (actVec g.O g.z du) := by
  obtain ⟨⟨v, hv1, hv2⟩, h2⟩ := h
  rw [RepairCtx.IsUnitSolution, hm.repairBall_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ1, hψ2⟩ := g.exists_h10_push v
    refine ⟨ψ, ?_, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      rw [hψ1, UpdCovMotion.actScalar_T, hv1 y hy]
    · refine (g.ae_restrict_iff (repairBall γ) _).mpr ?_
      filter_upwards [hv2] with y hy
      rw [g.actVec_T, hψ2, hy]
  · intro φ'
    have hflux := hm.flux_move γ u du
    let φ : WeakTestFunction (repairBall γ) :=
      ⟨fun y => φ'.toFun (g.T y), g.contDiff_comp φ'.contDiff, g.hasCompactSupport_comp
        φ'.hasCompactSupport, g.tsupport_comp_subset φ'.tsupport_subset⟩
    obtain ⟨hi, he⟩ := h2 φ
    have hφd : Differentiable ℝ φ'.toFun := φ'.contDiff.differentiable (by simp)
    have hpt (y : Vec d) : vecDot (actVec g.O g.z (fun y => matVecMul (c.aNew n y).transpose (du y) +
        (u y * c.theta n γ y) • c.eNew n y) (g.T y)) (fun i => φ'.partialDeriv i (g.T y)) =
        vecDot (matVecMul (c.aNew n y).transpose (du y) + (u y * c.theta n γ y) • c.eNew n y)
          (fun i => φ.partialDeriv i y) := by
      exact g.dot_grad_move (J := fun y => matVecMul (c.aNew n y).transpose (du y) +
        (u y * c.theta n γ y) • c.eNew n y) (fun y => g.actVec_T _ y) hφd y
    have hae : (fun x => vecDot (matVecMul (cz.aNew n x).transpose (actVec g.O g.z du x) +
        (actScalar g.O g.z u x * cz.theta n (M.moveGroup γ) x) • cz.eNew n x)
        (fun i => φ'.partialDeriv i x)) =ᵐ[volume.restrict (g.T '' repairBall γ)]
        fun x => vecDot (actVec g.O g.z (fun y => matVecMul (c.aNew n y).transpose (du y) +
          (u y * c.theta n γ y) • c.eNew n y) x) (fun i => φ'.partialDeriv i x) :=
      ae_restrict_of_ae (hflux.mono fun x (hx : _ = _) =>
        congrArg (fun v => vecDot v (fun i => φ'.partialDeriv i x)) hx)
    refine ⟨?_, ?_⟩
    · refine Integrable.congr (g.integrableOn_image (f := fun y => vecDot (matVecMul (c.aNew n y).transpose
        (du y) + (u y * c.theta n γ y) • c.eNew n y) (fun i => φ.partialDeriv i y)) hpt hi) hae.symm
    · rw [integral_congr_ae hae, g.setIntegral_image]
      simp only [hpt]
      exact he

theorem isWitness (hd : 1 ≤ d) (hm : InstMoved g M c cz n) {γ : GroupBall d} {w : InstallWitness d}
    (h : c.IsWitness n γ w) : cz.IsWitness n (M.moveGroup γ) (moveWitness g w) := by
  obtain ⟨hu, hcont, ⟨hloc, hgrad, hL⟩, hz, hzg⟩ := h
  have hU := hm.repairBall_eq γ
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hu' (y : Vec d) : actScalar g.O g.z w.u (g.T y) = w.u y := g.actScalar_T _ y
  have hD' (y : Vec d) : actVec g.O g.z w.du (g.T y) = matVecMul g.O (w.du y) := g.actVec_T _ y
  refine ⟨hm.isUnitSolution hu, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    have hf : actScalar g.O g.z w.u = w.u ∘ g.T.symm := by
      funext x
      change w.u _ = w.u (g.T.symm x)
      rw [g.T_symm_apply]
    change ContinuousOn (actScalar g.O g.z w.u) _
    rw [hf]
    refine hcont.comp g.T.symm.continuous.continuousOn ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  · rw [hU]
    refine ⟨g.w1pLoc_move hp hu' hloc, g.hasWeakGradientOn_move hu' hD' hgrad, ?_⟩
    intro K hK hKU i
    have hK₀ : IsCompact (g.T.symm '' K) := hK.image g.T.symm.continuous
    have hK₀U : g.T.symm '' K ⊆ repairBall γ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hKU hx
      simpa using hy
    have h1 := g.vecMemLp_move (p := ((2 * d : ℕ) : ℝ≥0∞)) (F := w.du)
      (F' := actVec g.O g.z w.du) hD' (fun j => hL _ hK₀ hK₀U j)
    rw [show g.T '' (g.T.symm '' K) = K from g.T.toEquiv.image_symm_image K] at h1
    exact h1 i
  · have h1 := g.vecMemLp_move (p := ⊤) (F := w.dzeta) (F' := actVec g.O g.z w.dzeta)
      (fun y => g.actVec_T _ y) hz
    rwa [g.image_univ] at h1
  · have h1 := g.hasWeakGradientOn_move (u := c.zeta n γ) (u' := cz.zeta n (M.moveGroup γ))
      (Du := w.dzeta) (Du' := actVec g.O g.z w.dzeta) (U := Set.univ)
      (fun y => hm.zeta_move γ y) (fun y => g.actVec_T _ y) hzg
    rwa [g.image_univ] at h1

end RepairCtx.InstMoved

end IsotropicDrift.Construction

end

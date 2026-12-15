/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SolutionOperators.SobolevGraph
public import IsotropicDrift.Foundations.SolutionOperators.CoefficientLimits
import IsotropicDrift.Foundations.SolutionOperators.CompactStability

/-!
# Sequential stability of the primal Dirichlet problem

The compact perturbation gives a local inverse bound along the coefficient
sequence. The diffusion residual at the fixed limit solution converges by
dominated convergence.
-/

public section

open PDE MeasureTheory Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal Topology RealInnerProductSpace

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift
open scoped RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {κ M : ℝ}
  {c : CoeffField d} {cs : ℕ → CoeffField d} {e : Vec d → Vec d} {es : ℕ → Vec d → Vec d}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The full physical form on zero-trace data is the sum of the two forms. -/
theorem physical_form_eq (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e) :
    (physicalIntoDual hd hU hUb hc he).comp (h10Gradient hU) =
      principalForm hU hc + driftForm hd hU hUb he := by
  simp only [physicalIntoDual, principalForm, driftForm, add_comp]

/-- The diffusion and drift forms represent the zero-trace physical operator. -/
theorem exists_equiv_principal_add_drift (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e) :
    ∃ A : Rellich.H10HilbertGraph hU ≃L[ℝ] Rellich.H10HilbertGraph hU, ∀ z w,
      ⟪A z, w⟫_ℝ = (principalForm hU hc + driftForm hd hU hUb he) z w := by
  have hobt := exists_physical_equiv hd hU hUb hκ hc he
  obtain ⟨A, hA⟩ := hobt
  refine ⟨A, fun z w => (hA z w).trans ?_⟩
  exact congrArg (fun F : Rellich.H10HilbertGraph hU →L[ℝ]
    Rellich.H10HilbertGraph hU →L[ℝ] ℝ => F z w) (physical_form_eq hd hU hUb hc he)

private theorem exists_uniform_principal_coercivity (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {κ M : ℝ} (hκ : 0 < κ) :
    ∃ a > 0, ∀ (c : CoeffField d) (hc : IsBoundedCoercive c U κ M)
      (z : Rellich.H10HilbertGraph hU), a * (‖z‖ * ‖z‖) ≤ principalForm hU hc z z := by
  have hobt := exists_norm_sq_le_gradient hd hU hUb
  obtain ⟨C, hC, hgrad⟩ := hobt
  refine ⟨κ / C, div_pos hκ hC, fun a ha z => ?_⟩
  rw [← pow_two]
  calc
    _ ≤ κ / C * (C * ‖h10Gradient hU z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hgrad z) (div_nonneg hκ.le hC.le)
    _ = κ * ‖h10Gradient hU z‖ ^ 2 := by field_simp
    _ ≤ _ := mul_norm_gradient_sq_le_principalForm hU ha z

private theorem physical_injective_at_zero (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e) :
    ∀ x : Rellich.H10HilbertGraph hU,
      (principalForm hU hc + driftForm hd hU hUb he) x = 0 → x = 0 := by
  have hobt := exists_equiv_principal_add_drift hd hU hUb hκ hc he
  obtain ⟨A, hA⟩ := hobt
  intro x hx
  have hAx : A x = 0 := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_zero_left]
    exact (hA x y).trans (congrArg (fun L : Rellich.H10HilbertGraph hU →L[ℝ] ℝ => L y) hx)
  exact A.injective (hAx.trans A.map_zero.symm)

private theorem eventually_primal_lower_bound (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (he : MemDriftLpOn U e) (hes : ∀ n, MemDriftLpOn U (es n))
    (hcLim : ∀ i j, ∀ᵐ x ∂volumeOn U, Tendsto (fun n => cs n x i j) atTop (𝓝 (c x i j)))
    (heLim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (es n x - e x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0)) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z, δ * ‖z‖ ≤
      ‖(principalForm hU (hcs n) + driftForm hd hU hUb (hes n)) z‖ := by
  obtain ⟨a, ha, hcoer⟩ := exists_uniform_principal_coercivity hd hU hUb (M := M) hκ
  exact eventually_lower_bound_of_compact (V := Rellich.H10HilbertGraph hU)
    (fun n => principalForm hU (hcs n)) (fun n => driftForm hd hU hUb (hes n))
    (principalForm hU hc) (driftForm hd hU hUb he) ha
    (fun n => hcoer (cs n) (hcs n)) (hcoer c hc)
    (fun z => tendsto_principalIntoDual_of_ae hU hc hcs hcLim (h10Gradient hU z))
    (tendsto_driftForm_of_eLpNorm hd hU hUb he hes heLim)
    (isCompactOperator_driftForm hd hU hUb he) (physical_injective_at_zero hd hU hUb hκ hc he)

/-- An eventual uniform lower bound for the physical operator and its transpose. -/
theorem eventually_physical_lower_bound (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (he : MemDriftLpOn U e) (hes : ∀ n, MemDriftLpOn U (es n))
    (hcLim : ∀ i j, ∀ᵐ x ∂volumeOn U, Tendsto (fun n => cs n x i j) atTop (𝓝 (c x i j)))
    (heLim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (es n x - e x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0)) :
    let T := fun n => principalForm hU (hcs n) + driftForm hd hU hUb (hes n)
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z, δ * ‖z‖ ≤ ‖T n z‖ ∧ δ * ‖z‖ ≤ ‖(T n).flip z‖ := by
  intro T
  have hobt := eventually_primal_lower_bound hd hU hUb hκ hc hcs he hes hcLim heLim
  obtain ⟨δ, hδ, hb⟩ := hobt
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb] with n hn z
  have hobt := exists_equiv_principal_add_drift hd hU hUb hκ (hcs n) (hes n)
  obtain ⟨B, hB⟩ := hobt
  exact ⟨hn z, lower_bound_flip (T n) B hB hδ hn z⟩

/-- The zero-trace correction solves the weak equation with the trace lift
moved to the right-hand side. -/
theorem primal_correction_eq (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : IsBoundedCoercive c U κ M) (he : MemDriftLpOn U e)
    {f : Vec d → ℝ} (hf : MemL2On U f) {u g : H1Function U} {w : H10Function U}
    (hu : IsWeakSol U c e f 0 u)
    (hval : ∀ᵐ x ∂volumeOn U, u.toFun x - g.toFun x = w.toFun x)
    (hgrad : ∀ᵐ x ∂volumeOn U, u.grad x - g.grad x = w.grad x) :
    (principalForm hU hc + driftForm hd hU hUb he) (toH10HilbertGraph hU w) =
      sourceIntoDual hU (hf.toLp f) -
        physicalIntoDual hd hU hUb hc he g.gradMemL2.toHilbertVectorLp := by
  have heq := congrArg H1HilbertGraph.gradientCLM (sobolevClass_eq_add hU hval hgrad)
  rw [map_add, H1HilbertGraph.gradientCLM_apply, H1HilbertGraph.gradientCLM_apply,
    sobolevClass_gradient, sobolevClass_gradient] at heq
  change u.gradMemL2.toHilbertVectorLp = g.gradMemL2.toHilbertVectorLp +
    h10Gradient hU (toH10HilbertGraph hU w) at heq
  let Q := physicalIntoDual hd hU hUb hc he
  have hphys : Q u.gradMemL2.toHilbertVectorLp = sourceIntoDual hU (hf.toLp f) := by
    ext z : 1
    have hobt := exists_toH10HilbertGraph hU z
    obtain ⟨φ, rfl⟩ := hobt
    dsimp only [Q]
    rw [physicalIntoDual_apply, sourceIntoDual_apply]
    have h0 : ∀ r : Vec d, vecDot 0 r = 0 := fun r => by simp [vecDot]
    simpa only [Pi.zero_apply, h0, integral_zero, add_zero] using (hu φ).2.2
  rw [heq, map_add] at hphys
  rw [← hphys, add_sub_cancel_left]
  exact (congrArg (fun F : Rellich.H10HilbertGraph hU →L[ℝ]
    Rellich.H10HilbertGraph hU →L[ℝ] ℝ => F (toH10HilbertGraph hU w))
    (physical_form_eq hd hU hUb hc he)).symm

private theorem tendsto_principalIntoDual_apply (hU : IsOpen U)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (hcLim : ∀ i j, ∀ᵐ x ∂volumeOn U, Tendsto (fun n => cs n x i j) atTop (𝓝 (c x i j)))
    {G : HilbertVectorLp U 2} {Gs : ℕ → HilbertVectorLp U 2}
    (hG : Tendsto Gs atTop (𝓝 G)) :
    Tendsto (fun n => principalIntoDual hU (hcs n) (Gs n)) atTop (𝓝 (principalIntoDual hU hc G)) := by
  have hs : Tendsto (fun n => principalIntoDual hU (hcs n) (Gs n - G)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => ‖fluxIntoDual hU‖ * M * ‖Gs n - G‖)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · exact ((principalIntoDual hU (hcs n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_principalIntoDual_le hU (hcs n)) (norm_nonneg _))
    · have h := (tendsto_iff_norm_sub_tendsto_zero.mp hG).const_mul (‖fluxIntoDual hU‖ * M)
      rwa [mul_zero] at h
  simpa only [map_sub, sub_add_cancel, zero_add] using
    hs.add (tendsto_principalIntoDual_of_ae hU hc hcs hcLim G)

/-- Strong H¹ stability of the primal solutions, for almost-everywhere
diffusion convergence and strong convergence of the drift, lift and source. -/
theorem tendsto_weakSol (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hκ : 0 < κ)
    (hc : IsBoundedCoercive c U κ M) (hcs : ∀ n, IsBoundedCoercive (cs n) U κ M)
    (he : MemDriftLpOn U e) (hes : ∀ n, MemDriftLpOn U (es n))
    (hcLim : ∀ i j, ∀ᵐ x ∂volumeOn U, Tendsto (fun n => cs n x i j) atTop (𝓝 (c x i j)))
    (heLim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (es n x - e x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0))
    {f : Vec d → ℝ} {fs : ℕ → Vec d → ℝ} (hf : MemL2On U f)
    (hfs : ∀ n, MemL2On U (fs n))
    (hfLim : Tendsto (fun n => (hfs n).toLp (fs n)) atTop (𝓝 (hf.toLp f)))
    {g u : H1Function U} {gs us : ℕ → H1Function U}
    (hgLim : Tendsto (fun n => sobolevClass (gs n)) atTop (𝓝 (sobolevClass g)))
    (htrace : SameTrace u g) (htraces : ∀ n, SameTrace (us n) (gs n))
    (hu : IsWeakSol U c e f 0 u) (hus : ∀ n, IsWeakSol U (cs n) (es n) (fs n) 0 (us n)) :
    Tendsto (fun n => sobolevClass (us n)) atTop (𝓝 (sobolevClass u)) := by
  classical
  obtain ⟨w, hw, hwg⟩ := htrace
  choose ws hws hwsg using htraces
  let z := toH10HilbertGraph hU w
  let zs := fun n => toH10HilbertGraph hU (ws n)
  let T := fun n => principalForm hU (hcs n) + driftForm hd hU hUb (hes n)
  let T₀ := principalForm hU hc + driftForm hd hU hUb he
  have hL := primal_correction_eq hd hU hUb hc he hf hu hw hwg
  have hLs := fun n => primal_correction_eq hd hU hUb (hcs n) (hes n) (hfs n)
    (hus n) (hws n) (hwsg n)
  have hg := (H1HilbertGraph.gradientCLM.continuous.tendsto _).comp hgLim
  have hg' : Tendsto (fun n => (gs n).gradMemL2.toHilbertVectorLp) atTop
      (𝓝 g.gradMemL2.toHilbertVectorLp) := by
    change Tendsto (fun n => H1HilbertGraph.gradientCLM (sobolevClass (gs n))) atTop _ at hg
    simpa only [H1HilbertGraph.gradientCLM_apply, sobolevClass_gradient] using hg
  have hP := tendsto_principalIntoDual_apply hU hc hcs hcLim hg'
  have hD := tendsto_driftIntoDual_of_eLpNorm hd hU hUb he hes heLim
  have happ : Continuous (fun p : (HilbertVectorLp U 2 →L[ℝ]
      Rellich.H10HilbertGraph hU →L[ℝ] ℝ) × HilbertVectorLp U 2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hadd := hP.add ((happ.tendsto _).comp (hD.prodMk_nhds hg'))
  have hsource := ((sourceIntoDual hU).continuous.tendsto (hf.toLp f)).comp hfLim
  have hsol : Tendsto (fun n => T n (zs n)) atTop (𝓝 (T₀ z)) := by
    simp only [T, zs, hLs, T₀, z, hL, physicalIntoDual, add_apply]
    exact hsource.sub hadd
  have hfixed : Tendsto (fun n => T n z) atTop (𝓝 (T₀ z)) :=
    tendsto_physicalIntoDual_of_coefficients hd hU hUb hc hcs he hes hcLim heLim (h10Gradient hU z)
  have hres : Tendsto (fun n => T n (zs n - z)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using hsol.sub hfixed
  have hobt := eventually_physical_lower_bound hd hU hUb hκ hc hcs he hes hcLim heLim
  obtain ⟨δ, hδ, hb⟩ := hobt
  have hz := tendsto_of_residual T hδ (hb.mono fun _ hn x => (hn x).1) zs z hres
  have hi := ((Rellich.h10HilbertClosedSubmodule hU).toSubmodule.subtypeL.continuous.tendsto z).comp hz
  simp only [sobolevClass_eq_add hU hw hwg, fun n => sobolevClass_eq_add hU (hws n) (hwsg n)]
  exact hgLim.add hi

end

end IsotropicDrift.Foundations.SolutionOperators

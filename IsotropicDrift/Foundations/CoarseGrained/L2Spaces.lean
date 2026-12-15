/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import Mathlib.MeasureTheory.Function.L2Space
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import PDEFoundation.Sobolev.H1.ZeroBoundaryLimit
import PDEFoundation.Sobolev.Ch4.H10

/-!
# The potential and solenoidal subspaces of `L²(U; ℝᵈ)`

`∇H¹₀(U)` and the solenoidal fields with vanishing normal trace, as closed subspaces of
the product of the scalar `L²(U)` spaces.  Closedness of the potential space uses only the
Poincaré inequality on a bounded open set.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- Scalar `L²(U)`. -/
noncomputable abbrev ScalarL2 (U : Set (PDE.Vec d)) := Lp ℝ 2 (volume.restrict U)

/-- `∇H¹₀(U)` inside `L²(U)ᵈ`. -/
def potentialL2 {U : Set (PDE.Vec d)} (hU : IsOpen U) : Submodule ℝ (Fin d → ScalarL2 U) where
  carrier := {G | ∃ φ : PDE.H10Function U,
    ∀ i, (G i : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => φ.toH1Function.grad x i}
  zero_mem' := by
    obtain ⟨φ, hφ⟩ := exists_h10_zero hU
    refine ⟨φ, fun i => ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx
    rw [hφ]
    exact hx
  add_mem' := by
    rintro G H ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    obtain ⟨χ, hχ⟩ := exists_h10_add φ ψ
    refine ⟨χ, fun i => ?_⟩
    filter_upwards [Lp.coeFn_add (G i) (H i), hφ i, hψ i] with x h1 h2 h3
    rw [hχ, Pi.add_apply, h1]
    simp [h2, h3]
  smul_mem' := by
    rintro a G ⟨φ, hφ⟩
    obtain ⟨χ, hχ⟩ := exists_h10_smul a φ
    refine ⟨χ, fun i => ?_⟩
    filter_upwards [Lp.coeFn_smul a (G i), hφ i] with x h1 h2
    rw [hχ, PDE.H1Function.smul_grad, Pi.smul_apply, h1]
    simp [h2]

/-- The `L²` pairing of a field with the gradient of an `H¹(U)` function. -/
noncomputable def gradPairing {U : Set (PDE.Vec d)} (ψ : PDE.H1Function U) :
    (Fin d → ScalarL2 U) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ ((ψ.gradMemL2 i).toLp _)).comp (ContinuousLinearMap.proj i)

theorem gradPairing_apply {U : Set (PDE.Vec d)} (ψ : PDE.H1Function U)
    (G : Fin d → ScalarL2 U) :
    gradPairing ψ G =
      ∫ x in U, PDE.vecDot (fun i => (G i : PDE.Vec d → ℝ) x) (ψ.grad x) := by
  have hint : ∀ i, Integrable
      (fun x => (G i : PDE.Vec d → ℝ) x * ψ.grad x i) (volume.restrict U) := fun i =>
    (Lp.memLp (G i)).integrable_mul (ψ.gradMemL2 i)
  unfold PDE.vecDot
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [gradPairing, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ψ.gradMemL2 i).coeFn_toLp] with x hx
  rw [hx]
  simp

/-- The solenoidal fields with vanishing normal trace inside `L²(U)ᵈ`. -/
noncomputable def solenoidalL2 (U : Set (PDE.Vec d)) : Submodule ℝ (Fin d → ScalarL2 U) :=
  ⨅ ψ : PDE.H1Function U, LinearMap.ker (gradPairing ψ).toLinearMap

theorem mem_solenoidalL2 {U : Set (PDE.Vec d)} {G : Fin d → ScalarL2 U} :
    G ∈ solenoidalL2 U ↔ ∀ ψ : PDE.H1Function U, gradPairing ψ G = 0 := by
  simp [solenoidalL2, Submodule.mem_iInf]

theorem isClosed_solenoidalL2 (U : Set (PDE.Vec d)) :
    IsClosed (solenoidalL2 U : Set (Fin d → ScalarL2 U)) := by
  have : (solenoidalL2 U : Set (Fin d → ScalarL2 U)) =
      ⋂ ψ : PDE.H1Function U, {G | gradPairing ψ G = 0} := by
    ext G
    simp [mem_solenoidalL2]
  rw [this]
  exact isClosed_iInter fun ψ => isClosed_eq (gradPairing ψ).continuous continuous_const

/-- A solenoidal representative yields an element of `solenoidalL2`. -/
theorem toLp_mem_solenoidalL2 {U : Set (PDE.Vec d)} {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) :
    (fun i => (hg.1 i).toLp _) ∈ solenoidalL2 U := by
  refine mem_solenoidalL2.2 fun ψ => ?_
  rw [gradPairing_apply]
  refine Eq.trans (integral_congr_ae ?_) (hg.2 ψ)
  filter_upwards [ae_all_iff.2 fun i => (hg.1 i).coeFn_toLp] with x hx
  simp only [hx]

/-- The representative of an element of `solenoidalL2` is solenoidal. -/
theorem isSolenoidalZero_of_mem {U : Set (PDE.Vec d)} {G : Fin d → ScalarL2 U}
    (hG : G ∈ solenoidalL2 U) :
    IsSolenoidalZero U (fun x i => (G i : PDE.Vec d → ℝ) x) :=
  ⟨fun i => Lp.memLp (G i), fun ψ => by
    rw [← gradPairing_apply]
    exact mem_solenoidalL2.1 hG ψ⟩

/-- The representative of an `H¹₀` gradient yields an element of `potentialL2`. -/
theorem toLp_mem_potentialL2 {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (φ : PDE.H10Function U) :
    (fun i => (φ.toH1Function.gradMemL2 i).toLp _) ∈ potentialL2 hU :=
  ⟨φ, fun i => (φ.toH1Function.gradMemL2 i).coeFn_toLp⟩

private theorem tendsto_setIntegral_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℕ → Lp ℝ 2 ν} {G : Lp ℝ 2 ν} (hF : Tendsto F atTop (𝓝 G)) {h : α → ℝ}
    (hh : MemLp h 2 ν) :
    Tendsto (fun n => ∫ x, F n x * h x ∂ν) atTop (𝓝 (∫ x, G x * h x ∂ν)) := by
  have key : ∀ f : Lp ℝ 2 ν, ∫ x, f x * h x ∂ν = inner ℝ (hh.toLp h) f := by
    intro f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  simp only [key]
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hF

/-- `∇H¹₀(U)` is closed in `L²(U)ᵈ` for every bounded open `U`. -/
theorem isClosed_potentialL2 {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    IsClosed (potentialL2 hU : Set (Fin d → ScalarL2 U)) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact isClosed_discrete _
  refine IsSeqClosed.isClosed fun Gs G hmem hlim => ?_
  choose φ hφ using hmem
  set i0 : Fin d := ⟨0, hd⟩
  obtain ⟨C, hC, hP⟩ := exists_poincare_h10 hU hUb i0
  have hGi : ∀ i, Tendsto (fun n => Gs n i) atTop (𝓝 (G i)) := fun i =>
    (tendsto_pi_nhds.1 hlim) i
  set F : ℕ → ScalarL2 U := fun n => (φ n).toH1Function.memL2.toLp _ with hF
  have hdist : ∀ n m, dist (F n) (F m) ≤ C * dist (Gs n i0) (Gs m i0) := by
    intro n m
    obtain ⟨χ, hχ⟩ := exists_h10_sub (φ n) (φ m)
    have h1 : F n - F m = χ.toH1Function.memL2.toLp _ := by
      rw [hF]
      dsimp only
      rw [← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      simp [hχ]
    have h2 : Gs n i0 - Gs m i0 = (χ.toH1Function.gradMemL2 i0).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (Gs n i0) (Gs m i0), hφ n i0, hφ m i0,
        (χ.toH1Function.gradMemL2 i0).coeFn_toLp] with x e1 e2 e3 e4
      rw [e1, e4, Pi.sub_apply, e2, e3, hχ]
      simp
    rw [dist_eq_norm, dist_eq_norm, h1, h2]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_toLp_sq, norm_toLp_sq]
    exact hP χ
  have hcauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hG0 := Metric.cauchySeq_iff.1 (hGi i0).cauchySeq (ε / (C + 1)) (by positivity)
    obtain ⟨N, hN⟩ := hG0
    refine ⟨N, fun n hn m hm => ?_⟩
    calc dist (F n) (F m) ≤ C * dist (Gs n i0) (Gs m i0) := hdist n m
      _ ≤ (C + 1) * dist (Gs n i0) (Gs m i0) :=
        mul_le_mul_of_nonneg_right (by linarith only) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left (hN n hn m hm) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨F0, hF0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hweak : PDE.HasWeakGradientOn U (fun x => F0 x) (fun x i => G i x) := by
    intro i ψ hψ hψc hψU
    have hψ2 : MemLp ψ 2 (volume.restrict U) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict U
    have hdψ : MemLp (fun x => fderiv ℝ ψ x (PDE.basisVec i)) 2 (volume.restrict U) :=
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψc.fderiv_apply ℝ _)).restrict U
    have hl := tendsto_setIntegral_mul hF0 hdψ
    have hr := (tendsto_setIntegral_mul (hGi i) hψ2).neg
    refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
    have h := (φ n).toH1Function.hasWeakGradient i ψ hψ hψc hψU
    have e1 : ∫ x in U, F n x * fderiv ℝ ψ x (PDE.basisVec i) =
        ∫ x in U, (φ n).toH1Function.toFun x * fderiv ℝ ψ x (PDE.basisVec i) := by
      refine integral_congr_ae ?_
      filter_upwards [(φ n).toH1Function.memL2.coeFn_toLp] with x hx
      rw [hF]
      dsimp only
      rw [hx]
    have e2 : ∫ x in U, Gs n i x * ψ x =
        ∫ x in U, (φ n).toH1Function.grad x i * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hφ n i] with x hx
      rw [hx]
    rw [e1, e2, h]
  set f : PDE.H1Function U :=
    { toFun := fun x => F0 x
      grad := fun x i => G i x
      memL2 := Lp.memLp F0
      gradMemL2 := fun i => Lp.memLp (G i)
      hasWeakGradient := hweak } with hf
  have hfun : Tendsto (fun n => eLpNorm (fun x => f.toFun x - (φ n).toH1Function.toFun x)
      2 (volume.restrict U)) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F F0).1 hF0).congr fun n => ?_
    rw [eLpNorm_sub_comm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(φ n).toH1Function.memL2.coeFn_toLp] with x hx
    simp only [hF, Pi.sub_apply, hx, hf]
  have hgrad : ∀ i, Tendsto (fun n => eLpNorm
      (fun x => f.grad x i - (φ n).toH1Function.grad x i) 2 (volume.restrict U))
      atTop (𝓝 0) := by
    intro i
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hGi i)).congr fun n => ?_
    rw [eLpNorm_sub_comm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hφ n i] with x hx
    simp only [Pi.sub_apply, hx, hf]
  have hH10 : PDE.MemH10 U f.toFun :=
    PDE.memH10_of_tendsto_H1 hU f (fun n => (φ n).toH1Function)
      (fun n => (φ n).memH10) hfun hgrad
  exact ⟨PDE.Ch4Infra.ofMemH10 hU f hH10, fun i => Eventually.of_forall fun x => rfl⟩

end IsotropicDrift.Foundations

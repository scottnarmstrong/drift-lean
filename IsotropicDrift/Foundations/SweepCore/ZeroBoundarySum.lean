/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryRepresentative
import IsotropicDrift.Foundations.Bogovskii.FiniteMeasureLp
import PDEFoundation.Sobolev.W1p.ZeroBoundaryPoincare

/-!
# Adding the Sobolev potentials

The sum (Q) in Section 8 belongs to the zero-boundary Sobolev space
on the active union. The same addition gives the regularity of
(Theta) in Section 8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii IsotropicDrift.Construction

variable {d : ℕ}

private theorem coeFn_lp_sum {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure X}
    (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero E p μ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx hy
    simp only [hx, hy, Pi.add_apply]

private theorem w10p_exists_sum_representative {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set (Vec d)} (hU : IsOpen U) (s : Finset ι)
    (u : ι → W1pFunction U p) (hu : ∀ i, (u i).HasSupportedSmoothApproximation) :
    ∃ v : W1pFunction U p, v.HasSupportedSmoothApproximation ∧
      v.toFun =ᵐ[volumeOn U] (fun x => ∑ i ∈ s, u i x) ∧
      v.grad =ᵐ[volumeOn U] (fun x => ∑ i ∈ s, (u i).grad x) := by
  let z (i : ι) : W10pGraph (p := p) hU :=
    ⟨(u i).toW1pGraph, (u i).mem_w10pGraph_of_hasSupportedSmoothApproximation hU (hu i)⟩
  let t := ∑ i ∈ s, z i
  obtain ⟨v, hv, hvG⟩ := exists_w10pGraphRepresentative hU t
  have hval : (v.toW1pGraph).1.1 = ∑ i ∈ s, w10pValueCLM hU p (z i) := by
    rw [hvG, ← w10pValueCLM_apply hU p t]
    exact map_sum (w10pValueCLM hU p) _ _
  have hg : (v.toW1pGraph).1.2 = ∑ i ∈ s, w10pGradientCLM (p := p) hU (z i) := by
    rw [hvG]
    exact map_sum (w10pGradientCLM (p := p) hU) _ _
  have hv_ae := v.coeFn_toW1pGraph_fst.symm
  rw [hval] at hv_ae
  have hg_ae := v.coeFn_toW1pGraph_snd.symm
  rw [hg] at hg_ae
  refine ⟨v, hv, hv_ae.trans ((coeFn_lp_sum s (fun i => w10pValueCLM hU p (z i))).trans ?_), ?_⟩
  · have h : ∀ i, ⇑(w10pValueCLM hU p (z i)) =ᵐ[volumeOn U] (u i).toFun :=
      fun i => by rw [w10pValueCLM_apply]; exact (u i).coeFn_toW1pGraph_fst
    filter_upwards [s.eventually_all.mpr (fun i _ => h i)] with x hx
    exact Finset.sum_congr rfl fun i hi => hx i hi
  · have h :
        ∀ i, ⇑(w10pGradientCLM (p := p) hU (z i)) =ᵐ[volumeOn U] toHilbertVecField (u i).grad :=
      fun i => (u i).coeFn_toW1pGraph_snd
    filter_upwards [hg_ae, coeFn_lp_sum s (fun i => w10pGradientCLM (p := p) hU (z i)),
      s.eventually_all.mpr (fun i _ => h i)] with x hx hy hz
    have he : toHilbertVecField v.grad x = ∑ i ∈ s, toHilbertVecField (u i).grad x :=
      hx.trans (hy.trans (Finset.sum_congr rfl fun i hi => hz i hi))
    let e : Vec d →+ HilbertVec d :=
      { toFun := Vec.toHilbertVec
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change e (v.grad x) = ∑ i ∈ s, e ((u i).grad x) at he
    have he' : e (v.grad x) = e (∑ i ∈ s, (u i).grad x) := he.trans (map_sum e _ _).symm
    exact congrArg HilbertVec.toVec he'

private theorem integrable_mul_test {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : MemLp f p volume) {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) volume :=
  (hf.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hψ hψc

/-- Global weak gradients add. -/
theorem hasWeakGradientOn_univ_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ι → Vec d → ℝ} {Df : ι → Vec d → Vec d}
    (hf : ∀ i, MemLp (f i) p volume) (hD : ∀ i, VecMemLp p univ (Df i))
    (hw : ∀ i, HasWeakGradientOn univ (f i) (Df i)) :
    HasWeakGradientOn univ (fun x => ∑ i, f i x) (fun x => ∑ i, Df i x) := by
  intro k φ hφ hφc hφs
  have h1 (i : ι) : Integrable (fun x => f i x * fderiv ℝ φ x (basisVec k)) volume :=
    integrable_mul_test hp (hf i)
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (basisVec k))
  have h2 (i : ι) : Integrable (fun x => Df i x k * φ x) volume := by
    have := integrable_mul_test hp (by simpa [VecMemLp, Measure.restrict_univ] using hD i k)
      hφ.continuous hφc
    exact this
  simp only [setIntegral_univ] at hw ⊢
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h1 i), integral_finsetSum _ (fun i _ => h2 i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simpa using hw i k φ hφ hφc hφs

/-- The zero-boundary property is stable under finite sums, as used
for (Q) and for the outward (Theta) in Section 8. -/
theorem isW10pMat_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Set (Vec d)} (hU : IsOpen U) {Q : ι → Vec d → Mat d}
    {D : ι → Fin d → Fin d → Vec d → Vec d}
    (hQ : ∀ i, IsW10pMat p U (Q i) (D i)) :
    IsW10pMat p U (fun x => ∑ i, Q i x) (fun j k x => ∑ i, D i j k x) := by
  intro j k
  choose u hu huQ huD using fun i => (hQ i j k).1
  obtain ⟨v, hv, hvQ, hvD⟩ := w10p_exists_sum_representative hU Finset.univ u hu
  refine ⟨⟨v, hv, hvQ.trans ?_, hvD.trans ?_⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Finset.univ.eventually_all.mpr (fun i _ => huQ i)] with x hx
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl hx
  · filter_upwards [Finset.univ.eventually_all.mpr (fun i _ => huD i)] with x hx
    exact Finset.sum_congr rfl hx
  · intro x hx
    change (∑ i, Q i x) j k = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (hQ i j k).2.1 x hx
  · simp_rw [Matrix.sum_apply]
    exact memLp_finsetSum _ fun i _ => (hQ i j k).2.2.1
  · intro l
    simp_rw [Finset.sum_apply]
    exact memLp_finsetSum _ fun i _ => (hQ i j k).2.2.2.1 l
  · simp_rw [Matrix.sum_apply]
    exact hasWeakGradientOn_univ_sum (Fact.out : 1 ≤ p) (fun i => (hQ i j k).2.2.1)
      (fun i => (hQ i j k).2.2.2.1) (fun i => (hQ i j k).2.2.2.2)

/-- Add two Sobolev matrix representatives and their weak gradients. -/
theorem isW1pMat_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (Vec d)}
    {Q R : Vec d → Mat d} {DQ DR : Fin d → Fin d → Vec d → Vec d}
    (hQ : IsW1pMat p U Q DQ) (hR : IsW1pMat p U R DR) :
    IsW1pMat p U (fun x => Q x + R x) (fun i j x => DQ i j x + DR i j x) := by
  let u (i j : Fin d) : W1pFunction U p :=
    ⟨_, _, hQ.1 i j, hQ.2.2 i j, hQ.2.1 i j⟩
  let v (i j : Fin d) : W1pFunction U p :=
    ⟨_, _, hR.1 i j, hR.2.2 i j, hR.2.1 i j⟩
  exact ⟨fun i j => (u i j + v i j).memLp, fun i j => (u i j + v i j).hasWeakGradient,
    fun i j => (u i j + v i j).gradMemLp⟩

end IsotropicDrift.Foundations.SweepCore

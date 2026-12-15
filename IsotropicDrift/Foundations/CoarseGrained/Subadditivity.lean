/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Subadditivity

The paper, Lemma `l.cg`(b): for finitely many disjoint open pieces of `U`
of full measure, `A(U; c) ≤ ∑ᵢ (|Uᵢ| / |U|) A(Uᵢ; c)`.  The pieces need only be open.
-/

public section

open MeasureTheory Matrix Filter

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}
  {ι : Type*} {V : ι → Set (PDE.Vec d)}

/-- Potentials on open pieces glue by zero extension. -/
private theorem exists_glued_potential (hU : IsOpen U) (hVo : ∀ i, IsOpen (V i))
    (hVU : ∀ i, V i ⊆ U) (φ : ∀ i, PDE.H10Function (V i)) (s : Finset ι) :
    ∃ Φ : PDE.H10Function U, Φ.toH1Function.grad =
      fun x => ∑ i ∈ s, (V i).indicator (φ i).toH1Function.grad x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Φ, hΦ⟩ := exists_h10_zero hU
    exact ⟨Φ, by simpa using hΦ⟩
  | insert i s hi ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    obtain ⟨Ψ, hΨ⟩ := exists_h10_add ((φ i).zeroExtend hU (hVo i) (hVU i)) Φ
    refine ⟨Ψ, ?_⟩
    rw [hΨ, PDE.H10Function.zeroExtend_grad, hΦ]
    funext x
    rw [Finset.sum_insert hi]

private theorem sum_indicator_apply_of_mem [Fintype ι] {β : Type*} [AddCommMonoid β]
    (hdisj : Pairwise (Function.onFun Disjoint V)) (f : ι → PDE.Vec d → β) {i : ι}
    {x : PDE.Vec d} (hx : x ∈ V i) : ∑ j, (V j).indicator (f j) x = f i x := by
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem
      (fun hj => Set.disjoint_left.1 (hdisj hji) hj hx) _
  · simp

/-- Solenoidal fields on disjoint open pieces glue. -/
private theorem isSolenoidalZero_glue [Fintype ι] (hVo : ∀ i, IsOpen (V i))
    (hVU : ∀ i, V i ⊆ U) (g : ι → PDE.Vec d → PDE.Vec d)
    (hg : ∀ i, IsSolenoidalZero (V i) (g i)) :
    IsSolenoidalZero U (fun x => ∑ i, (V i).indicator (g i) x) := by
  have hres : ∀ i, (volume.restrict U).restrict (V i) = volume.restrict (V i) := fun i =>
    Measure.restrict_restrict_of_subset (hVU i)
  have hcoord : ∀ (j : Fin d) (x : PDE.Vec d),
      (∑ i, (V i).indicator (g i) x) j = ∑ i, (V i).indicator (fun y => g i y j) x := by
    intro j x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ V i <;> simp [hx]
  have hmem : ∀ (j : Fin d) i,
      MemLp ((V i).indicator fun y => g i y j) 2 (volume.restrict U) := by
    intro j i
    rw [memLp_indicator_iff_restrict (hVo i).measurableSet, hres]
    exact (hg i).1 j
  refine ⟨fun j => ?_, fun ψ => ?_⟩
  · simp only [hcoord]
    exact memLp_finsetSum _ fun i _ => hmem j i
  have hdot : ∀ x, PDE.vecDot (∑ i, (V i).indicator (g i) x) (ψ.grad x) =
      ∑ i, (V i).indicator (fun y => PDE.vecDot (g i y) (ψ.grad y)) x := by
    intro x
    change (∑ i, (V i).indicator (g i) x) ⬝ᵥ ψ.grad x = _
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ V i
    · simp only [Set.indicator_of_mem hx]; rfl
    · simp [hx]
  have hint : ∀ i, Integrable
      ((V i).indicator fun y => PDE.vecDot (g i y) (ψ.grad y)) (volume.restrict U) := by
    intro i
    rw [integrable_indicator_iff (hVo i).measurableSet, IntegrableOn, hres]
    exact integrable_finsetSum _ fun j _ =>
      ((hg i).1 j).integrable_mul ((ψ.restrict (hVo i) (hVU i)).gradMemL2 j)
  simp only [hdot]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_indicator (hVo i).measurableSet, hres]
  exact (hg i).2 (ψ.restrict (hVo i) (hVU i))

/-- **Subadditivity** (`l.cg`(b)), in quadratic-form sense. -/
theorem coarseGrained_quadratic_le_sum [Fintype ι] (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (h : EllipticOn U c μ M) (hVo : ∀ i, IsOpen (V i))
    (hVU : ∀ i, V i ⊆ U) (hdisj : Pairwise (Function.onFun Disjoint V))
    (hfull : volume (U \ ⋃ i, V i) = 0)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {B : ι → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (hB : ∀ i, IsCoarseGrained (V i) c (B i)) (P : Fin d ⊕ Fin d → ℝ) :
    P ⬝ᵥ (A *ᵥ P) ≤
      ∑ i, volume.real (V i) / volume.real U * (P ⬝ᵥ (B i *ᵥ P)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  obtain ⟨p, q, rfl⟩ : ∃ p q : PDE.Vec d, P = Sum.elim p q :=
    ⟨P ∘ Sum.inl, P ∘ Sum.inr, (Sum.elim_comp_inl_inr P).symm⟩
  choose φ g hg he using fun i => ((hB i).2 p q).1
  obtain ⟨Φ, hΦ⟩ := exists_glued_potential hU hVo hVU φ Finset.univ
  set G : PDE.Vec d → PDE.Vec d := fun x => ∑ i, (V i).indicator (g i) x with hG
  have hGsol : IsSolenoidalZero U G := isSolenoidalZero_glue hVo hVU g hg
  set F : PDE.Vec d → ℝ := fun x =>
    Sum.elim (p + Φ.toH1Function.grad x) (q + G x) ⬝ᵥ
      (blockMatrix (c x) *ᵥ Sum.elim (p + Φ.toH1Function.grad x) (q + G x)) with hF
  have hmem : ∀ α, MemLp (fun x =>
      Sum.elim (p + Φ.toH1Function.grad x) (q + G x) α) 2 (volume.restrict U) := by
    intro α
    cases α with
    | inl i => exact (memLp_const (p i)).add (Φ.toH1Function.gradMemL2 i)
    | inr i => exact (memLp_const (q i)).add (hGsol.1 i)
  have hFi : IntegrableOn F U := h.integrable_pairing hmem hmem
  have hle := (hA.2 p q).2 ⟨Φ, G, hGsol, rfl⟩
  have hsub : (⋃ i, V i) ⊆ U := Set.iUnion_subset hVU
  have hae : (⋃ i, V i : Set (PDE.Vec d)) =ᵐ[volume] U :=
    ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], hfull⟩
  have hsplit : ∫ x in U, F x = ∑ i, ∫ x in V i, F x := by
    rw [← setIntegral_congr_set hae]
    exact integral_iUnion_fintype (fun i => (hVo i).measurableSet) hdisj
      (fun i => hFi.mono_set (hVU i))
  have hpiece : ∀ i, ∫ x in V i, F x =
      volume.real (V i) * (Sum.elim p q ⬝ᵥ (B i *ᵥ Sum.elim p q)) := by
    intro i
    have : IsFiniteMeasure (volume.restrict (V i)) :=
      isFiniteMeasure_restrict.2 (hUb.subset (hVU i)).measure_lt_top.ne
    have hFeq : ∫ x in V i, F x = ∫ x in V i,
        Sum.elim (p + (φ i).toH1Function.grad x) (q + g i x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ
            Sum.elim (p + (φ i).toH1Function.grad x) (q + g i x)) := by
      refine setIntegral_congr_fun (hVo i).measurableSet fun x hx => ?_
      have h1 : Φ.toH1Function.grad x = (φ i).toH1Function.grad x := by
        rw [hΦ]
        exact sum_indicator_apply_of_mem hdisj (fun j => (φ j).toH1Function.grad) hx
      have h2 : G x = g i x := sum_indicator_apply_of_mem hdisj g hx
      simp only [hF, h1, h2]
    have havg := measure_smul_setAverage (μ := volume) (s := V i) (fun x => (1 / 2 : ℝ) *
      (Sum.elim (p + (φ i).toH1Function.grad x) (q + g i x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ
          Sum.elim (p + (φ i).toH1Function.grad x) (q + g i x))))
      (hUb.subset (hVU i)).measure_lt_top.ne
    rw [← he i, integral_const_mul, smul_eq_mul] at havg
    rw [hFeq]
    linarith only [havg]
  rw [setAverage_eq, integral_const_mul, hsplit, smul_eq_mul] at hle
  simp only [hpiece] at hle
  have hrw : ∑ i, volume.real (V i) / volume.real U *
        (Sum.elim p q ⬝ᵥ (B i *ᵥ Sum.elim p q)) =
      (volume.real U)⁻¹ *
        ∑ i, volume.real (V i) * (Sum.elim p q ⬝ᵥ (B i *ᵥ Sum.elim p q)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrw]
  linarith only [hle]

end IsotropicDrift.Foundations

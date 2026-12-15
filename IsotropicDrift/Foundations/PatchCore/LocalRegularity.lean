/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.Neumann.RoundGradientLp
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Restriction
import IsotropicDrift.Foundations.PatchCore.RoughNeighborhood
import IsotropicDrift.Foundations.RoughGradient.Estimate
import PDEFoundation.Measure.BallVolume

/-!
# Interior regularity of the patch solution

The local (W^{1,2d}) property in Section 11 follows by
applying the library rough-gradient estimate after freezing the continuous
data at each center.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE RoughDrift

variable {d : ℕ}

private theorem patch_memLp_finite_union {ι : Type*} (s : Finset ι) (V : ι → Set (Vec d))
    {P : ℝ≥0∞} {f : Vec d → ℝ} (hV : ∀ i, MeasurableSet (V i))
    (hf : ∀ i ∈ s, MemLp f P (volume.restrict (V i))) :
    MemLp f P (volume.restrict (⋃ i ∈ s, V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      Measure.restrict_empty, memLp_measure_zero]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact Neumann.memLpOn_union (hV a) (MeasurableSet.biUnion s.countable_toSet fun i _ => hV i)
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem patch_memLp_of_local_compact {B K : Set (Vec d)} (hK : IsCompact K) (hKB : K ⊆ B)
    {P : ℝ≥0∞} {f : Vec d → ℝ}
    (hLocal : ∀ x ∈ B, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ MemLp f P (volume.restrict V)) :
    MemLp f P (volume.restrict K) := by
  classical
  choose V hO hmem hF using fun x : K => hLocal x (hKB x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hO
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  exact (patch_memLp_finite_union s V (fun i => (hO i).measurableSet) (fun i _ => hF i)).mono_measure
    (Measure.restrict_mono_set _ hs)

/-- Interior (W^{1,2d}) regularity for the solution in Section 11,
with the cutoff contrast selected before all stage and solution data. -/
theorem patch_dirichlet_local_regular (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (p : ConstructionParams d), Real.sqrt p.K.c0 ≤ c₂ / 8 →
      ∀ (C : ℝ) (n tr : ℕ) (H : Set (Label d)) (D : Hole d), 0 < D.rootRadius →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let B := eBall D.rootCenter (1.8 * D.rootRadius)
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) B F →
      ∀ u : H10Function B,
        MemLp u.toFun ⊤ (volume.restrict B) →
        IsDirichletSolution B (fun x => (gaugedCoeff a ρ h x).transpose) F
          (fun _ => 0) (fun _ => 0) (fun _ => 0) u u.grad →
        IsW1pLocOnWithGrad B (2 * d : ℕ) u u.grad := by
  obtain ⟨c₂, hc₂, hc₂half, hRough⟩ := RoughGradient.exists_rough_gradient d hd
  refine ⟨c₂, hc₂, ?_⟩
  intro p hcontrast C n tr H D hR a ρ Dρ h Dh hp B F hF u huTop hsol
  let A := fun x => (gaugedCoeff a ρ h x).transpose
  have hRp : 0 < 1.8 * D.rootRadius := mul_pos (by norm_num) hR
  have hB : B = euclideanBall D.rootCenter (1.8 * D.rootRadius) :=
    Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hRp).symm
  have hBo : IsOpen B := hB ▸ isOpen_euclideanBall _ _
  let : IsFiniteMeasure (volume.restrict B) :=
    hB ▸ isFiniteMeasure_volumeOn_euclideanBall _ hRp.le
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hF2 : MemVectorL2On B F := fun i => (hF i).mono_exponent hq
  have hρ : ∀ x, 0 < ρ x := hp.2.2.2.2.1
  obtain ⟨μ, M, _, hA⟩ := patch_coeff_transpose_boundedCoercive hp
  have hmA : AEStronglyMeasurable A (volume.restrict B) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable (aestronglyMeasurable_patch_coeff hp)
  have hlocal (x : Vec d) (hx : x ∈ B) :
      ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ VecMemLp (2 * d : ℕ) V u.grad := by
    obtain ⟨s, hs, hsub, k₀, hk₀, hnear⟩ :=
      patch_transpose_rough_neighborhoods hd hR hp hc₂ hc₂half hcontrast x hx
    let W := euclideanBall x s
    let v := u.toH1Function.restrict (isOpen_euclideanBall x s) hsub
    have hWeak := patch_dirichlet_weak_restrict hBo (isOpen_euclideanBall x s)
      hsub hA hF2 u hsol
    have hFw : VecMemLp (2 * d : ℕ) W F := fun i =>
      (hF i).mono_measure (Measure.restrict_mono_set _ hsub)
    have hAw := hmA.mono_measure (Measure.restrict_mono_set _ hsub)
    have h := (hRough x s (ρ x) hs (hρ x) k₀ hk₀ A hAw hnear (fun _ => 0) F
      (fun _ => MemLp.zero) hFw (fun _ => 0) MemLp.zero v).1
    refine ⟨euclideanBall x (s / 2), isOpen_euclideanBall _ _,
      center_mem_euclideanBall x (by positivity), h ?_⟩
    intro φ
    simpa only [Pi.zero_apply, zero_mul, mul_zero, integral_zero, add_zero, zero_sub, vecDot,
      Finset.sum_const_zero] using (hWeak φ).2
  have hcompact (K : Set (Vec d)) (hK : IsCompact K) (hKB : K ⊆ B) :
      VecMemLp (2 * d : ℕ) K u.grad := by
    intro i
    apply patch_memLp_of_local_compact hK hKB
    intro x hx
    obtain ⟨V, hV, hxV, hmem⟩ := hlocal x hx
    exact ⟨V, hV, hxV, hmem i⟩
  refine ⟨?_, u.toH1Function.hasWeakGradient, hcompact⟩
  intro V hV hKV hVB
  have hsub : V ⊆ B := subset_closure.trans hVB
  have hM : volume.restrict V ≤ volume.restrict B := Measure.restrict_mono_set _ hsub
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_of_le _ hM
  let v : W1pFunction V (2 * d : ℕ) :=
    ⟨u.toFun, u.grad, (huTop.mono_measure hM).mono_exponent le_top,
      fun i => (hcompact _ hKV hVB i).mono_measure (Measure.restrict_mono_set _ subset_closure),
      u.toH1Function.hasWeakGradient.restrict hV hsub⟩
  exact ⟨v, ae_of_all _ fun _ => rfl⟩

end IsotropicDrift.Foundations.PatchCore

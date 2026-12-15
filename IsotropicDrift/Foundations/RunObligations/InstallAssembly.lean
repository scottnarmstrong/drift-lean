/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Compactness.LocallyFinite
import PDEFoundation.Sobolev.W1p.Algebra
import PDEFoundation.Sobolev.Ch4.Local
import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace

/-! # Locally finite assembly of zero-extended Sobolev corrections -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ℝ≥0∞} {ι : Type*}

/-- The value of a locally finite sum of scalar Sobolev corrections. -/
@[expose] noncomputable def installSum (v : ι → W1pFunction (univ : Set (Vec d)) p) :
    Vec d → ℝ := fun x => ∑ᶠ j, (v j).toFun x

/-- The gradient assembled from the same corrections. -/
@[expose] noncomputable def installSumGrad (v : ι → W1pFunction (univ : Set (Vec d)) p) :
    Vec d → Vec d := fun x i => ∑ᶠ j, (v j).grad x i

private theorem finsum_apply_eq_sum {E : Type*} [AddCommMonoid E]
    {V : ι → Set (Vec d)} {f : ι → Vec d → E} (hf : ∀ j, support (f j) ⊆ V j)
    {K : Set (Vec d)} (hfin : {j | (V j ∩ K).Nonempty}.Finite) {x : Vec d} (hx : x ∈ K) :
    (∑ᶠ j, f j x) = ∑ j ∈ hfin.toFinset, f j x := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  apply hfin.mem_toFinset.mpr
  exact ⟨x, hf j hj, hx⟩

private theorem support_grad_component {V : ι → Set (Vec d)}
    {v : ι → W1pFunction (univ : Set (Vec d)) p}
    (hD : ∀ j, support (v j).grad ⊆ V j) (i : Fin d) (j : ι) :
    support (fun x => (v j).grad x i) ⊆ V j := by
  intro x hx
  apply hD j
  intro e
  apply hx
  exact congrFun e i

private theorem sum_toFun [Fact (1 ≤ p)] (v : ι → W1pFunction (univ : Set (Vec d)) p)
    (t : Finset ι) (x : Vec d) :
    (∑ j ∈ t, v j).toFun x = ∑ j ∈ t, (v j).toFun x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, W1pFunction.zero_toFun, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, W1pFunction.add_toFun]
    exact congrArg ((v a).toFun x + ·) ih

private theorem sum_grad [Fact (1 ≤ p)] (v : ι → W1pFunction (univ : Set (Vec d)) p)
    (t : Finset ι) (x : Vec d) (i : Fin d) :
    (∑ j ∈ t, v j).grad x i = ∑ j ∈ t, (v j).grad x i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, W1pFunction.zero_grad, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, W1pFunction.add_grad]
    exact congrArg ((v a).grad x i + ·) ih

private theorem installSum_compact_memLp [Fact (1 ≤ p)] {V : ι → Set (Vec d)}
    {v : ι → W1pFunction (univ : Set (Vec d)) p}
    (hV : LocallyFinite V) (hf : ∀ j, support (v j).toFun ⊆ V j)
    (hD : ∀ j, support (v j).grad ⊆ V j) {K : Set (Vec d)} (hK : IsCompact K) :
    MemLp (installSum v) p (volume.restrict K) ∧
      GradMemLpOn K p (installSumGrad v) := by
  classical
  have ht := hV.finite_nonempty_inter_compact hK
  let w := ∑ j ∈ ht.toFinset, v j
  have hle := Measure.restrict_mono_set (volume : Measure (Vec d)) (subset_univ K)
  constructor
  · refine (memLp_congr_ae ?_).mp (w.memLp.mono_measure hle)
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro x hx
    exact (sum_toFun v _ x).trans (finsum_apply_eq_sum hf ht hx).symm
  · intro i
    refine (memLp_congr_ae ?_).mp ((w.gradMemLp i).mono_measure hle)
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro x hx
    exact (sum_grad v _ x i).trans (finsum_apply_eq_sum (support_grad_component hD i) ht hx).symm

/-- Local finiteness passes the weak gradient identity and continuity from the
zero-extended corrections to their sum. Every bounded set sees finitely many
corrections and hence has the same exponent of gradient integrability. -/
theorem installSum_regular [Fact (1 ≤ p)] {V : ι → Set (Vec d)}
    (v : ι → W1pFunction (univ : Set (Vec d)) p)
    (hV : LocallyFinite V) (hc : ∀ j, Continuous (v j).toFun)
    (hf : ∀ j, support (v j).toFun ⊆ V j) (hD : ∀ j, support (v j).grad ⊆ V j) :
    Continuous (installSum v) ∧
      HasWeakGradientOn univ (installSum v) (installSumGrad v) ∧
      ∀ K : Set (Vec d), Bornology.IsBounded K → GradMemLpOn K p (installSumGrad v) := by
  classical
  have hloc (x : Vec d) : ∃ U : Set (Vec d), IsOpen U ∧ x ∈ U ∧
      {j | (V j ∩ U).Nonempty}.Finite := by
    obtain ⟨N, hxN, hN⟩ := hV x
    obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.mp hxN
    exact ⟨U, hU, hxU, hN.subset fun _ hj => hj.mono (inter_subset_inter_right _ hUN)⟩
  refine ⟨continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro x
    obtain ⟨U, hU, hx, ht⟩ := hloc x
    have hs : Continuous (fun y => ∑ j ∈ ht.toFinset, (v j).toFun y) :=
      continuous_finsetSum _ fun j _ => hc j
    apply hs.continuousAt.congr
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (finsum_apply_eq_sum hf ht hy).symm
  · have local_integrable {f : Vec d → ℝ}
        (hm : ∀ K, IsCompact K → MemLp f p (volume.restrict K)) :
        LocallyIntegrableOn f univ volume := by
      refine locallyIntegrableOn_univ.mpr (locallyIntegrable_iff.mpr fun K hK => ?_)
      let : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      exact (hm K hK).integrable Fact.out
    apply Ch4Infra.hasWeakGradientOn_of_local isOpen_univ
      (local_integrable fun K hK => (installSum_compact_memLp hV hf hD hK).1)
      (fun i => local_integrable fun K hK => (installSum_compact_memLp hV hf hD hK).2 i)
    intro x _
    obtain ⟨U, hU, hx, ht⟩ := hloc x
    let w := ∑ j ∈ ht.toFinset, v j
    refine ⟨U, hU, hx, subset_univ _, Gluing.hasWeakGradientOn_congr
      (w.hasWeakGradient.restrict hU (subset_univ _)) ?_ ?_⟩
    · apply ae_restrict_of_forall_mem hU.measurableSet
      intro y hy
      exact (sum_toFun v _ y).trans (finsum_apply_eq_sum hf ht hy).symm
    · apply ae_restrict_of_forall_mem hU.measurableSet
      intro y hy
      funext i
      exact (sum_grad v _ y i).trans (finsum_apply_eq_sum (support_grad_component hD i) ht hy).symm
  · intro K hK i
    have hcK : IsCompact (closure K) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hK.closure
    exact ((installSum_compact_memLp hV hf hD hcK).2 i).mono_measure
      (Measure.restrict_mono_set volume subset_closure)

end IsotropicDrift.Construction

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Product
import PDEFoundation.Sobolev.Trace.Density.Glue

/-!
# Cutoff of local exterior data

The cutoff at Section 8 turns a datum on the padded observation patch into
a globally defined exterior datum. On the smaller observation ball
both the value and gradient are preserved.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE PDE.TraceLane Set MeasureTheory Filter
open scoped ENNReal Topology

/-- A local Sobolev datum can be prolonged through a smooth cutoff, keeping
both the value and the gradient on the region where the cutoff is one. -/
theorem exists_cutoff_exterior_data {d : ℕ} {E V K : Set (Vec d)}
    (hE : IsOpen E) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u : W1pFunction (V ∩ E) p) :
    ∃ v : W1pFunction E p, EqOn v.toFun u.toFun (K ∩ E) ∧ EqOn v.grad u.grad (K ∩ E) := by
  let S := V ∩ E
  have hS : IsOpen S := hV.inter hE
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨χ, hχ, hχc, hχV, hχone⟩ := exists_cutoff_near_compact hK hV hKV
  have hχ' : ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hχone
  let w := u.mulContDiffHasCompactSupport hχ hχc
  let f := S.indicator w.toFun
  let g := S.indicator w.grad
  have hzero (x : Vec d) (_ : x ∈ S) (hx : x ∉ tsupport χ) : w.toFun x = 0 := by
    change (u.mulContDiffHasCompactSupport hχ hχc).toFun x = 0
    rw [W1pFunction.mulContDiffHasCompactSupport_toFun]
    change χ x * u x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hgzero (x : Vec d) (_ : x ∈ S) (hx : x ∉ tsupport χ) : w.grad x = 0 := by
    change (u.mulContDiffHasCompactSupport hχ hχc).grad x = 0
    rw [W1pFunction.mulContDiffHasCompactSupport_grad]
    change χ x • u.grad x + u x • classicalGradient χ x = 0
    have hgrad : classicalGradient χ x = 0 := by
      funext i
      exact fderiv_eq_zero_of_notMem_tsupport hx i
    rw [image_eq_zero_of_notMem_tsupport hx, hgrad, zero_smul, smul_zero, add_zero]
  have hsub : E ⊆ S ∪ (tsupport χ)ᶜ := by
    intro x hx
    by_cases hxt : x ∈ tsupport χ
    · exact Or.inl ⟨hχV hxt, hx⟩
    · exact Or.inr hxt
  have hw := (hasWeakGradientOn_indicator_union_compl hS (isClosed_tsupport χ)
    w.hasWeakGradient hzero hgzero).restrict hE hsub
  have hμ : (volumeOn E).restrict S = volumeOn S := by
    change (volume.restrict E).restrict S = volume.restrict S
    rw [Measure.restrict_restrict hS.measurableSet, inter_eq_left.mpr inter_subset_right]
  have hf : MemLp f p (volumeOn E) := by
    apply (memLp_indicator_iff_restrict hS.measurableSet).2
    rw [hμ]
    exact w.memLp
  have hg (i : Fin d) : MemLp (fun x => g x i) p (volumeOn E) := by
    have heq : (fun x => g x i) = S.indicator (fun x => w.grad x i) := by
      funext x
      change S.indicator w.grad x i = S.indicator (fun x => w.grad x i) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
    rw [heq]
    apply (memLp_indicator_iff_restrict hS.measurableSet).2
    rw [hμ]
    exact w.gradMemLp i
  refine ⟨⟨f, g, hf, hg, hw⟩, ?_, ?_⟩
  · intro x hx
    change S.indicator w.toFun x = _
    rw [indicator_of_mem (show x ∈ S from ⟨hKV hx.1, hx.2⟩)]
    change (u.mulContDiffHasCompactSupport hχ hχc).toFun x = _
    rw [W1pFunction.mulContDiffHasCompactSupport_toFun]
    change χ x * u x = u x
    rw [(hχ' x hx.1).eq_of_nhds, one_mul]
  · intro x hx
    change S.indicator w.grad x = _
    rw [indicator_of_mem (show x ∈ S from ⟨hKV hx.1, hx.2⟩)]
    change (u.mulContDiffHasCompactSupport hχ hχc).grad x = _
    rw [W1pFunction.mulContDiffHasCompactSupport_grad]
    change χ x • u.grad x + u x • classicalGradient χ x = _
    have hgrad : classicalGradient χ x = 0 := by
      have hd := (hχ' x hx.1).fderiv_eq (𝕜 := ℝ)
      funext i
      simp only [classicalGradient, hd, fderiv_fun_const, zero_apply, Pi.zero_apply]
    rw [(hχ' x hx.1).eq_of_nhds, hgrad, one_smul, smul_zero, add_zero]

end IsotropicDrift.Foundations.ExtensionCore

end

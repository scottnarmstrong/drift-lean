/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.HoleFill
public import IsotropicDrift.Foundations.Truncation.LogComposition
import IsotropicDrift.Foundations.Truncation.CompositionTrace
import PDEFoundation.Sobolev.Ch4.H10

/-!
# Admissibility of the logarithmic tests

A Lipschitz scalar map which is flat on the enlarged hole bands and zero
on the enlarged outer band gives a zero-trace Sobolev test after filling
the holes. This works for each of the two outer boundary conditions.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

/-- Transfer a scalar test through the logarithm, the two outer boundary
conditions and the compact hole collars. -/
theorem exists_filled_log_test {d m : ℕ} {U : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hH : ∀ j, IsCompact (H j))
    (hHU : ∀ j, H j ⊆ U) (hdisj : Pairwise fun i j => Disjoint (H i) (H j))
    (h : H1Function U) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hcont : ContinuousOn h.toFun U) (a b : Option (Fin m) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hHole : ∀ j x, x ∈ frontier (H j) →
      clampedLog α (h x) ∈ Icc (a (some j)) (b (some j)))
    (hOuter :
      (ContinuousOn h.toFun (closure U) ∧ ∀ x ∈ frontier U,
        clampedLog α (h x) ∈ Icc (a none) (b none)) ∨
      (MemH10 U (fun x => h x - 1) ∧ (0 : ℝ) ∈ Icc (a none) (b none)))
    (u : H1Function U) {G : ℝ → ℝ} {B : ℝ≥0} (hG : LipschitzWith B G)
    (hu : u.toFun = G ∘ clampedLog α ∘ h.toFun)
    (hflat : ∀ j, EqOn G (fun _ => G (a (some j)))
      (Icc (a (some j) - ε) (b (some j) + ε)))
    (hG0 : EqOn G 0 (Icc (a none - ε) (b none + ε))) :
    ∃ w : H10Function U, IsConstantNearHoles U H w.toFun ∧
      EqOn w.toFun u.toFun (exterior U H) ∧
      w.grad =ᵐ[volume.restrict U] (exterior U H).indicator u.grad := by
  have hUo := hU.isOpen
  have hUB := hU.isBoundedDomain.isBounded
  have hfin : volume U ≠ ∞ := hUB.measure_lt_top.ne
  let l := clampedLog α ∘ h.toFun
  have hL := (lipschitzWith_clampedLog hα).continuous
  have hex : ∃ v : H10Function U, EqOn v.toFun u.toFun U ∧ v.grad = u.grad := by
    rcases hOuter with ⟨hC, hboundary⟩ | ⟨htrace, hzeroBand⟩
    · let K := closure U ∩ l ⁻¹' (Ioo (a none - ε) (b none + ε))ᶜ
      have hLc : ContinuousOn l (closure U) := hL.comp_continuousOn hC
      have hKc : IsClosed K :=
        hLc.preimage_isClosed_of_isClosed isClosed_closure isOpen_Ioo.isClosed_compl
      have hK : IsCompact K := hUB.isCompact_closure.of_isClosed_subset hKc inter_subset_left
      have hKU : K ⊆ U := by
        intro x hx
        by_contra hn
        have hxf : x ∈ frontier U := by
          rw [hUo.frontier_eq]
          exact ⟨hx.1, hn⟩
        have hb : l x ∈ Icc (a none) (b none) := hboundary x hxf
        exact hx.2 ⟨by linarith only [hb.1, hε], by linarith only [hb.2, hε]⟩
      apply exists_h10_of_compact_inside hUo hK hKU u
      intro x hx
      have hx' : l x ∈ Ioo (a none - ε) (b none + ε) := by
        by_contra hn
        exact hx.2 ⟨subset_closure hx.1, hn⟩
      rw [hu]
      exact hG0 (Ioo_subset_Icc_self hx')
    · have hband : (0 : ℝ) ∈ Icc (a none - ε) (b none + ε) :=
        ⟨by linarith only [hzeroBand.1, hε], by linarith only [hzeroBand.2, hε]⟩
      have hG1 : (G ∘ clampedLog α) 1 = 0 := by
        change G (Real.log (max 1 α)) = 0
        rw [max_eq_left hα1.le, Real.log_one]
        exact hG0 hband
      obtain ⟨v, hv, -⟩ := exists_h10_comp_of_trace_one hUo hfin h htrace
        (hG.comp (lipschitzWith_clampedLog hα)) hG1
      have he : v.toFun = u.toFun := by
        rw [hv, hu]
        rfl
      let w := ofMemH10 hUo u ⟨v, he⟩
      exact ⟨w, fun _ _ => rfl, rfl⟩
  obtain ⟨v, hv, hvg⟩ := hex
  have hLv : ContinuousOn l U := hL.comp_continuousOn hcont
  have hcollar (j : Fin m) : ∃ V : Set (Vec d), IsOpen V ∧ frontier (H j) ⊆ V ∧
      EqOn v.toFun (fun _ => G (a (some j))) V := by
    let V := U ∩ l ⁻¹' (Ioo (a (some j) - ε) (b (some j) + ε))
    refine ⟨V, hLv.isOpen_inter_preimage hUo isOpen_Ioo, ?_, ?_⟩
    · intro x hx
      have hxU := hHU j (by simpa only [(hH j).isClosed.closure_eq] using frontier_subset_closure hx)
      have hx' : l x ∈ Icc (a (some j)) (b (some j)) := hHole j x hx
      exact ⟨hxU, by constructor <;> linarith only [hx'.1, hx'.2, hε]⟩
    · intro x hx
      rw [hv hx.1, hu]
      exact hflat j (Ioo_subset_Icc_self hx.2)
  obtain ⟨w, hnear, hval, hgrad⟩ := exists_filled_test hU hH hHU hdisj v
    (fun j => G (a (some j))) hcollar
  refine ⟨w, hnear, hval.trans (hv.mono sdiff_subset), ?_⟩
  rwa [hvg] at hgrad

end IsotropicDrift.Foundations.Truncation

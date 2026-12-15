/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The linear space of supported input pairs for removal -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE DeRham

variable {d : ℕ}

/-- Compactly supported data with exponent at least two are energy data. -/
theorem memL2On_univ_of_support_subset {E : Set (Vec d)} (hE : IsCompact E)
    {a : ℝ≥0∞} (ha : 2 ≤ a) {f : Vec d → ℝ} (hf : MemLp f a volume)
    (hS : Function.support f ⊆ E) : MemL2On univ f := by
  have hm : MemLp f 2 volume :=
    hf.mono_exponent_of_measure_support_ne_top
      (fun x hx => Function.notMem_support.mp (fun hn => hx (hS hn))) hE.measure_lt_top.ne ha
  simpa only [MemL2On, MemLpOn, volumeOn, Measure.restrict_univ] using hm

/-- Energy membership for every coordinate of the supported seed. -/
theorem gradMemL2On_univ_of_support_subset {E : Set (Vec d)} (hE : IsCompact E)
    {a : ℝ≥0∞} (ha : 2 ≤ a) {G : Vec d → Vec d} (hG : GradMemLpOn univ a G)
    (hS : Function.support G ⊆ E) : GradMemLpOn univ 2 G := by
  intro i
  have hi : MemLp (fun x => G x i) a volume := by
    simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hG i
  apply memL2On_univ_of_support_subset hE ha hi
  intro x hx
  apply hS
  intro hGx
  exact hx (congrFun hGx i)

private theorem has_divergence_add {f g : Vec d → ℝ} {G J : Vec d → Vec d}
    (hf : MemL2On univ f) (hg : MemL2On univ g)
    (hG : GradMemLpOn univ 2 G) (hJ : GradMemLpOn univ 2 J)
    (hDG : has_divergence G (-f)) (hDJ : has_divergence J (-g)) :
    has_divergence (G + J) (-(f + g)) := by
  intro φ
  have hGi := integrableOn_vecDot_weakTestFunction_grad hG φ
  have hJi := integrableOn_vecDot_weakTestFunction_grad hJ φ
  have hfi := integrableOn_mul_weakTestFunction hf φ
  have hgi := integrableOn_mul_weakTestFunction hg φ
  simp only [IntegrableOn, Measure.restrict_univ] at hGi hJi hfi hgi
  change Integrable (fun x => ∑ i, G x i * φ.partialDeriv i x) at hGi
  change Integrable (fun x => ∑ i, J x i * φ.partialDeriv i x) at hJi
  simp only [Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, Finset.sum_add_distrib,
    integral_add hGi hJi, integral_add hfi hgi, integral_neg, neg_neg]
  have h1 := hDG φ
  have h2 := hDJ φ
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] at h1 h2
  rw [h1, h2]

private theorem has_divergence_smul {f : Vec d → ℝ} {G : Vec d → Vec d}
    (hD : has_divergence G (-f)) (c : ℝ) :
    has_divergence (c • G) (-(c • f)) := by
  intro φ
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    neg_mul, integral_neg, neg_neg, integral_const_mul]
  have h := hD φ
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] at h
  rw [h]

/-- The admissible pairs of Section 8, as a linear space
of supported representatives. The seed current may vanish on a smaller
obstacle than the scalar datum, since it has only cleared the oldest balls. -/
@[expose] def removalInput (s t : ℝ≥0∞) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (S₀ K Kold : Set (Vec d)) (hS₀ : IsCompact S₀) :
    Submodule ℝ ((Vec d → ℝ) × (Vec d → Vec d)) where
  carrier := {F | MemLp F.1 s volume ∧ GradMemLpOn univ t F.2 ∧
    Function.support F.1 ⊆ S₀ \ K ∧ Function.support F.2 ⊆ S₀ \ Kold ∧
    has_divergence F.2 (-F.1)}
  zero_mem' := by
    refine ⟨MemLp.zero, fun _ => MemLp.zero, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro φ
      simp
  add_mem' {F G} hF hG := by
    obtain ⟨hFv, hFJ, hFs, hFJs, hFD⟩ := hF
    obtain ⟨hGv, hGJ, hGs, hGJs, hGD⟩ := hG
    refine ⟨hFv.add hGv, fun i => (hFJ i).add (hGJ i), ?_, ?_, ?_⟩
    · intro x hx
      by_contra hn
      apply hx
      have hf : F.1 x = 0 := Function.notMem_support.mp (fun h => hn (hFs h))
      have hg : G.1 x = 0 := Function.notMem_support.mp (fun h => hn (hGs h))
      change F.1 x + G.1 x = 0
      rw [hf, hg, add_zero]
    · intro x hx
      by_contra hn
      apply hx
      have hf : F.2 x = 0 := Function.notMem_support.mp (fun h => hn (hFJs h))
      have hg : G.2 x = 0 := Function.notMem_support.mp (fun h => hn (hGJs h))
      change F.2 x + G.2 x = 0
      rw [hf, hg, add_zero]
    · exact has_divergence_add
        (memL2On_univ_of_support_subset hS₀ hs hFv (hFs.trans sdiff_subset))
        (memL2On_univ_of_support_subset hS₀ hs hGv (hGs.trans sdiff_subset))
        (gradMemL2On_univ_of_support_subset hS₀ ht hFJ (hFJs.trans sdiff_subset))
        (gradMemL2On_univ_of_support_subset hS₀ ht hGJ (hGJs.trans sdiff_subset)) hFD hGD
  smul_mem' c F hF := by
    obtain ⟨hFv, hFJ, hFs, hFJs, hFD⟩ := hF
    refine ⟨hFv.const_smul c, fun i => (hFJ i).const_smul c, ?_, ?_, has_divergence_smul hFD c⟩
    · intro x hx
      apply hFs
      intro h
      exact hx (show c • F.1 x = 0 by rw [h, smul_zero])
    · intro x hx
      apply hFJs
      intro h
      exact hx (show c • F.2 x = 0 by rw [h, smul_zero])

end IsotropicDrift.Foundations.Clearing

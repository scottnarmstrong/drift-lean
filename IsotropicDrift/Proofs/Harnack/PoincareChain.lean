/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chaining first-moment estimates on a finite cover

Overlap volume controls the difference of the two centering constants.
Simple paths give the uniform length bound used at Section 9.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem abs_sub_le_of_walk {ι : Type*} {g : SimpleGraph ι} (m : ι → ℝ)
    {D : ℝ} (hD : ∀ i j, g.Adj i j → |m i - m j| ≤ D) {i j : ι} (p : g.Walk i j) :
    |m i - m j| ≤ p.length * D := by
  induction p with
  | nil => simp only [sub_self, abs_zero, SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | @cons i j k hij p ih =>
    calc
      _ ≤ |m i - m j| + |m j - m k| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (m i - m j) (m j - m k)
      _ ≤ D + p.length * D := add_le_add (hD i j hij) ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- A symmetric graph of overlapping sets of uniformly positive volume
gives a single center in a first-moment bound on their union. -/
theorem harnack_chain_first_moments {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (t : Finset ι) (r : ι → ι → Prop) (hsymm : ∀ i j, r i j → r j i)
    (hconn : ∀ a ∈ t, ∀ b ∈ t,
      Relation.ReflTransGen (fun a b => a ∈ t ∧ b ∈ t ∧ r a b) a b)
    {G A : Set X} (B : ι → Set X) (hG : μ G ≠ ∞)
    (hB : ∀ i ∈ t, MeasurableSet (B i) ∧ B i ⊆ G) (hA : A ⊆ ⋃ i ∈ t, B i)
    (f : X → ℝ) (hf : IntegrableOn f G μ) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hOverlap : ∀ i ∈ t, ∀ j ∈ t, r i j → L ≤ μ.real (B i ∩ B j))
    (hlocal : ∀ i ∈ t, ∃ m : ℝ, (∫ x in B i, |f x - m| ∂μ) ≤ D) :
    ∃ m : ℝ, (∫ x in A, |f x - m| ∂μ) ≤ (t.card : ℝ) *
      (D + μ.real G * ((t.card : ℝ) * (2 * D / L))) := by
  classical
  by_cases ht : t.Nonempty
  · let g : SimpleGraph t :=
      { Adj := fun i j => i ≠ j ∧ r i j
        symm := ⟨fun {i j} h => ⟨h.1.symm, hsymm i j h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hreach {a b : ι} (h : Relation.ReflTransGen (fun a b => a ∈ t ∧ b ∈ t ∧ r a b) a b) :
        ∀ ha : a ∈ t, ∀ hb : b ∈ t, g.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      induction h with
      | refl => exact fun _ _ => SimpleGraph.Reachable.rfl
      | @tail b c _ hbc ih =>
        intro ha hc
        refine (ih ha hbc.1).trans ?_
        by_cases he : b = c
        · subst c
          exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable (G := g)
            (show g.Adj ⟨b, hbc.1⟩ ⟨c, hc⟩ from ⟨fun e => he (congrArg Subtype.val e), hbc.2.2⟩)
    let B' (i : t) := B i
    choose m hm using (fun i : t => hlocal i i.property)
    have hfi (i : t) (a : ℝ) : IntegrableOn (fun x => |f x - a|) (B' i) μ := by
      have hh := hf.sub (integrableOn_const (C := a) hG)
      change Integrable _ (μ.restrict (B i))
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (hh.norm.mono_measure (Measure.restrict_mono_set _ (hB i i.property).2))
    have hmono (i : t) {C : Set X} (hC : C ⊆ B' i) (a : ℝ) :
        (∫ x in C, |f x - a| ∂μ) ≤ ∫ x in B' i, |f x - a| ∂μ :=
      setIntegral_mono_set (hfi i a) (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hC)
    have hedge (i j : t) (hij : g.Adj i j) : |m i - m j| ≤ 2 * D / L := by
      let S := B' i ∩ B' j
      have hs : MeasurableSet S := (hB i i.property).1.inter (hB j j.property).1
      have hSf : μ S < ∞ :=
        (measure_mono (inter_subset_left.trans (hB i i.property).2)).trans_lt hG.lt_top
      have hfi' := (hfi i (m i)).mono_set (inter_subset_left : S ⊆ B' i)
      have hfj' := (hfi j (m j)).mono_set (inter_subset_right : S ⊆ B' j)
      have htri : (∫ _ in S, |m i - m j| ∂μ) ≤
          ∫ x in S, |f x - m i| + |f x - m j| ∂μ := by
        apply setIntegral_mono_on (integrableOn_const hSf.ne) (hfi'.add hfj') hs
        intro x _
        rw [show m i - m j = (m i - f x) + (f x - m j) by ring]
        change _ ≤ |f x - m i| + |f x - m j|
        exact (abs_add_le ..).trans_eq (by rw [abs_sub_comm (m i) (f x)])
      rw [setIntegral_const, smul_eq_mul, integral_add hfi' hfj'] at htri
      have hsum := add_le_add ((hmono i (C := S) inter_subset_left _).trans (hm i))
        ((hmono j (C := S) inter_subset_right _).trans (hm j))
      apply (le_div_iff₀ hL).mpr
      calc
        _ = L * |m i - m j| := mul_comm _ _
        _ ≤ μ.real S * |m i - m j| :=
          mul_le_mul_of_nonneg_right (hOverlap i i.property j j.property hij.2) (abs_nonneg _)
        _ ≤ 2 * D := (htri.trans hsum).trans_eq (two_mul _).symm
    obtain ⟨i₀, hi₀⟩ := ht
    let j₀ : t := ⟨i₀, hi₀⟩
    refine ⟨m j₀, ?_⟩
    have hchain (i : t) : |m i - m j₀| ≤ (t.card : ℝ) * (2 * D / L) := by
      obtain ⟨p, hp⟩ := (hreach (hconn i i.property j₀ j₀.property) i.property j₀.property).exists_isPath
      have hlen : (p.length : ℝ) ≤ t.card := by
        have h := hp.length_lt
        rw [Fintype.card_coe] at h
        exact_mod_cast h.le
      exact (abs_sub_le_of_walk m hedge p).trans
        (mul_le_mul_of_nonneg_right hlen (div_nonneg (mul_nonneg (by norm_num) hD) hL.le))
    have hj (i : t) : (∫ x in B' i, |f x - m j₀| ∂μ) ≤
        D + μ.real G * ((t.card : ℝ) * (2 * D / L)) := by
      have hμ : μ (B' i) < ∞ := (measure_mono (hB i i.property).2).trans_lt hG.lt_top
      have hh : (∫ x in B' i, |f x - m j₀| ∂μ) ≤
          ∫ x in B' i, |f x - m i| + |m i - m j₀| ∂μ := by
        apply setIntegral_mono_on (hfi i _) ((hfi i _).add (integrableOn_const hμ.ne)) (hB i i.property).1
        intro x _
        change _ ≤ |f x - m i| + |m i - m j₀|
        simpa only [sub_add_sub_cancel] using abs_add_le (f x - m i) (m i - m j₀)
      rw [integral_add (hfi i _) (integrableOn_const hμ.ne), setIntegral_const, smul_eq_mul] at hh
      exact hh.trans (add_le_add (hm i) (mul_le_mul
        (ENNReal.toReal_mono hG (measure_mono (hB i i.property).2)) (hchain i) (abs_nonneg _)
        ENNReal.toReal_nonneg))
    let F (x : X) := |f x - m j₀|
    have hFG : IntegrableOn F G μ := by
      change Integrable F (μ.restrict G)
      simpa only [F, Pi.sub_apply, Real.norm_eq_abs] using
        (hf.sub (integrableOn_const (C := m j₀) hG)).norm
    have hsum :
        (∫ x in A, F x ∂μ) ≤ ∑ i : t, ∫ x in B' i, F x ∂μ := by
      have hBint (i : t) : Integrable ((B' i).indicator F) (μ.restrict G) :=
        (integrable_indicator_iff (hB i i.property).1).mpr
          (by
            change Integrable F ((μ.restrict G).restrict (B i))
            rw [Measure.restrict_restrict_of_subset (hB i i.property).2]
            exact hfi i _)
      have hAg' : A ⊆ ⋃ i : t, B' i := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hA hx)
        exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
      have hBo : MeasurableSet (⋃ i : t, B' i) := MeasurableSet.iUnion fun i => (hB i i.property).1
      have hBg : (⋃ i : t, B' i) ⊆ G := iUnion_subset fun i => (hB i i.property).2
      have hm' : (∫ x in A, F x ∂μ) ≤ ∫ x in ⋃ i : t, B' i, F x ∂μ :=
        setIntegral_mono_set (hFG.mono_set hBg)
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hAg')
      refine hm'.trans ?_
      rw [← Measure.restrict_restrict_of_subset hBg, ← integral_indicator hBo]
      have hpt (x : X) : (⋃ i : t, B' i).indicator F x ≤ ∑ i : t, (B' i).indicator F x := by
        by_cases hx : x ∈ ⋃ i : t, B' i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          rw [indicator_of_mem hx, ← indicator_of_mem hi (f := F)]
          exact Finset.single_le_sum (f := fun i : t => (B' i).indicator F x)
            (fun _ _ => indicator_nonneg (fun _ _ => abs_nonneg _) _) (Finset.mem_univ i)
        · rw [indicator_of_notMem hx]
          exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => abs_nonneg _) _
      have hint : Integrable ((⋃ i : t, B' i).indicator F) (μ.restrict G) :=
        (integrable_indicator_iff hBo).mpr ((show Integrable F (μ.restrict G) from hFG).mono_measure Measure.restrict_le_self)
      have hh := integral_mono hint (integrable_finsetSum _ (fun i _ => hBint i)) hpt
      rw [integral_finsetSum _ (fun i _ => hBint i)] at hh
      refine hh.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [integral_indicator (hB i i.property).1, Measure.restrict_restrict_of_subset (hB i i.property).2]
    exact hsum.trans ((Finset.sum_le_sum fun i _ => hj i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]))
  · have he := Finset.not_nonempty_iff_eq_empty.mp ht
    have ha : A = ∅ := by simpa only [he, Finset.notMem_empty, iUnion_false, iUnion_empty,
      subset_empty_iff] using hA
    exact ⟨0, by simp only [ha, setIntegral_empty, he, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl]⟩

end IsotropicDrift.Construction

end

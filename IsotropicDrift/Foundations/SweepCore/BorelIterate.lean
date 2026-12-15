/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentSweep
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SweepCore.BorelOneBall
import IsotropicDrift.Foundations.SweepCore.BorelOpenGeometry
import IsotropicDrift.Foundations.SweepCore.BorelLabels
import IsotropicDrift.Foundations.SweepCore.LocalResponse
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Joint measurability of the generation sweep

At Section 8 the configurations are split into countably many Borel
pieces on which the swept balls are fixed. Here this is done by a
measurable enumeration of the labels, so that every generation step is
a locally finite sum of jointly Borel one-ball terms.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d n : ℕ}

/-- Along a measurable enumeration without repetitions, the sum over a
finite set of labels is the sum over the selected indices. -/
private theorem finsum_enumeration {M ι L : Type*} [AddCommMonoid M] (B : ι → L) (S : Set L)
    (K : Set ι) (hinj : InjOn B K) (himg : B '' K = S) (g : L → M) (h : ι → M)
    [DecidablePred (· ∈ K)] (hh : ∀ k, h k = if k ∈ K then g (B k) else 0) :
    (∑ᶠ k, h k) = ∑ᶠ β : S, g β.1 := by
  have h₁ : (∑ᶠ k, h k) = ∑ᶠ k ∈ K, g (B k) := by
    refine finsum_congr fun k => ?_
    rw [hh k, finsum_eq_if]
  rw [h₁, finsum_set_coe_eq_finsum_mem S, ← himg, finsum_mem_image hinj]

/-- The generation sweep of Section 8 is jointly measurable in the data
and the point: the current up to a null set for each datum, and the skew
potential everywhere. The only information used on the active union is
that containment of a swept ball in it is a Borel test. -/
theorem exists_joint_sweepIterate (hd : 0 < d) {Us : A → Set (Label d)}
    (hUs : Measurable[inferInstance, ballsSigma] Us) (hU : ∀ a, IsHierarchy (n + 1) (Us a))
    {VA : A → Set (Vec d)} (hBound : ∀ a, Bornology.IsBounded (VA a))
    (hsel : ∀ (β : A → Label d) (T : Set A), MeasurableSet T →
      Measurable (fun a => (β a).center) → Measurable (fun a => (β a).radius) →
      (∀ a ∈ T, β a ∈ Us a) →
        MeasurableSet {a | a ∈ T ∧ eBall (β a).center (β a).radius ⊆ VA a})
    {F : A × Vec d → Vec d} (hF : Measurable F) (m : ℕ) :
    ∃ H : A × Vec d → Vec d, Measurable H ∧
      (∀ a, (fun x => H (a, x)) =ᵐ[volume]
        (sweepIterate n (Us a) (VA a) univ (fun x => F (a, x)) m).1) ∧
      ∀ i j, Measurable (fun q : A × Vec d =>
        (sweepIterate n (Us q.1) (VA q.1) univ (fun x => F (q.1, x)) m).2 q.2 i j) := by
  classical
  have hFin (a : A) (D : Set (Vec d)) (hD : Bornology.IsBounded D) :
      {β ∈ Us a | β.center ∈ D}.Finite := (hU a).2 D hD
  obtain ⟨B, valid, hB, hvalid, hs, hinj⟩ := exists_measurable_label_enumeration Us hUs hFin
  have hmem (a : A) (k : ℕ × ℕ) (hk : a ∈ valid k) : B k a ∈ Us a := by
    rw [hs a]
    exact ⟨k, hk, rfl⟩
  have hc (k : ℕ × ℕ) : Measurable fun a => (B k a).center := measurable_label_center.comp (hB k)
  have hr (k : ℕ × ℕ) : Measurable fun a => (B k a).radius := measurable_label_radius.comp (hB k)
  have hg (k : ℕ × ℕ) : Measurable fun a => (B k a).generation :=
    measurable_label_generation.comp (hB k)
  induction m with
  | zero =>
    refine ⟨0, measurable_const, fun a => Filter.EventuallyEq.rfl, fun i j => ?_⟩
    exact measurable_const
  | succ m ih =>
    obtain ⟨H, hH, hHe, hQ⟩ := ih
    let j := 8 + (m + 1)
    let G : A × Vec d → Vec d := fun q => F q - H q
    have hG : Measurable G := hF.sub hH
    let S (a : A) := higherUnion (nominalList (Us a)) j
    have hSeq (a : A) : S a = ballsSet {β ∈ Us a | j < β.generation} :=
      higherUnion_nominalList (Us a) j
    have hSo (a : A) : IsOpen (S a) := by
      rw [hSeq]
      exact isOpen_iUnion fun β => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    have hSm : MeasurableSet {q : A × Vec d | q.2 ∈ S q.1} := by
      have he : {q : A × Vec d | q.2 ∈ S q.1} = ⋃ k,
          (Prod.fst ⁻¹' valid k ∩ Prod.fst ⁻¹' {a | j < (B k a).generation}) ∩
            {q : A × Vec d | q.2 ∈ eBall (B k q.1).center (B k q.1).radius} := by
        ext q
        change q.2 ∈ S q.1 ↔ _
        rw [hSeq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨β, hβ⟩ := mem_iUnion.mp h
          obtain ⟨hβ, hx⟩ := mem_iUnion.mp hβ
          have h' := hβ.1
          rw [hs q.1] at h'
          obtain ⟨k, hk, rfl⟩ := h'
          exact ⟨k, ⟨hk, hβ.2⟩, hx⟩
        · rintro ⟨k, ⟨hk, hgen⟩, hx⟩
          exact mem_iUnion.mpr ⟨B k q.1, mem_iUnion.mpr ⟨⟨hmem q.1 k hk, hgen⟩, hx⟩⟩
      rw [he]
      refine MeasurableSet.iUnion fun k => MeasurableSet.inter (MeasurableSet.inter
        ((hvalid k).preimage measurable_fst) ?_) (measurableSet_eBall_family (hc k) (hr k))
      exact ((hg k) (MeasurableSet.of_discrete (s := Set.Ioi j))).preimage measurable_fst
    let T (k : ℕ × ℕ) : Set A := {a | a ∈ valid k ∩ {a | (B k a).generation = j} ∧
      eBall (B k a).center (B k a).radius ⊆ VA a}
    have hT (k : ℕ × ℕ) : MeasurableSet (T k) :=
      hsel (B k) _ ((hvalid k).inter (hg k (measurableSet_singleton j))) (hc k) (hr k)
        (fun a ha => hmem a k ha.1)
    have hlab (k : ℕ × ℕ) := exists_joint_sweepLabelCurrent n (hc k) (hr k) (hg k) hSo hSm hG
    choose L hL hLe using hlab
    have hfinT (a : A) : {k | a ∈ T k}.Finite := by
      have h : {β ∈ Us a | eBall β.center β.radius ⊆ VA a}.Finite :=
        finite_sweep_labels (hU a) (hBound a)
      refine Set.Finite.of_finite_image (f := fun k => B k a) (h.subset ?_) ?_
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨hmem a k hk.1.1, hk.2⟩
      · intro k hk l hl hkl
        exact hinj a k l hk.1.1 hl.1.1 hkl
    have himg (a : A) :
        (fun k => B k a) '' {k | a ∈ T k} = sweepStageLabels n j (Us a) (VA a) univ := by
      ext β
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨hmem a k hk.1.1, hk.1.2, hk.2, subset_univ _⟩
      · intro hβ
        have h' := hβ.1
        rw [hs a] at h'
        obtain ⟨k, hk, rfl⟩ := h'
        exact ⟨k, ⟨⟨hk, hβ.2.1⟩, hβ.2.2.1⟩, rfl⟩
    have hinjT (a : A) : InjOn (fun k => B k a) {k | a ∈ T k} :=
      fun k hk l hl h => hinj a k l hk.1.1 hl.1.1 h
    -- agreement of the one-ball terms with the ones of the exact incoming current
    let E (a : A) : Vec d → Vec d := fun x =>
      F (a, x) - (sweepIterate n (Us a) (VA a) univ (fun x => F (a, x)) m).1 x
    have hGE (a : A) : (fun x => G (a, x)) =ᵐ[volume] E a := by
      filter_upwards [hHe a] with x hx
      change F (a, x) - H (a, x) = F (a, x) - _
      rw [hx]
    have hcongr (a : A) (k : ℕ × ℕ) (hk : a ∈ T k) :
        (sweepLabelCurrent n (B k a) (S a) (fun x => G (a, x)) =ᵐ[volume]
            sweepLabelCurrent n (B k a) (S a) (E a)) ∧
          sweepLabelPotential n (B k a) (S a) (fun x => G (a, x)) =
            sweepLabelPotential n (B k a) (S a) (E a) := by
      have hb : 0 < (B k a).radius := ((hU a).1 _ (hmem a k hk.1.1)).1
      obtain ⟨hμ, _, hgap⟩ := sweepBall_gap (n := n) hd (B k a) hb
      have hR : (B k a).radius < sweepRadius n (B k a) :=
        sub_pos.mp ((div_pos (mul_pos hμ hb) (by norm_num : (0 : ℝ) < 4)).trans_le hgap)
      exact sweepLabel_congr (B k a) hb hR rfl (ae_restrict_of_ae (hGE a))
    -- the stage current
    let h (i : Fin d) (k : ℕ × ℕ) (q : A × Vec d) : ℝ := if q.1 ∈ T k then L k q i else 0
    have hhm (i : Fin d) (k : ℕ × ℕ) : Measurable (h i k) :=
      Measurable.ite ((hT k).preimage measurable_fst) ((measurable_pi_apply i).comp (hL k))
        measurable_const
    let N : A × Vec d → Vec d := fun q i => ∑ᶠ k, h i k q
    have hN : Measurable N := by
      refine measurable_pi_iff.mpr fun i => measurable_finsum_countable (hhm i) fun q => ?_
      refine (hfinT q.1).subset fun k hk => ?_
      by_contra hk'
      exact hk (ite_eq_right hk')
    have hNe (a : A) : (fun x => N (a, x)) =ᵐ[volume]
        sweepStageCurrent n j (Us a) (VA a) univ (E a) := by
      have hae : ∀ᵐ x ∂volume, ∀ k, a ∈ T k →
          L k (a, x) = sweepLabelCurrent n (B k a) (S a) (E a) x := by
        refine ae_all_iff.mpr fun k => ?_
        by_cases hk : a ∈ T k
        · filter_upwards [hLe k a, (hcongr a k hk).1] with x h₁ h₂ _
          exact h₁.trans h₂
        · exact Filter.Eventually.of_forall fun _ h => absurd h hk
      filter_upwards [hae] with x hx
      funext i
      have hfin : (sweepStageLabels n j (Us a) (VA a) univ).Finite :=
        himg a ▸ (hfinT a).image _
      have heval : sweepStageCurrent n j (Us a) (VA a) univ (E a) x i =
          ∑ᶠ β : sweepStageLabels n j (Us a) (VA a) univ,
            sweepLabelCurrent n β.1 (S a) (E a) x i := by
        let : Fintype (sweepStageLabels n j (Us a) (VA a) univ) := hfin.fintype
        unfold sweepStageCurrent
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_apply]
      rw [heval]
      refine finsum_enumeration (fun k => B k a) _ {k | a ∈ T k} (hinjT a) (himg a)
        (fun β => sweepLabelCurrent n β (S a) (E a) x i) (fun k => h i k (a, x)) fun k => ?_
      change (if a ∈ T k then L k (a, x) i else 0) = _
      by_cases hk : a ∈ T k
      · rw [ite_eq_left hk, ite_eq_left (show k ∈ {k | a ∈ T k} from hk), hx k hk]
      · rw [ite_eq_right hk, ite_eq_right (show k ∉ {k | a ∈ T k} from hk)]
    refine ⟨H + N, hH.add hN, fun a => ?_, fun i l => ?_⟩
    · filter_upwards [hHe a, hNe a] with x h₁ h₂
      change H (a, x) + N (a, x) =
        (sweepIterate n (Us a) (VA a) univ (fun x => F (a, x)) m).1 x +
          sweepStageCurrent n j (Us a) (VA a) univ (E a) x
      rw [h₁, h₂]
    -- the stage potential
    let p (k : ℕ × ℕ) (q : A × Vec d) : ℝ := if q.1 ∈ T k then
      sweepLabelPotential n (B k q.1) (S q.1) (fun x => G (q.1, x)) q.2 i l else 0
    have hpm (k : ℕ × ℕ) : Measurable (p k) :=
      Measurable.ite ((hT k).preimage measurable_fst)
        (measurable_sweepLabelPotential_family n (hc k) (hr k) (hg k) S
          (fun a x => G (a, x)) (hL k) (hLe k) i l) measurable_const
    have hP : Measurable (fun q => ∑ᶠ k, p k q) := by
      refine measurable_finsum_countable hpm fun q => ?_
      refine (hfinT q.1).subset fun k hk => ?_
      by_contra hk'
      exact hk (ite_eq_right hk')
    have hPe (q : A × Vec d) :
        sweepStagePotential n j (Us q.1) (VA q.1) univ (E q.1) q.2 i l = ∑ᶠ k, p k q := by
      have hfin : (sweepStageLabels n j (Us q.1) (VA q.1) univ).Finite :=
        himg q.1 ▸ (hfinT q.1).image _
      have heval : sweepStagePotential n j (Us q.1) (VA q.1) univ (E q.1) q.2 i l =
          ∑ᶠ β : sweepStageLabels n j (Us q.1) (VA q.1) univ,
            sweepLabelPotential n β.1 (S q.1) (E q.1) q.2 i l := by
        let : Fintype (sweepStageLabels n j (Us q.1) (VA q.1) univ) := hfin.fintype
        unfold sweepStagePotential
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Matrix.sum_apply]
      rw [heval]
      symm
      refine finsum_enumeration (fun k => B k q.1) _ {k | q.1 ∈ T k} (hinjT q.1) (himg q.1)
        (fun β => sweepLabelPotential n β (S q.1) (E q.1) q.2 i l) (fun k => p k q) fun k => ?_
      by_cases hk : q.1 ∈ T k
      · rw [ite_eq_left (show k ∈ {k | q.1 ∈ T k} from hk)]
        change (if q.1 ∈ T k then _ else 0) = _
        rw [ite_eq_left hk, (hcongr q.1 k hk).2]
      · rw [ite_eq_right (show k ∉ {k | q.1 ∈ T k} from hk)]
        exact ite_eq_right hk
    have he : (fun q : A × Vec d =>
          (sweepIterate n (Us q.1) (VA q.1) univ (fun x => F (q.1, x)) (m + 1)).2 q.2 i l) =
        fun q => (sweepIterate n (Us q.1) (VA q.1) univ (fun x => F (q.1, x)) m).2 q.2 i l +
          ∑ᶠ k, p k q := by
      funext q
      rw [← hPe q]
      rfl
    rw [he]
    exact (hQ i l).add hP

end IsotropicDrift.Foundations.SweepCore

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.QuotientChordBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Aggregating the large quotient scales

At displacement D at most nine visited generations have scale above D.
The largest such generation pays its largest radius, and the gap bounds
the other eight radii (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE Set
open scoped BigOperators

variable {d : ℕ} {ι : Type*}

/-- The large generations
of a distinct-label route contribute at most 0.0001 T + 2.001 b. The
lower radius bound and the gap are those of the collapsed family
(Section 3 of an earlier version). -/
theorem sum_largeScale_chord_length_le (F : ι → LBall d) (generation : ι → ℕ)
    (r : ℕ → ℝ) (hr : Monotone r) (x y : Vec d)
    (cs : List (FreeChord F)) (hnd : (cs.map FreeChord.label).Nodup)
    {b D g sigma : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g) (hgsmall : g ≤ 1 / 16000)
    (hD : b ≤ D) (hsigma : 90001 ≤ sigma)
    (hcap : ∀ i, ((F i).radius : ℝ) ≤ b)
    (hlower : ∀ i, r (generation i - 9) ≤ ((F i).radius : ℝ))
    (hgap : ∀ ⦃i j⦄, generation i < generation j →
      ((F i).radius : ℝ) ≤ g * (F j).radius)
    (hsep : ∀ ⦃i j⦄, i ≠ j → generation i = generation j →
      sigma * ((F i).radius + (F j).radius : ℝ) ≤ vecEuclideanNorm ((F i).center - (F j).center)) :
    ((cs.filter fun c => decide (D < r (generation c.label))).map FreeChord.length).sum ≤
      (1 / 10000) * chordRouteLength x y cs + (2001 / 1000) * b := by
  classical
  let T := chordRouteLength x y cs
  have hT : 0 ≤ T := (vecEuclideanNorm_nonneg _).trans (norm_sub_le_chordRouteLength x y cs)
  let S := cs.toFinset.filter fun c => D < r (generation c.label)
  let G := S.image (fun c => generation c.label)
  have hSgen : ∀ c ∈ S, generation c.label ∈ G := fun c hc => Finset.mem_image_of_mem _ hc
  have hnd' := List.Nodup.of_map _ hnd
  have hsum : ∑ c ∈ S, c.length =
      ((cs.filter fun c => decide (D < r (generation c.label))).map FreeChord.length).sum := by
    have he : S = (cs.filter fun c => decide (D < r (generation c.label))).toFinset := by
      ext c
      simp [S]
    rw [he, List.sum_toFinset _ (hnd'.filter _)]
  rw [← hsum]
  by_cases hG : G.Nonempty
  · let j := G.max' hG
    have hj : j ∈ G := G.max'_mem hG
    obtain ⟨last, hlast, hjlast⟩ := Finset.mem_image.mp hj
    have hlow : r (j - 9) ≤ D := by
      rw [← hjlast]
      exact (hlower last.label).trans ((hcap last.label).trans hD)
    have hGsub : G ⊆ Finset.Ioc (j - 9) j := by
      intro k hk
      obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hk
      have hd : D < r k := hck ▸ (Finset.mem_filter.mp hc).2
      exact Finset.mem_Ioc.mpr ⟨by
        by_contra! h
        exact hd.not_ge ((hr h).trans hlow), G.le_max' k hk⟩
    have hc : G.card ≤ 9 := by
      have ha := Finset.card_le_card hGsub
      rw [Nat.card_Ioc] at ha
      omega
    let cap (k : ℕ) := if k = j then b else g * b
    have hcapk (k : ℕ) (hk : k ∈ G) (i : ι) (hi : generation i = k) :
        ((F i).radius : ℝ) ≤ cap k := by
      unfold cap
      by_cases he : k = j
      · rw [ite_eq_left he]
        exact hcap i
      · rw [ite_eq_right he]
        have hlt := lt_of_le_of_ne (G.le_max' k hk) he
        exact (hgap (show generation i < generation last.label by rw [hi, hjlast]; exact hlt)).trans
          (mul_le_mul_of_nonneg_left (hcap last.label) hg)
    have hterm (k : ℕ) (hk : k ∈ G) : ∑ c ∈ S.filter (fun c => generation c.label = k), c.length ≤
        T / (sigma - 1) + 2 * cap k := by
      have hkD : D < r k := by
        obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hk
        exact he ▸ (Finset.mem_filter.mp hc).2
      have hf : S.filter (fun c => generation c.label = k) =
          (cs.filter fun c => generation c.label == k).toFinset := by
        ext c
        simp only [S, Finset.mem_filter, List.mem_toFinset, List.mem_filter, beq_iff_eq]
        exact ⟨fun ⟨⟨hm, _⟩, hg⟩ => ⟨hm, hg⟩, fun ⟨hm, hg⟩ => ⟨⟨hm, hg.symm ▸ hkD⟩, hg⟩⟩
      rw [hf, List.sum_toFinset _ (hnd'.filter _)]
      have hc0 : 0 ≤ cap k := by
        unfold cap
        split
        · exact hb
        · exact mul_nonneg hg hb
      exact sum_chord_length_filter_le x y cs hnd (fun i => generation i == k) (by linarith only [hsigma])
        hc0 (fun i hi => hcapk k hk i (beq_iff_eq.mp hi))
        (fun _ _ hi hj hne => hsep hne ((beq_iff_eq.mp hi).trans (beq_iff_eq.mp hj).symm))
    have hsumCap : ∑ k ∈ G, cap k ≤ b + 8 * (g * b) := by
      rw [← Finset.sum_erase_add _ _ hj]
      have hsum : ∑ k ∈ G.erase j, cap k = (G.erase j).card • (g * b) := by
        calc
          _ = ∑ _ ∈ G.erase j, g * b := by
            apply Finset.sum_congr rfl
            intro k hk
            exact ite_eq_right (Finset.ne_of_mem_erase hk)
          _ = _ := Finset.sum_const _
      rw [hsum, nsmul_eq_mul, show cap j = b by simp [cap]]
      have hc₈ : ((G.erase j).card : ℝ) ≤ 8 := by
        exact_mod_cast (show (G.erase j).card ≤ 8 by
          have h := Finset.card_erase_add_one hj
          omega)
      linarith only [mul_le_mul_of_nonneg_right hc₈ (mul_nonneg hg hb)]
    have hsigmaPos : 0 < sigma - 1 := by linarith only [hsigma]
    have hcost : (G.card : ℝ) * (T / (sigma - 1)) ≤ (1 / 10000) * T := by
      have hcR : (G.card : ℝ) ≤ 9 := by exact_mod_cast hc
      have hquot : (9 : ℝ) / (sigma - 1) ≤ 1 / 10000 := by
        apply (div_le_iff₀ hsigmaPos).mpr
        linarith only [hsigma]
      calc
        _ ≤ 9 * (T / (sigma - 1)) :=
          mul_le_mul_of_nonneg_right hcR (div_nonneg hT hsigmaPos.le)
        _ = (9 / (sigma - 1)) * T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hquot hT
    have hgapb := mul_le_mul_of_nonneg_right hgsmall hb
    rw [← Finset.sum_fiberwise_of_maps_to hSgen]
    calc
      _ ≤ ∑ k ∈ G, (T / (sigma - 1) + 2 * cap k) := Finset.sum_le_sum hterm
      _ = (G.card : ℝ) * (T / (sigma - 1)) + 2 * ∑ k ∈ G, cap k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ _ := by linarith only [hcost, hsumCap, hgapb]
  · have hS : S = ∅ := by
      by_contra! he
      obtain ⟨c, hc⟩ := he
      exact hG ⟨generation c.label, hSgen c hc⟩
    rw [hS, Finset.sum_empty]
    positivity

end IsotropicDrift.Construction

end

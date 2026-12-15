/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.Extension.DensityPocket
import IsotropicDrift.Proofs.Extension.TinyVolume
import IsotropicDrift.Proofs.Hierarchy.Volume
import Mathlib.Tactic.Linarith

/-!
# Passing from a pocket and a coverage bound to exterior density

The top tiny generation pays for its disjoint dilates. The lower
generations pay from the hierarchy volume budget (Section 8).
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem volume_covered_density_pocket {Bs : Set (LBall d)} {K W : Set (Vec d)}
    {z : Vec d} {r e H R v : ℝ} (hr : 0 < r) (he : 0 < e) (he₁ : e ≤ 1) (hR : 1 / e ≤ R)
    (hpos : ∀ B ∈ Bs, 0 < B.radius) (hloc : LocallyFinite (fun B : Bs => B.val.ball))
    (hsep : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center))
    (hW : W ⊆ eBall z r)
    (hcover : ∀ x ∈ K, ∃ B ∈ Bs, x ∈ closure B.ball)
    (hcut : ∀ B ∈ Bs, (closure B.ball ∩ eBall z r).Nonempty →
      B.radius < e * r ∨ H * r < B.radius)
    (hclear : ∀ B ∈ Bs, H * r < B.radius → Disjoint W (closure B.ball))
    (hlower : ∀ B ∈ Bs, B.radius < e * r →
      volume (eBall z r ∩ ⋃ D ∈ {D ∈ Bs | D.label.generation < B.label.generation}, closure D.ball) ≤
        ENNReal.ofReal v * volume (eBall z r)) (hv : 0 ≤ v) :
    volume (W ∩ K) ≤ ENNReal.ofReal ((3 * e) ^ d + v) * volume (eBall z r) := by
  classical
  let T := {B : Bs | (closure B.val.ball ∩ eBall z r).Nonempty ∧ B.val.radius < e * r}
  have hT : T.Finite := (finite_retained_contacts hloc z hr).subset (fun _ h => h.1)
  have every {x : Vec d} (hx : x ∈ W ∩ K) :
      ∃ (B : Bs), B ∈ T ∧ x ∈ closure B.val.ball := by
    obtain ⟨B, hB, hxB⟩ := hcover x hx.2
    have hm : (closure B.ball ∩ eBall z r).Nonempty := ⟨x, hxB, hW hx.1⟩
    refine ⟨⟨B, hB⟩, ⟨hm, ?_⟩, hxB⟩
    exact (hcut B hB hm).resolve_right (fun hb => Set.disjoint_left.mp (hclear B hB hb) hx.1 hxB)
  rcases T.eq_empty_or_nonempty with hE | hne
  · have hf : W ∩ K = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨B, hB, _⟩ := every hx
      exact (show B ∈ (∅ : Set Bs) from hE ▸ hB).elim
    rw [hf, measure_empty]
    exact bot_le
  · let generation (B : Bs) := B.val.label.generation
    have hne' : hT.toFinset.Nonempty := by
      simpa only [Set.Finite.toFinset_nonempty] using hne
    obtain ⟨B, hB, hmax⟩ := hT.toFinset.exists_max_image generation hne'
    have hBT : B ∈ T := hT.mem_toFinset.mp hB
    let j := generation B
    let U := eBall z r ∩ ⋃ D ∈ {D ∈ Bs | D.label.generation < j}, closure D.ball
    let V := ⋃ D ∈ {D ∈ Bs | D.label.generation = j ∧ D.radius < e * r ∧
      (closure D.ball ∩ eBall z r).Nonempty}, closure D.ball
    have hsubset : W ∩ K ⊆ V ∪ U := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := every hx
      have h := hmax D (hT.mem_toFinset.mpr hD)
      rcases h.eq_or_lt with heq | hlt
      · exact Or.inl (mem_iUnion₂.mpr ⟨D.val, ⟨D.property, heq, hD.2, hD.1⟩, hxD⟩)
      · exact Or.inr ⟨hW hx.1, mem_iUnion₂.mpr ⟨D.val, ⟨D.property, hlt⟩, hxD⟩⟩
    have hV : volume V ≤ ENNReal.ofReal ((3 * e) ^ d) * volume (eBall z r) :=
      volume_tiny_retained_generation_le hloc hpos hr he he₁ hR hsep j
    have hU : volume U ≤ ENNReal.ofReal v * volume (eBall z r) :=
      hlower B.val B.property hBT.2
    calc
      _ ≤ volume (V ∪ U) := measure_mono hsubset
      _ ≤ volume V + volume U := measure_union_le _ _
      _ ≤ _ := by
        have hTiny : 0 ≤ (3 * e) ^ d := by positivity
        rw [ENNReal.ofReal_add hTiny hv, add_mul]
        exact add_le_add hV hU

/-- At least half the pocket is exterior, provided the covered fraction
is at most half the pocket's volume fraction. -/
theorem exterior_density_of_pocket {z c : Vec d} {r δ τ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hτ : 0 ≤ τ) (hSmall : τ ≤ δ ^ d / 2)
    {K : Set (Vec d)} (hK : MeasurableSet K) (hsub : eBall c (δ * r) ⊆ eBall z r)
    (hvol : volume (eBall c (δ * r) ∩ K) ≤ ENNReal.ofReal τ * volume (eBall z r)) :
    δ ^ d / 2 * (volume (eBall z r)).toReal ≤
      (volume (eBall z r ∩ Kᶜ)).toReal := by
  let W := eBall c (δ * r)
  have hf : volume (eBall z r) ≠ ⊤ := volume_eBall_ne_top _ _
  have hWf : volume W ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono hsub)
  have hL : volume (W ∩ K) ≠ ⊤ := ne_top_of_le_ne_top hWf (measure_mono inter_subset_left)
  have hE : volume (W ∩ Kᶜ) ≠ ⊤ := ne_top_of_le_ne_top hWf (measure_mono inter_subset_left)
  have hAdd : (volume (W ∩ K)).toReal + (volume (W ∩ Kᶜ)).toReal = (volume W).toReal := by
    rw [← ENNReal.toReal_add hL hE]
    exact congrArg ENNReal.toReal (measure_inter_add_sdiff W hK)
  have hC : (volume (W ∩ K)).toReal ≤ τ * (volume (eBall z r)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ] at h
  have hScale : (volume W).toReal = δ ^ d * (volume (eBall z r)).toReal := by
    have hd' : δ * r / r = δ := mul_div_cancel_right₀ _ hr.ne'
    change (volume (eBall c (δ * r))).toReal = _
    rw [volume_eBall_scale z c hr (mul_pos hδ hr), hd', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _)]
  have hm := mul_le_mul_of_nonneg_right hSmall (ENNReal.toReal_nonneg (a := volume (eBall z r)))
  have hh : δ ^ d / 2 * (volume (eBall z r)).toReal ≤ (volume (W ∩ Kᶜ)).toReal := by
    linarith only [hAdd, hC, hScale, hm]
  exact hh.trans (ENNReal.toReal_mono
    (ne_top_of_le_ne_top hf (measure_mono inter_subset_left))
    (measure_mono (inter_subset_inter_left _ hsub)))

end IsotropicDrift.Construction

end

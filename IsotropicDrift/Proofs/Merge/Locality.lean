/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Locality of the merge

To determine the outputs meeting a test ball, each round only needs the inputs in
a larger test ball. The total enlargement is bounded by the radius in Section 13.
-/

public section

namespace IsotropicDrift.Construction

open Set
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {D u s : ℝ} {W : ℕ} {F F' : Set (MBall d ι)}

theorem merge_search_budget (hD : 1 ≤ D) (hW : 1 ≤ W) (hu : 0 ≤ u) :
    (W : ℝ) * ((2 * D * W + 2) * ((4 * D + 4) ^ (W - 1) * u)) ≤
      (W : ℝ) ^ 2 * (4 * D + 4) ^ W * u := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hK : 0 ≤ 4 * D + 4 := by linarith only [hD]
  have hs := mul_nonneg (pow_nonneg hK (W - 1)) hu
  have hle : 2 * D * W + 2 ≤ (W : ℝ) * (4 * D + 4) := by
    calc
      _ ≤ 2 * D * W + 2 * W := add_le_add_right (show (2 : ℝ) ≤ 2 * W by linarith only [hW']) (2 * D * W)
      _ = (W : ℝ) * (2 * D + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (show 2 * D + 2 ≤ 4 * D + 4 by linarith only [hD])
        (zero_le_one.trans hW')
  calc
    _ ≤ (W : ℝ) * ((W * (4 * D + 4)) * ((4 * D + 4) ^ (W - 1) * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hs) (zero_le_one.trans hW')
    _ = _ := by
      have hp : (4 * D + 4) ^ W = (4 * D + 4) ^ (W - 1) * (4 * D + 4) := by
        rw [← pow_succ, show W - 1 + 1 = W by omega]
      rw [hp]
      ring

private def nearPoint (x : PDE.Vec d) (R : ℝ) (F : Set (MBall d ι)) : Set (MBall d ι) :=
  {B ∈ F | (B.carrier ∩ closedEBall x R).Nonempty}

private theorem joinReach_eq_of_nearPoint_eq {x : PDE.Vec d} {R L : ℝ} {B : MBall d ι}
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hF : IsMergeInput s F) (hF' : IsMergeInput s F')
    (hB : B ∈ F) (hB' : B ∈ F')
    (hx : PDE.vecEuclideanNorm (B.center - x) ≤ R + 2 * s)
    (hL : L = (2 * D * W + 2) * s)
    (he : nearPoint x (R + L) F = nearPoint x (R + L) F') :
    joinReach D F B W = joinReach D F' B W := by
  have hnear {G : Set (MBall d ι)} (hG : IsMergeInput s G) (hBG : B ∈ G)
      {C : MBall d ι} {j : ℕ} (hj : j ≤ W) (hC : C ∈ joinReach D G B j) :
      C ∈ nearPoint x (R + L) G := by
    have hCG := joinComponent_subset hBG (joinReach_subset_component j hC)
    have hdist := joinReach_center_le hD hs (fun A hA => (hG.1 A hA).2.1) hBG hC
    have hj' : (j : ℝ) ≤ W := by exact_mod_cast hj
    have hwide : 2 * D * s * j ≤ 2 * D * s * W :=
      mul_le_mul_of_nonneg_left hj' (by positivity)
    refine ⟨hCG, C.center, C.center_mem_carrier (hG.1 C hCG).1, ?_⟩
    change PDE.vecEuclideanNorm (C.center - x) ≤ R + L
    calc
      _ ≤ PDE.vecEuclideanNorm (C.center - B.center) + PDE.vecEuclideanNorm (B.center - x) :=
        norm_sub_triangle _ _ _
      _ ≤ 2 * D * s * W + (R + 2 * s) := add_le_add (hdist.trans hwide) hx
      _ = _ := by rw [hL]; ring
  suffices h : ∀ j ≤ W, joinReach D F B j = joinReach D F' B j from h W le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have transfer {P Q : Set (MBall d ι)} (hP : IsMergeInput s P) (hBP : B ∈ P)
        (he : nearPoint x (R + L) P = nearPoint x (R + L) Q)
        (hh : joinReach D P B j = joinReach D Q B j) :
        joinReach D P B (j + 1) ⊆ joinReach D Q B (j + 1) := by
      intro C hC
      rcases hC with hC | ⟨hCP, A, hA, hAC⟩
      · exact Or.inl (hh ▸ hC)
      · have hCnear := hnear hP hBP hj (C := C) (Or.inr ⟨hCP, A, hA, hAC⟩)
        exact Or.inr ⟨(he ▸ hCnear).1, A, hh ▸ hA, hAC⟩
    exact (transfer hF hB he hh).antisymm (transfer hF' hB' he.symm hh.symm)

private theorem nearPoint_round_subset {x : PDE.Vec d} {R : ℝ} (hD : 1 ≤ D) (hs : 0 ≤ s)
    (hF : IsMergeInput s F) (hF' : IsMergeInput s F')
    (hr : ∀ M ∈ mergeRoundSet D W F, M.radius ≤ s)
    (he : nearPoint x (R + (2 * D * W + 2) * s) F =
      nearPoint x (R + (2 * D * W + 2) * s) F') :
    nearPoint x R (mergeRoundSet D W F) ⊆ nearPoint x R (mergeRoundSet D W F') := by
  rintro M ⟨hM, y, hy, hyx⟩
  have hMr := hr M hM
  obtain ⟨B, hB, hcap, hMB⟩ := hM
  have hcen := B.center_mem_carrier (hF.1 B hB).1
  have hBM := (mergeRound_seed_data (component_finite hF hB hcap) hMB).1 B mem_joinComponent_self hcen
  have hBx : PDE.vecEuclideanNorm (B.center - x) ≤ R + 2 * s := by
    have hdist := norm_sub_triangle B.center M.center y
    rw [PDE.vecEuclideanNorm_sub_comm M.center y] at hdist
    calc
      _ ≤ PDE.vecEuclideanNorm (B.center - y) + PDE.vecEuclideanNorm (y - x) :=
        norm_sub_triangle _ _ _
      _ ≤ (s + s) + R := add_le_add (hdist.trans (add_le_add
        ((show _ ≤ M.radius from hBM).trans hMr) ((show _ ≤ M.radius from hy).trans hMr))) hyx
      _ = _ := by ring
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hWB : 0 ≤ 2 * D * (W : ℝ) * s := by positivity
  have hBnear : B ∈ nearPoint x (R + (2 * D * W + 2) * s) F :=
    ⟨hB, B.center, hcen, hBx.trans (by linarith only [hWB])⟩
  have hB' : B ∈ F' := (he ▸ hBnear).1
  have hreach := joinReach_eq_of_nearPoint_eq hD₀ hs hF hF' hB hB' hBx rfl he
  have hc : ¬ IsOverCap W (joinReach D F B W) :=
    fun h => hcap (isOverCap_mono (joinReach_subset_component W) h)
  have hl := joinReach_cap (D := D) (W := W) hB (fun A hA => (hF.1 A hA).2.2.1)
  have hr' := joinReach_cap (D := D) (W := W) hB' (fun A hA => (hF'.1 A hA).2.2.1)
  have hcomp := (hl.resolve_left hc).1.symm.trans
    (hreach.trans (hr'.resolve_left (hreach ▸ hc)).1)
  exact ⟨⟨B, hB', hcomp ▸ hcap, hcomp ▸ hMB⟩, y, hy, hyx⟩

private theorem nearPoint_rounds_eq (hD : 1 ≤ D) (hF : IsMergeInput u F) (hF' : IsMergeInput u F')
    (hu : 0 ≤ u) (x : PDE.Vec d) (j : ℕ) (R : ℝ)
    (he : nearPoint x (R + j * ((2 * D * W + 2) * ((4 * D + 4) ^ (W - 1) * u))) F =
      nearPoint x (R + j * ((2 * D * W + 2) * ((4 * D + 4) ^ (W - 1) * u))) F') :
    nearPoint x R (mergeRoundsFn D W F j) = nearPoint x R (mergeRoundsFn D W F' j) := by
  let s := (4 * D + 4) ^ (W - 1) * u
  let L := (2 * D * W + 2) * s
  have hs : 0 ≤ s := mul_nonneg (pow_nonneg (by linarith only [hD]) _) hu
  change nearPoint x (R + j * L) F = nearPoint x (R + j * L) F' at he
  induction j generalizing R with
  | zero =>
    change nearPoint x R F = nearPoint x R F'
    simpa only [Nat.cast_zero, zero_mul, add_zero] using he
  | succ j ih =>
    have he' := ih (R + L) (by rw [show R + L + j * L = R + (j + 1 : ℕ) * L by push_cast; ring]; exact he)
    have h₁ := (mergeRoundsFn_input (W := W) hD hF j).1
    have h₂ := (mergeRoundsFn_input (W := W) hD hF' j).1
    have h₁' := (mergeRoundsFn_input (W := W) hD hF (j + 1)).1.1
    have h₂' := (mergeRoundsFn_input (W := W) hD hF' (j + 1)).1.1
    exact (nearPoint_round_subset hD hs h₁ h₂ (fun M hM => (h₁' M hM).2.1) he').antisymm
      (nearPoint_round_subset hD hs h₂ h₁ (fun M hM => (h₂' M hM).2.1) he'.symm)

private theorem nearPoint_subset_of_agree {x : PDE.Vec d} {E : Set (PDE.Vec d)} {L R : ℝ}
    (hx : x ∈ E) (hle : L ≤ R)
    (he : {B ∈ F | (B.carrier ∩ {y | eucInfDist y E ≤ ENNReal.ofReal R}).Nonempty} =
      {B ∈ F' | (B.carrier ∩ {y | eucInfDist y E ≤ ENNReal.ofReal R}).Nonempty}) :
    nearPoint x L F ⊆ nearPoint x L F' := by
  rintro B ⟨hB, y, hy, hyL⟩
  have hdist : eucInfDist y E ≤ ENNReal.ofReal R :=
    iInf_le_of_le x (iInf_le_of_le hx (ENNReal.ofReal_le_ofReal ((show _ ≤ L from hyL).trans hle)))
  have hh : B ∈ {B ∈ F | (B.carrier ∩ {y | eucInfDist y E ≤ ENNReal.ofReal R}).Nonempty} :=
    ⟨hB, y, hy, hdist⟩
  exact ⟨(he ▸ hh).1, y, hy, hyL⟩

private theorem ballMerge_eq_empty_of_zero (hD : 1 ≤ D) (hF : IsMergeInput u F)
    {G : Set (MBall d ι)} (h : IsBallMerge D 0 F G) : G = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro M hM
  have hm := (ballMerge_retained D hD 0 u F G hF h).1 M hM
  omega

/-- **Merges (a), locality** (Section 13). -/
theorem ballMerge_local (D : ℝ) (hD : 1 ≤ D) (W : ℕ) (u : ℝ) (F F' G G' : Set (MBall d ι))
    (hF : IsMergeInput u F) (hF' : IsMergeInput u F') (h : IsBallMerge D W F G)
    (h' : IsBallMerge D W F' G') (E : Set (PDE.Vec d))
    (hagree : {B ∈ F | (B.carrier ∩
          {y | eucInfDist y E ≤ ENNReal.ofReal ((W : ℝ) ^ 2 * (4 * D + 4) ^ W * u)}).Nonempty} =
      {B ∈ F' | (B.carrier ∩
          {y | eucInfDist y E ≤ ENNReal.ofReal ((W : ℝ) ^ 2 * (4 * D + 4) ^ W * u)}).Nonempty}) :
    {M ∈ G | (M.carrier ∩ E).Nonempty} = {M ∈ G' | (M.carrier ∩ E).Nonempty} := by
  by_cases hW : W = 0
  · subst W
    rw [ballMerge_eq_empty_of_zero hD hF h, ballMerge_eq_empty_of_zero hD hF' h']
  by_cases hu : 0 ≤ u
  · have hW₁ : 1 ≤ W := by omega
    have hmax : max 1 W = W := max_eq_right hW₁
    have hb := merge_search_budget hD hW₁ hu
    rw [ballMerge_eq_mergeRoundsFn hD hF h, ballMerge_eq_mergeRoundsFn hD hF' h', hmax]
    have hpoint (x : PDE.Vec d) (hx : x ∈ E) :
        nearPoint x 0 (mergeRoundsFn D W F W) = nearPoint x 0 (mergeRoundsFn D W F' W) := by
      apply nearPoint_rounds_eq hD hF hF' hu
      rw [zero_add]
      exact (nearPoint_subset_of_agree hx hb hagree).antisymm (nearPoint_subset_of_agree hx hb hagree.symm)
    have transfer {P Q : Set (MBall d ι)} (he : ∀ x ∈ E, nearPoint x 0 P = nearPoint x 0 Q) :
        {M ∈ P | (M.carrier ∩ E).Nonempty} ⊆ {M ∈ Q | (M.carrier ∩ E).Nonempty} := by
      rintro M ⟨hM, x, hx, hxE⟩
      have hzero : x ∈ closedEBall x 0 := by
        change PDE.vecEuclideanNorm (x - x) ≤ 0
        rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      have hxM : M ∈ nearPoint x 0 P := ⟨hM, x, hx, hzero⟩
      exact ⟨(he x hxE ▸ hxM).1, x, hx, hxE⟩
    exact (transfer hpoint).antisymm (transfer fun x hx => (hpoint x hx).symm)
  · have empty_of_input {P : Set (MBall d ι)} (hP : IsMergeInput u P) : P = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun B hB =>
        hu ((hP.1 B hB).1.trans (hP.1 B hB).2.1)
    have he : F = F' := (empty_of_input hF).trans (empty_of_input hF').symm
    have hg := (ballMerge_existsUnique D hD W u F hF).unique h (he.symm ▸ h')
    rw [hg]

end IsotropicDrift.Construction

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Sweep.PairFacts
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Trials

/-!
# Containment of the sweep balls in the larger member of an increasing pair

The balls of `𝒲_{i-1}` dilate by `1 + μ_n/4` inside `𝒲_i` (p.enlargement(b), Section 7), and
the balls `B_{1.25 r̃_β}(x_β)` of the new generation lie in `B_{1.50 r̃_β}(x_β) ⊆ 𝒲_7`
(Section 7, Section 8).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

theorem ballsSet_toLabel_image (W : Set (LBall d)) :
    ballsSet (LBall.toLabel '' W) = ballsUnion W := by
  unfold ballsSet ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

/-- An increasing pair is `(𝒲_j, 𝒲_{j+1})` for some `j < 7`. -/
theorem IsIncreasingPairBalls.exists_index {p : ConstructionParams d} {n : ℕ}
    {Us Vs : Set (Label d)} (h : IsIncreasingPairBalls p n Us Vs) :
    ∃ H : Set (Label d), IsAdmissibleHierarchy p.S (n + 1) H ∧ ∃ j : Fin 7,
      Us = dilatedBalls p n H j.castSucc ∧ Vs = dilatedBalls p n H j.succ := by
  obtain ⟨-, H, hH, i, -, i', hi, hU, hV⟩ := h
  have hlt : i'.val < 7 := by have := i.isLt; omega
  refine ⟨H, hH, ⟨i'.val, hlt⟩, ?_, ?_⟩
  · rw [hU]; congr 1
  · rw [hV]
    congr 1
    ext
    simp [hi]

private theorem eBall_mono {x : PDE.Vec d} {r r' : ℝ} (h : r ≤ r') : eBall x r ⊆ eBall x r' :=
  fun _ hy => lt_of_lt_of_le hy h

/-- The `(1 + μ_n/4)`-dilate of a ball of `𝒲_j` lies in `𝒲_{j+1}`. -/
theorem sweepPair_dilate_subset {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hF : SweepPairFacts S n H) (j : Fin 7) {B : LBall d} (hB : B ∈ wBalls n H j.castSucc) :
    eBall B.center ((1 + muStage d n / 4) * B.radius) ⊆ ballsUnion (wBalls n H j.succ) :=
  ((hF.phase n j).buffer B hB).trans
    (iUnion₂_mono' fun C hC => ⟨C, hC.1, subset_rfl⟩)

/-- Clause (2): `U ⊆ V` for an increasing pair. -/
theorem sweepPair_ballsSet_subset {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hF : SweepPairFacts S n H) (j : Fin 7) :
    ballsSet (LBall.toLabel '' wBalls n H j.castSucc) ⊆
      ballsSet (LBall.toLabel '' wBalls n H j.succ) := by
  rw [ballsSet_toLabel_image, ballsSet_toLabel_image]
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  have hr : 0 ≤ B.radius := (hF.radius_pos _ B hB).le
  exact sweepPair_dilate_subset hF j hB
    (eBall_mono (by nlinarith [muStage_nonneg d n]) hxB)

private theorem newTop_generation {n : ℕ} {H : Set (Label d)} {c : ℝ} :
    ∀ B ∈ newTop n H c, B.label.generation = n + 1 := by
  rintro _ ⟨β, ⟨_, hg⟩, rfl⟩
  exact hg

/-- The balls of generation `n + 1` of `𝒲_6` are the new balls `B_{1.10 r̃_β}(x_β)`. -/
private theorem mem_newTop_of_wBalls_six {n : ℕ} {H : Set (Label d)} {B : LBall d}
    (hB : B ∈ wBalls n H 6) (hk : B.label.generation = n + 1) : B ∈ newTop n H 1.10 := by
  change B ∈ rebuildPhase n (n + 1) (newTop n H 1.10) (wBalls n H 5) at hB
  rw [rebuildPhase_eq _ _ _ _ newTop_generation] at hB
  rcases hB with hB | ⟨Q, _, hgen, hreb⟩
  · exact hB
  · exact (Nat.lt_irrefl _ (hreb.1 ▸ (hk ▸ hgen))).elim

/-- Clause (4): every sweep ball of a ball of `U` lies in `V`. -/
theorem sweepPair_sweepBall_subset {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S (n + 1) H) (hF : SweepPairFacts S n H) (j : Fin 7)
    {β : Label d} (hβ : β ∈ LBall.toLabel '' wBalls n H j.castSucc) :
    sweepBall n β ⊆ ballsSet (LBall.toLabel '' wBalls n H j.succ) := by
  rw [ballsSet_toLabel_image]
  obtain ⟨C, hC, rfl⟩ := hβ
  unfold sweepBall
  split_ifs with hgen
  · -- the exceptional ball of generation `n + 1`
    have hgen' : C.label.generation = n + 1 := hgen
    have hj : j.val = 6 := by
      by_contra hne
      have h := enlargement_generation_le n H j.castSucc C hC
      have hlt : (j.castSucc : ℕ) < 6 := by
        have := j.isLt
        simp only [Fin.val_castSucc]
        omega
      have h' : C.label.generation ≤ n := by simpa only [hlt, ite_true] using h
      omega
    have hj6 : j = 6 := Fin.ext hj
    subst hj6
    obtain ⟨β₀, ⟨hβ₀, -⟩, rfl⟩ := mem_newTop_of_wBalls_six hC hgen'
    have hrad : 0 < β₀.radius := (hH.1.1 β₀ hβ₀).1
    have hmem : (⟨β₀, β₀.center, 1.50 * β₀.radius⟩ : LBall d) ∈ wBalls n H 7 :=
      (wBalls_contains_newTop n H).2 ⟨β₀, ⟨hβ₀, by simpa using hgen'⟩, rfl⟩
    intro x hx
    refine mem_iUnion₂.mpr ⟨_, hmem, ?_⟩
    change PDE.vecEuclideanNorm (x - β₀.center) < 1.50 * β₀.radius
    have hx' : PDE.vecEuclideanNorm (x - β₀.center) < 1.25 / 1.10 * (1.10 * β₀.radius) := hx
    linarith only [hx', hrad]
  · intro x hx
    exact sweepPair_dilate_subset hF j hC hx

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.LifetimeGeometry
import IsotropicDrift.Proofs.Enlargement.TrialBounds
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Tactic.Linarith

/-!
# The lifetime bound for a label

The history records one trigger per move and its original pre-move center.
Pure dilation changes the trial radius and the dilation budget by the same
factor. Moving increases the list of trigger normals, which is bounded by
the spherical packing estimate.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The label and geometric bounds of Step 1, for one ball. -/
structure EnlargementBallBounds (H : Set (Label d)) (B : LBall d) : Prop where
  label_mem : B.label ∈ H
  radius_lower : 1.10 * B.label.radius ≤ B.radius
  radius_upper : B.radius ≤ 1.51 * cAttach d * B.label.radius
  center_bound : vecEuclideanNorm (B.center - B.label.center) < B.radius

/-- The state of one label after `k` moves, including its stored triggers and
the higher union still containing them. `F` bounds the product of pure
dilations so far. -/
structure EnlargementHistory (H : Set (Label d)) (β : Label d) (F : ℝ)
    (U : Set (LBall d)) (k : ℕ) (q : Vec d × ℝ) : Prop where
  radius_lower : 1.10 * β.radius ≤ q.2
  radius_upper : q.2 ≤ (1.50 * F * β.radius) * mAttach d ^ k
  center_bound : vecEuclideanNorm (q.1 - β.center) < q.2
  center_unmoved : k = 0 → q.1 = β.center
  triggers : ∃ (C : Fin k → LBall d) (p₀ : Fin k → Vec d),
    (∀ a, EnlargementBallBounds H (C a) ∧ β.generation < (C a).label.generation ∧
      (C a).ball ⊆ ballsUnion U ∧
      (C a).radius / 2 ≤ vecEuclideanNorm (p₀ a - (C a).center) ∧
      vecEuclideanNorm (q.1 - p₀ a) ≤ q.2 ∧
      0.48 * q.2 ≤ (mAttach d * F) * ((C a).radius - vecEuclideanNorm (q.1 - (C a).center))) ∧
    (∀ a, vecEuclideanNorm (unitNormal (C a).center (p₀ a)) = 1) ∧
    Pairwise fun a b => enlargementTriggerGap d <
      vecEuclideanNorm (unitNormal (C a).center (p₀ a) - unitNormal (C b).center (p₀ b))

theorem EnlargementHistory.radius_pos {H : Set (Label d)} {β : Label d} {F : ℝ}
    {U : Set (LBall d)} {k : ℕ} {q : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) : 0 < q.2 :=
  (vecEuclideanNorm_nonneg _).trans_lt h.center_bound

theorem EnlargementHistory.moves_le {H : Set (Label d)} {β : Label d} {F : ℝ}
    {U : Set (LBall d)} {k : ℕ} {q : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) (hd : 3 ≤ d) : k ≤ jAttach d := by
  obtain ⟨C, p₀, _, hunit, hsep⟩ := h.triggers
  have hs : 1 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast
    (show 1 ≤ d by omega))
  have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hg : enlargementTriggerGap d ≤ 1 := by
    unfold enlargementTriggerGap
    apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul hD hs (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 33 by norm_num)]
  simpa only [Fintype.card_fin] using
    card_moves_le_jAttach_of_separated hd hg (le_refl (enlargementTriggerGap d))
      (fun a => unitNormal (C a).center (p₀ a)) hunit hsep

theorem EnlargementHistory.bounds {H : Set (Label d)} {β : Label d} {F : ℝ}
    {U : Set (LBall d)} {k : ℕ} {q : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) (hd : 3 ≤ d) (hF : F ≤ 1.0001)
    (hβ : β ∈ H) (hβp : 0 < β.radius) :
    EnlargementBallBounds H (⟨β, q.1, q.2⟩ : LBall d) := by
  have hM : 1 ≤ mAttach d := by linarith only [mAttach_ge_two d]
  have hpow := pow_le_pow_right₀ hM (h.moves_le hd)
  have hF' : 1.50 * F ≤ 1.51 := by linarith only [hF]
  refine ⟨hβ, h.radius_lower, h.radius_upper.trans ?_, h.center_bound⟩
  have hbase := mul_le_mul_of_nonneg_right hF' hβp.le
  have hp := pow_nonneg (zero_le_one.trans hM) k
  calc
    _ ≤ (1.51 * β.radius) * mAttach d ^ k := mul_le_mul_of_nonneg_right hbase hp
    _ ≤ (1.51 * β.radius) * mAttach d ^ jAttach d :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by change _ = 1.51 * mAttach d ^ jAttach d * β.radius; ring

theorem enlargementHistory_birth (H : Set (Label d)) (β : Label d) (F c : ℝ)
    (U : Set (LBall d)) (hβ : 0 < β.radius) (hcl : 1.10 ≤ c) (hcu : c ≤ 1.50 * F) :
    EnlargementHistory H β F U 0 (β.center, c * β.radius) := by
  refine ⟨mul_le_mul_of_nonneg_right hcl hβ.le, ?_, ?_, fun _ => rfl, ?_⟩
  · rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hcu hβ.le
  · change vecEuclideanNorm (β.center - β.center) < c * β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_pos (by linarith only [hcl]) hβ
  · exact ⟨Fin.elim0, Fin.elim0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩

theorem EnlargementHistory.dilate {H : Set (Label d)} {β : Label d} {F f : ℝ}
    {U V : Set (LBall d)} {k : ℕ} {q : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) (hf : 1 ≤ f)
    (hUV : ballsUnion U ⊆ ballsUnion V) :
    EnlargementHistory H β (F * f) V k (q.1, f * q.2) := by
  have hui : q.2 ≤ f * q.2 := le_mul_of_one_le_left h.radius_pos.le hf
  have hfp : 0 ≤ f := zero_le_one.trans hf
  refine ⟨h.radius_lower.trans hui, ?_, h.center_bound.trans_le hui, h.center_unmoved, ?_⟩
  · have hi := mul_le_mul_of_nonneg_left h.radius_upper hfp
    exact hi.trans_eq (by ring)
  · obtain ⟨C, p₀, hC, hu, hs⟩ := h.triggers
    refine ⟨C, p₀, fun a => ?_, hu, hs⟩
    obtain ⟨hB, hgen, hsub, href, hdist, hdepth⟩ := hC a
    refine ⟨hB, hgen, hsub.trans hUV, href, hdist.trans hui, ?_⟩
    have hi := mul_le_mul_of_nonneg_left hdepth hfp
    dsimp only [Prod.fst, Prod.snd]
    linarith only [show f * (0.48 * q.2) = 0.48 * (f * q.2) by ring,
      show f * (mAttach d * F * ((C a).radius - vecEuclideanNorm (q.1 - (C a).center))) =
        mAttach d * (F * f) * ((C a).radius - vecEuclideanNorm (q.1 - (C a).center)) by ring, hi]

theorem EnlargementHistory.mono {H : Set (Label d)} {β : Label d} {F : ℝ}
    {U V : Set (LBall d)} {k : ℕ} {q : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) (hUV : ballsUnion U ⊆ ballsUnion V) :
    EnlargementHistory H β F V k q := by
  obtain ⟨C, p₀, hC, hu, hs⟩ := h.triggers
  refine ⟨h.radius_lower, h.radius_upper, h.center_bound, h.center_unmoved,
    C, p₀, fun a => ?_, hu, hs⟩
  obtain ⟨hB, hg, hsub, href, hdist, hdepth⟩ := hC a
  exact ⟨hB, hg, hsub.trans hUV, href, hdist, hdepth⟩

private theorem depth_lower {M F R D : ℝ} (hM : 0 < M) (hF : 1 ≤ F)
    (hF' : F ≤ 1.0001) (hR : 0 < R) (hD : 0.48 * R ≤ (M * F) * D) :
    R / (3 * M) ≤ D := by
  have hP : 0 < M * F := mul_pos hM (zero_lt_one.trans_le hF)
  have hprod : 0 < (M * F) * D := (show 0 < 0.48 * R by positivity).trans_le hD
  have hD' : 0 < D := pos_of_mul_pos_right hprod hP.le
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hF' hM.le) hD'.le
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hR, hD, hh]

private theorem new_depth_scaled {M F R D : ℝ} (hM : 0 < M) (hF : 1 ≤ F)
    (hR : 0 < R) (hD : 0.48 * R ≤ D) :
    0.48 * (M * R) ≤ (M * F) * D := by
  have hp : 0 ≤ D := (show 0 ≤ 0.48 * R by positivity).trans hD
  calc
    _ = M * (0.48 * R) := by ring
    _ ≤ M * D := mul_le_mul_of_nonneg_left hD hM.le
    _ ≤ M * (F * D) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp hF) hM.le
    _ = _ := by ring

private theorem add_trigger_separation {k : ℕ} {f : Fin k → Vec d} {u : Vec d} {r : ℝ}
    (hs : Pairwise fun a b => r < vecEuclideanNorm (f a - f b))
    (hu : ∀ a, r < vecEuclideanNorm (f a - u)) :
    Pairwise fun a b => r < vecEuclideanNorm (Fin.snoc (α := fun _ => Vec d) f u a - Fin.snoc (α := fun _ => Vec d) f u b) := by
  intro a
  refine Fin.lastCases ?_ (fun ai => ?_) a
  · intro b
    refine Fin.lastCases (fun hab => (hab rfl).elim) (fun bi _ => ?_) b
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, vecEuclideanNorm_sub_comm] using hu bi
  · intro b
    refine Fin.lastCases (fun _ => ?_) (fun bi hab => ?_) b
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hu ai
    · simpa only [Fin.snoc_castSucc] using hs (fun he => hab (congrArg Fin.castSucc he))

/-- The lifetime induction at a move. Separation is supplied for the original
balls of earlier triggers as well as for the balls in the current phase. -/
theorem EnlargementHistory.move {H : Set (Label d)} {β : Label d} {F : ℝ}
    {U : Set (LBall d)} {k : ℕ} {q q' : Vec d × ℝ}
    (h : EnlargementHistory H β F U k q) (hd : 3 ≤ d) (hF : 1 ≤ F) (hF' : F ≤ 1.0001)
    (hstep : MoveStep U q q')
    (hpair : ((fun C : LBall d => unitNormal C.center q.1) '' contactBalls U q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    (hCurrent : ∀ C ∈ U, EnlargementBallBounds H C ∧ β.generation < C.label.generation)
    (hSize : ∀ C : LBall d, EnlargementBallBounds H C → β.generation < C.label.generation →
      q.2 ≤ enlargementRadiusRatio d * C.radius)
    (hPos : ∀ γ ∈ H, 0 < (γ : Label d).radius)
    (hfinite : (ballsMeeting (eBall q.1 (10 * Real.sqrt d * q.2)) U).Finite) :
    EnlargementHistory H β F U (k + 1) q' := by
  have hR := h.radius_pos
  have hM : 0 < mAttach d := two_pos.trans_le (mAttach_ge_two d)
  have hgrow : q.2 ≤ mAttach d * q.2 :=
    le_mul_of_one_le_left hR.le (by linarith only [mAttach_ge_two d])
  obtain ⟨hm, hn, ho⟩ :=
    trigger_depths_of_move hd hR hstep hpair
      (fun C hc => hSize C (hCurrent C hc.1).1 (hCurrent C hc.1).2) hfinite
  have hout := hstep.1
  obtain ⟨_, ⟨C, hC, hfail⟩, hne, v, _, _, _, _, hr⟩ := hstep
  have hCr := hCurrent C hC.1.1
  have hCsmall := hSize C hCr.1 hCr.2
  have hpC := trigger_reference_distance hR.le hC.1 hCsmall
  have hCu : vecEuclideanNorm (unitNormal C.center q.1) = 1 :=
    vecEuclideanNorm_radialDir (hne C hC.1)
  have hlast := hn C hC
  have hchange : ∀ p, vecEuclideanNorm (q'.1 - p) ≤
      (mAttach d - 2) * q.2 + vecEuclideanNorm (q.1 - p) := by
    intro p
    have ht := vecEuclideanNorm_add_le (q'.1 - q.1) (q.1 - p)
    rwa [sub_add_sub_cancel, hm] at ht
  refine ⟨h.radius_lower.trans (hr ▸ hgrow), ?_, ?_, (fun he => by omega), ?_⟩
  · rw [hr, pow_succ]
    exact (mul_le_mul_of_nonneg_left h.radius_upper hM.le).trans_eq (by ring)
  · have ht := hchange β.center
    have hprev := h.center_bound
    rw [hr]
    linarith only [ht, hprev, hR]
  obtain ⟨A, p₀, hA, hu, hs⟩ := h.triggers
  refine ⟨Fin.snoc (α := fun _ => LBall d) A C, Fin.snoc (α := fun _ => Vec d) p₀ q.1, ?_, ?_, ?_⟩
  · intro a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simp only [Fin.snoc_last]
      refine ⟨hCr.1, hCr.2, subset_biUnion_of_mem (u := LBall.ball) hC.1.1, hpC, ?_, ?_⟩
      · rw [hm, hr]
        linarith only [hR]
      · rw [hr]
        exact new_depth_scaled hM hF hR (by linarith only [hR, hlast])
    · simp only [Fin.snoc_castSucc]
      obtain ⟨hb, hg, hsub, href, hdrift, hdepth⟩ := hA b
      have hsize := hSize (A b) hb hg
      have hdold := depth_lower hM hF hF' hR hdepth
      have hpos : 0 < q.2 / (3 * mAttach d) := by positivity
      have hnew := ho (A b) hsub hsize
      refine ⟨hb, hg, hsub, href, ?_, ?_⟩
      · rw [hr]
        linarith only [hchange (p₀ b), hdrift, hR]
      · rw [hr]
        exact new_depth_scaled hM hF hR (by linarith only [hdold, hpos, hnew])
  · intro a
    refine Fin.lastCases ?_ (fun b => ?_) a
    · simpa only [Fin.snoc_last] using hCu
    · simpa only [Fin.snoc_castSucc] using hu b
  · have he : (fun a => unitNormal (Fin.snoc (α := fun _ => LBall d) A C a).center (Fin.snoc (α := fun _ => Vec d) p₀ q.1 a)) =
        Fin.snoc (α := fun _ => Vec d) (fun b => unitNormal (A b).center (p₀ b)) (unitNormal C.center q.1) := by
      funext a
      refine Fin.lastCases ?_ (fun b => ?_) a
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    change Pairwise (fun a b => enlargementTriggerGap d <
      vecEuclideanNorm ((fun i => unitNormal (Fin.snoc (α := fun _ => LBall d) A C i).center (Fin.snoc (α := fun _ => Vec d) p₀ q.1 i)) a -
        (fun i => unitNormal (Fin.snoc (α := fun _ => LBall d) A C i).center (Fin.snoc (α := fun _ => Vec d) p₀ q.1 i)) b))
    rw [he]
    refine add_trigger_separation hs fun b => ?_
    obtain ⟨hb, hg, hsub, href, hdrift, hdepth⟩ := hA b
    have hAp : 0 < (A b).radius :=
      (mul_pos (by norm_num) (hPos _ hb.label_mem)).trans_le hb.radius_lower
    exact trigger_reference_normals_separated hd hR hAp hsub (hSize _ hb hg)
      (depth_lower hM hF hF' hR hdepth) href hdrift hout hC hfail

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import Mathlib.Topology.Constructions

/-!
# Locality of the tests in a rebuilding phase
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem inter_ballsUnion_meeting (U : Set (LBall d)) (W : Set (PDE.Vec d)) :
    ballsUnion (ballsMeeting W U) ∩ W = ballsUnion U ∩ W := by
  ext x
  constructor
  · rintro ⟨hx, hxW⟩
    obtain ⟨B, hB, hxb⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂_of_mem hB.1 hxb, hxW⟩
  · rintro ⟨hx, hxW⟩
    obtain ⟨B, hB, hxb⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂_of_mem (show B ∈ ballsMeeting W U from ⟨hB, x, hxb, hxW⟩) hxb, hxW⟩

private theorem inter_ballsUnion_eq {U V : Set (LBall d)} {W : Set (PDE.Vec d)}
    (h : ballsMeeting W U = ballsMeeting W V) :
    ballsUnion U ∩ W = ballsUnion V ∩ W := by
  rw [← inter_ballsUnion_meeting U W, ← inter_ballsUnion_meeting V W, h]

private theorem subset_ballsUnion_iff_of_meeting_eq {U V : Set (LBall d)}
    {W X : Set (PDE.Vec d)} (h : ballsMeeting W U = ballsMeeting W V) (hX : X ⊆ W) :
    X ⊆ ballsUnion U ↔ X ⊆ ballsUnion V := by
  constructor
  · intro hU x hx
    have hx' : x ∈ ballsUnion U ∩ W := ⟨hU hx, hX hx⟩
    exact (inter_ballsUnion_eq h ▸ hx' : x ∈ ballsUnion V ∩ W).1
  · intro hV x hx
    have hx' : x ∈ ballsUnion V ∩ W := ⟨hV hx, hX hx⟩
    exact ((inter_ballsUnion_eq h).symm ▸ hx' : x ∈ ballsUnion U ∩ W).1


private theorem contactBalls_eq_of_meeting_eq {U V : Set (LBall d)} {q : PDE.Vec d × ℝ}
    {W : Set (PDE.Vec d)} (hW : IsOpen W)
    (h : ballsMeeting W U = ballsMeeting W V)
    (hq : eBall q.1 (10 * Real.sqrt d * q.2) ⊆ W) :
    contactBalls U q = contactBalls V q := by
  have hf : frontier (ballsUnion U) ∩ W = frontier (ballsUnion V) ∩ W := by
    rw [← frontier_inter_open_inter (s := ballsUnion U) hW,
      ← frontier_inter_open_inter (s := ballsUnion V) hW,
      inter_ballsUnion_eq h]
  have hsub (A A' : Set (LBall d)) (he : ballsMeeting W A = ballsMeeting W A')
      (he' : frontier (ballsUnion A) ∩ W = frontier (ballsUnion A') ∩ W) :
      contactBalls A q ⊆ contactBalls A' q := by
    intro B hB
    obtain ⟨z, ⟨hzB, hzA⟩, hzq⟩ := hB.2
    have hzW : z ∈ W := hq hzq
    have hbMeet : B ∈ ballsMeeting W A := ⟨hB.1,
      (closure_inter_open_nonempty_iff hW).mp ⟨z, hzB.1, hzW⟩⟩
    have hbMeet' : B ∈ ballsMeeting W A' := he ▸ hbMeet
    have hzA' : z ∈ frontier (ballsUnion A') ∩ W := he' ▸ ⟨hzA, hzW⟩
    exact ⟨hbMeet'.1, ⟨z, ⟨hzB, hzA'.1⟩, hzq⟩⟩
  exact (hsub U V h hf).antisymm (hsub V U h.symm hf.symm)

private theorem nearBalls_eq_of_meeting_eq {U V : Set (LBall d)} {q : PDE.Vec d × ℝ}
    {W : Set (PDE.Vec d)} (hW : IsOpen W) (h : ballsMeeting W U = ballsMeeting W V)
    (hq : eBall q.1 (10 * Real.sqrt d * q.2) ⊆ W) :
    nearBalls U q = nearBalls V q := by
  unfold nearBalls
  rw [contactBalls_eq_of_meeting_eq hW h hq]

theorem moveStep_iff_of_meeting_eq {U V : Set (LBall d)} {q q' : PDE.Vec d × ℝ}
    {W : Set (PDE.Vec d)} (hW : IsOpen W) (h : ballsMeeting W U = ballsMeeting W V)
    (hq : eBall q.1 q.2 ⊆ W)
    (hc : eBall q.1 (10 * Real.sqrt d * q.2) ⊆ W) :
    MoveStep U q q' ↔ MoveStep V q q' := by
  unfold MoveStep
  rw [subset_ballsUnion_iff_of_meeting_eq h hq, nearBalls_eq_of_meeting_eq hW h hc,
    contactBalls_eq_of_meeting_eq hW h hc]

theorem isRetainedTrial_iff_of_meeting_eq {U V : Set (LBall d)} {q : PDE.Vec d × ℝ}
    {W : Set (PDE.Vec d)} (hW : IsOpen W) (h : ballsMeeting W U = ballsMeeting W V)
    (hq : eBall q.1 q.2 ⊆ W)
    (hc : eBall q.1 (10 * Real.sqrt d * q.2) ⊆ W) :
    IsRetainedTrial U q ↔ IsRetainedTrial V q := by
  unfold IsRetainedTrial
  rw [subset_ballsUnion_iff_of_meeting_eq h hq, nearBalls_eq_of_meeting_eq hW h hc]

theorem isRebuilt_of_meeting_eq {n : ℕ} {U V : Set (LBall d)} {B B' : LBall d}
    {W : Set (PDE.Vec d)} (hW : IsOpen W) (h : ballsMeeting W U = ballsMeeting W V)
    (hbuf : (B.dilate (1 + muStage d n / 4)).ball ⊆ W)
    (htrial : ∀ k q, MoveChain U (firstTrial n B) k q →
      eBall q.1 q.2 ⊆ W ∧ eBall q.1 (10 * Real.sqrt d * q.2) ⊆ W)
    (hre : IsRebuilt n U B B') :
    IsRebuilt n V B B' := by
  have hchain {k q} (hk : MoveChain U (firstTrial n B) k q) :
      MoveChain V (firstTrial n B) k q := by
    induction hk with
    | zero => exact MoveChain.zero
    | succ hprev hstep ih =>
      obtain ⟨hq, hc⟩ := htrial _ _ hprev
      exact MoveChain.succ ih ((moveStep_iff_of_meeting_eq hW h hq hc).mp hstep)
  obtain ⟨hl, hb, ⟨k, hk⟩, hr⟩ := hre
  obtain ⟨hq, hc⟩ := htrial _ _ hk
  exact ⟨hl, hb ∘ (subset_ballsUnion_iff_of_meeting_eq h hbuf).mpr, ⟨k, hchain hk⟩,
    (isRetainedTrial_iff_of_meeting_eq hW h hq hc).mp hr⟩

end IsotropicDrift.Construction

end

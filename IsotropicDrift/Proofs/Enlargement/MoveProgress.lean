/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.Contacts
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Foundations.GeomGram.LeastNorm
import IsotropicDrift.Foundations.GeomGram.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Progress for a trial separated from the larger generations

The contact set is finite, its normals are defined, and their pairwise angle
bound gives a unique nonzero minimizer. The same angle bound works on any
nonempty subset, including the prospective parents of a retained trial.
-/

public section

open Set PDE IsotropicDrift.Foundations

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The local bound on the ratio between a trial and the larger radii, used for
the common direction and the first-order estimates for one move. -/
@[expose] noncomputable def enlargementRadiusRatio (d : ℕ) : ℝ :=
  1 / (100000 * (10 * Real.sqrt d + 1)^2 * mAttach d * ((d : ℝ) + 1))

theorem enlargementRadiusRatio_pos (d : ℕ) : 0 < enlargementRadiusRatio d := by
  unfold enlargementRadiusRatio mAttach
  positivity

theorem mAttach_ge_two (d : ℕ) : 2 ≤ mAttach d := by
  unfold mAttach
  have hs := Real.sqrt_nonneg (2 * ((d : ℝ) + 1))
  linarith only [hs]

theorem mAttach_add_one_le_contactFactor {d : ℕ} (hd : 3 ≤ d) :
    mAttach d + 1 ≤ 10 * Real.sqrt d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt (2 * ((d : ℝ) + 1)) ≤ 2 * Real.sqrt d := by
    calc
      Real.sqrt (2 * ((d : ℝ) + 1)) ≤ Real.sqrt (4 * (d : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith only [hd'])
      _ = 2 * Real.sqrt d := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs : 1.5 ≤ Real.sqrt d :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [hd'])
  unfold mAttach
  linarith only [hsq, hs]

theorem enlargement_ratio_contact {R H : ℝ}
    (hH : 0 ≤ H) (hr : R ≤ enlargementRadiusRatio d * H) :
    2 * (10 * Real.sqrt d * R) ≤ 1 / (12 * ((d : ℝ) + 1)) * H := by
  let s := 10 * Real.sqrt (d : ℝ)
  let M := mAttach d
  let D := (d : ℝ) + 1
  have hs : 0 ≤ s := by positivity
  have hM : 2 ≤ M := mAttach_ge_two d
  have hD : 0 < D := by positivity
  have hpoly : 2 * s * (12 * D) ≤ 100000 * (s + 1)^2 * M * D := by
    have h : 24 * s ≤ 100000 * (s + 1)^2 := by nlinarith only [hs, sq_nonneg s]
    have h' := h.trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ M by linarith only [hM]))
    calc
      _ = (24 * s) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' hD.le
  have hfac : 2 * s * enlargementRadiusRatio d ≤ 1 / (12 * D) := by
    change 2 * s * (1 / (100000 * (s + 1)^2 * M * D)) ≤ _
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hpoly
  calc
    2 * (10 * Real.sqrt d * R) = 2 * s * R := by dsimp [s]; ring
    _ ≤ 2 * s * (enlargementRadiusRatio d * H) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg two_pos.le hs)
    _ = (2 * s * enlargementRadiusRatio d) * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac hH

private theorem contact_ne_center {U : Set (LBall d)} {q : Vec d × ℝ}
    (hscale : ∀ C ∈ U, 0 < C.radius ∧ q.2 ≤ enlargementRadiusRatio d * C.radius) :
    ∀ C ∈ contactBalls U q, q.1 ≠ C.center := by
  apply contact_center_ne_of_scale
  intro C hC
  have ⟨hp, hl⟩ := hscale C hC.1
  have hc := enlargement_ratio_contact hp.le hl
  have hs : 1 / (12 * ((d : ℝ) + 1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd]
  have h := hc.trans (mul_le_of_le_one_left hp.le hs)
  linarith only [h, hp]

/-- The paper's contact angle bound for a phase. It needs the radius bound only
for the trial and for the balls already placed above its generation. -/
theorem enlargement_contact_pairwise {n N j : ℕ} {top prev : Set (LBall d)}
    {q : Vec d × ℝ} (htop : ∀ C ∈ top, C.label.generation = N)
    (hscale : ∀ C ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      0 < C.radius ∧ q.2 ≤ enlargementRadiusRatio d * C.radius)
    (hsep : ∀ B ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      ∀ C ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      B ≠ C → B.label.generation = C.label.generation →
      2 * (B.radius + C.radius) ≤ vecEuclideanNorm (B.center - C.center)) :
    ((fun B : LBall d => unitNormal B.center q.1) ''
      contactBalls {C ∈ rebuildPhase n N top prev | j < C.label.generation} q).Pairwise
      fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v := by
  apply contactNormals_pairwise_of_rebuildPhase htop
  · intro C hC
    obtain ⟨hpos, hrad⟩ := hscale C hC.1
    exact ⟨hpos, enlargement_ratio_contact hpos.le hrad⟩
  · intro B C hB hC hne heq
    have ⟨hpB, hRB⟩ := hscale B hB.1
    have ⟨hpC, _⟩ := hscale C hC.1
    have hBsmall := enlargement_ratio_contact hpB.le hRB
    have hcoef : 1 / (12 * ((d : ℝ) + 1)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hd]
    have hBsmall' := hBsmall.trans (mul_le_of_le_one_left hpB.le hcoef)
    exact (show B.radius + C.radius + 2 * (10 * Real.sqrt d * q.2) ≤
      2 * (B.radius + C.radius) by linarith only [hBsmall', hpC]).trans
        (hsep B hB.1 C hC.1 hne heq)

/-- A nonterminal trial in a partially rebuilt phase has a unique move under
the separation and local finiteness bounds on the higher family. -/
theorem moveStep_existsUnique_of_phase {n N j : ℕ} {top prev : Set (LBall d)}
    {q : Vec d × ℝ} (htop : ∀ C ∈ top, C.label.generation = N)
    (hscale : ∀ C ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      0 < C.radius ∧ q.2 ≤ enlargementRadiusRatio d * C.radius)
    (hsep : ∀ B ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      ∀ C ∈ {C ∈ rebuildPhase n N top prev | j < C.label.generation},
      B ≠ C → B.label.generation = C.label.generation →
      2 * (B.radius + C.radius) ≤ vecEuclideanNorm (B.center - C.center))
    (hfin : (contactBalls {C ∈ rebuildPhase n N top prev | j < C.label.generation} q).Finite)
    (hn : ¬ eBall q.1 q.2 ⊆ ballsUnion {C ∈ rebuildPhase n N top prev | j < C.label.generation})
    (hr : ¬ IsRetainedTrial {C ∈ rebuildPhase n N top prev | j < C.label.generation} q) :
    ∃! q', MoveStep {C ∈ rebuildPhase n N top prev | j < C.label.generation} q q' :=
  moveStep_existsUnique_of_contact hn hr hfin (contact_ne_center hscale)
    (enlargement_contact_pairwise htop hscale hsep)

end IsotropicDrift.Construction

end

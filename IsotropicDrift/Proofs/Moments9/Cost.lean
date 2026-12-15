/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments9.Counts
public import IsotropicDrift.Proofs.Moments9.Env
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# The cost of the realized record (Section 14, `e.mom.cost`)

* `mom9_osc_le`: a bound `|f x - f y| ≤ B` on a set is a bound for the oscillation;
* `mom9_record_Phi`: the quantity `Φ` of `cost_bound` for the environment of the run, with the
  norms `mom9G` and `mom9Beta0`, is `mom7Phi` of the record `Π_*`;
* `mom9_cost`: **e.mom.cost** for the record `Π_*`,
  `log (M_b/H) ≤ C_S ∑ n_i + 5^d C_S ∑ B_h + Φ(Π_*)`, from the sparse comparison and the leaf
  comparison (hypotheses on the cubes of the tree) and the three properties E, F, G of the norms.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- A bound for the differences of `f` on a set bounds its oscillation. -/
theorem mom9_osc_le (E : Env d) {S : Set (Vec d)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ S, |E.f x - E.f y| ≤ B) : E.osc S ≤ B := by
  unfold Env.osc
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hB
  have hne := hS.image E.f
  have h1 : sSup (E.f '' S) - B ≤ sInf (E.f '' S) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [sub_le_iff_le_add]
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (h x hx y hy)).2
    linarith only [this]
  linarith only [h1]

/-- **`Φ` of the tree is `mom7Phi` of the record**, `b = I + 4`. -/
theorem mom9_record_Phi (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d) (k : ℕ)
    {C : Choice d} {R : Root d} (hR : RootOK (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)) R)
    (hA : Admissible (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)) C R) (hk : R.I = k + 1)
    {M : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)} (hM : R.top.n = 2 * M + 1)
    (hT : (R.top.c, M) ∈ T) (CS CT : ℝ) :
    (∑ i ∈ range R.I, (((i + 1 : ℕ) : ℝ) + 1) * CT ^ (i + 1) *
        (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).muc CS (p.K.delta1 p.α) (i + 1) *
        (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).Xc C R
          (mom9G p.S (mom9Frame p.S hL) ω) (i + 1)) +
      ((R.I : ℝ) + 1) * CT ^ R.I *
        (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).muc CS (p.K.delta1 p.α) R.I *
        (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).Yc C R
          (mom9G p.S (mom9Frame p.S hL) ω) (k + 5) R.I +
      CS * ∑ u ∈ (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).Q C R 0,
        (mom9Frame p.S hL).r 0 * mom9Beta0 p.S (mom9Frame p.S hL) ω u =
    mom7Phi p.S CS CT (T := T) (mom9Record hR hA hk hM hT) ω := by
  obtain ⟨rec', hrec⟩ : ∃ r : Mom7Record (mom7L p.S) k T, r = mom9Record hR hA hk hM hT :=
    ⟨_, rfl⟩
  refine Eq.trans ?_ (congrArg (fun r => mom7Phi p.S CS CT r ω) hrec)
  set F := mom9Frame p.S hL with hF
  set E := mom9Env p kit run F ω (k + 5) with hE
  have hmuc : E.muc CS (p.K.delta1 p.α) = mom7Mu p.S CS :=
    mom9_muc_eq p kit run hL ω (k + 5) CS
  have hcub : ∀ i, i ≤ k + 1 → mom7Cubes rec' i = mom9Idxs E C R i := by
    intro i hi
    rw [hrec]
    exact mom9_record_cubes hR hA hk hM hT hi
  have hbar : ∀ i : ℕ, (((i : ℕ) : ℝ) + 1) * CT ^ i * E.muc CS (p.K.delta1 p.α) i =
      mom7MuBar p.S CS CT i := by
    intro i
    rw [hmuc]
    rfl
  -- the cells
  have hcell : ∀ i, i ≤ k → ∀ j : Fin d → ℤ,
      E.fr.side (mom9Cube E R i j) = p.S.r i ∧
        E.fr.cx (mom9Cube E R i j) = p.S.r i • latticePoint j := by
    intro i hi j
    have e : mom9Cube E R i j = E.fr.cellCube i j := ite_eq_right (by omega)
    rw [e]
    refine ⟨E.fr.side_cellCube i j, funext fun a => ?_⟩
    exact E.fr.cx_cellCube i j a
  have hX : ∀ i, 1 ≤ i → i ≤ k →
      E.Xc C R (mom9G p.S F ω) i = ∑ U ∈ mom7Cubes rec' i,
        p.S.r i * mom7Norm (p.S.r i • latticePoint U) (4 * p.S.r i)
          (mom7Delta p.S ω (i - 1)) := by
    intro i h1 hi
    unfold Env.Xc
    rw [ite_eq_right (by omega), hcub i (by omega),
      ← mom9_sum_cubes (C := C) hR (by omega : i ≤ R.I)]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨hs, hc⟩ := hcell i hi j
    unfold mom9G
    change E.fr.side _ * mom7Norm (E.fr.cx _) (4 * E.fr.side _) _ = _
    rw [hs, hc]
  -- the top cube
  have htopQ : E.Q C R (k + 1) = {R.top} := by rw [← hk, Env.Q_top]
  have hside : E.fr.side R.top = mom7RTop p.S rec' := by
    unfold Frame.side mom7RTop
    have hu : E.fr.u R.top.lev = p.S.r k := by
      rw [hR.lev, hk]
      rfl
    have h1 : rec'.1.1.2 = M := by rw [hrec]; rfl
    rw [hu, hM, h1]
    change ((2 * M + 1 : ℕ) : ℝ) * p.S.r k = (2 * (M : ℝ) + 1) * p.S.r k
    push_cast
    rfl
  have hcx : E.fr.cx R.top = p.S.r k • latticePoint R.top.c := by
    funext a
    unfold Frame.cx
    have hu : E.fr.u R.top.lev = p.S.r k := by
      rw [hR.lev, hk]
      rfl
    rw [hu]
    rfl
  have hGtop : ∀ j, E.fr.side R.top * mom9G p.S F ω j R.top =
      mom7RTop p.S rec' *
        mom7Norm (p.S.r k • latticePoint R.top.c)
          (4 * mom7RTop p.S rec') (mom7Delta p.S ω j) := by
    intro j
    unfold mom9G
    change E.fr.side _ * mom7Norm (E.fr.cx _) (4 * E.fr.side _) _ = _
    rw [hside, hcx]
  have hXtop : E.Xc C R (mom9G p.S F ω) (k + 1) =
      mom7RTop p.S rec' *
        mom7Norm (p.S.r k • latticePoint R.top.c)
          (4 * mom7RTop p.S rec') (mom7Delta p.S ω k) := by
    rw [E.Xc_succ, htopQ, sum_singleton, hGtop]
  have hYtop : E.Yc C R (mom9G p.S F ω) (k + 5) (k + 1) =
      ∑ j ∈ Finset.Icc (k + 1) (k + 4),
        mom7RTop p.S rec' *
          mom7Norm (p.S.r k • latticePoint R.top.c)
            (4 * mom7RTop p.S rec') (mom7Delta p.S ω j) := by
    unfold Env.Yc
    rw [htopQ, sum_singleton, ← Finset.Ico_add_one_right_eq_Icc]
    exact sum_congr rfl fun j _ => hGtop j
  have hbase : ∑ u ∈ E.Q C R 0, F.r 0 * mom9Beta0 p.S F ω u =
      ∑ u ∈ mom7Cubes rec' 0,
        p.S.r 0 * mom7Norm (p.S.r 0 • latticePoint u) (4 * p.S.r 0) (ω.b (p.S.m 0)) := by
    rw [hcub 0 (by omega), ← mom9_sum_cubes (C := C) hR (by omega : 0 ≤ R.I)]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨hs, hc⟩ := hcell 0 (Nat.zero_le _) j
    unfold mom9Beta0
    change p.S.r 0 * mom7Norm (E.fr.cx _) (4 * E.fr.side _) _ = _
    rw [hs, hc]
  have hmain : ∑ i ∈ range R.I, (((i + 1 : ℕ) : ℝ) + 1) * CT ^ (i + 1) *
        E.muc CS (p.K.delta1 p.α) (i + 1) * E.Xc C R (mom9G p.S F ω) (i + 1) =
      (∑ i ∈ Finset.Icc 1 k, mom7MuBar p.S CS CT i *
        ∑ U ∈ mom7Cubes rec' i,
          p.S.r i * mom7Norm (p.S.r i • latticePoint U) (4 * p.S.r i)
            (mom7Delta p.S ω (i - 1))) +
      mom7MuBar p.S CS CT (k + 1) * E.Xc C R (mom9G p.S F ω) (k + 1) := by
    rw [hk, sum_range_succ, hbar]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [hbar, add_comm 1 i, hX (i + 1) (Nat.le_add_left 1 i) (by omega)]
  have htopc : rec'.1.1.1 = R.top.c := by rw [hrec]; rfl
  rw [mom7_Phi_eq, htopc, hmain, hbase, hbar, hk, hXtop, hYtop]

/-- **e.mom.cost for the record of the tree** (Section 14). The sparse comparison
(e.mom.sparse) and the leaf comparison (e.mom.leaf) are hypotheses on the cubes of Step 4–5; E, F, G
are the overlap bound, the triangle inequality and the monotonicity of `μ_i`. -/
theorem mom9_cost (hd : 1 ≤ d) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ (p : ConstructionParams d) (kit : Kit d) (run : Run d)
      (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d) (k : ℕ)
      (C : Choice d) (R : Root d)
      (hR : RootOK (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)) R)
      (hA : Admissible (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)) C R)
      (hk : R.I = k + 1) (M : ℕ) (T : Finset ((Fin d → ℤ) × ℕ))
      (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) (CS Mb H : ℝ),
      Continuous (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).f → 1 ≤ CS →
      -- e.mom.sparse on the sparse cubes of the tree
      (let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ U : LCube d,
          (i < k + 1 → ∃ j, U = E.fr.cellCube i j) → (i = k + 1 → U = R.top) →
          E.fr.scaled 4 U ⊆ E.fr.scaled 4 R.top → ¬E.Dense U →
          ∀ x ∈ E.goodSet U, ∀ y ∈ E.goodSet U,
            |E.f x - E.f y| ≤ CS * (1 + (E.m U : ℝ)) +
              CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ p.K.delta1 p.α) ^ 3 *
                E.fr.side U * mom9Dbeta p.S E.fr ω (k + 5) U) →
      -- e.mom.leaf on the cells of level `0`
      (let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
        ∀ u : Fin d → ℤ, E.fr.scaled 4 (E.fr.cellCube 0 u) ⊆ E.fr.scaled 4 R.top →
          ∀ x ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
          ∀ y ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
            |E.f x - E.f y| ≤ CS * (1 + E.fr.r 0 * mom9Beta0 p.S E.fr ω (E.fr.cellCube 0 u) +
              ∑ j ∈ Finset.range (k + 5),
                E.fr.r 0 * mom9G p.S E.fr ω j (E.fr.cellCube 0 u))) →
      -- E: the overlap bound of the norms
      (∀ i < k + 1, ∀ U : LCube d, U.lev = i + 1 → 20 ≤ U.n → ∀ j ∈ Finset.Ico i (k + 5),
        (∑ u ∈ cellsIn (5 / 2) U,
            mom9G p.S (mom9Frame p.S hL) ω j ((mom9Frame p.S hL).cellCube i u) ^
              (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) ≤
          2 * (U.n : ℝ) ^ (1 / 2 : ℝ) * mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- F: the triangle inequality
      (∀ U : LCube d, 1 ≤ U.lev → U.lev ≤ k + 1 → 20 ≤ U.n →
        mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5) U ≤
          ∑ j ∈ Finset.Ico (U.lev - 1) (k + 5), mom9G p.S (mom9Frame p.S hL) ω j U) →
      -- G: `μ_i` is nondecreasing
      Monotone (mom7Mu p.S CS) →
      -- Step 2
      0 < Mb → 0 < H →
      |(mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).f R.pobs| = Real.log Mb →
      |(mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).f R.xA| ≤ Real.log H →
      Real.log (Mb / H) ≤
        CS * mom7Count (T := T) (mom9Record hR hA hk hM hT) +
          5 ^ d * CS * (mom7MarkSum (T := T) (mom9Record hR hA hk hM hT)
            (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).marked : ℝ) +
          mom7Phi p.S CS CT (T := T) (mom9Record hR hA hk hM hT) ω := by
  obtain ⟨CT, hCT, hcost⟩ := Env.cost_bound hd
  refine ⟨CT, hCT, ?_⟩
  intro p kit run hL ω k C R hR hA hk M T hM hT CS Mb H hf hCS hsp hleaf hEn hF hG hMb hH hp hx
  have hPhi := mom9_record_Phi p kit run hL ω k hR hA hk hM hT CS CT
  have hcount := mom9_record_count hR hA hk hM hT
  have hmarks := mom9_record_markSum hR hA hk hM hT
  have hmuc := mom9_muc_eq p kit run hL ω (k + 5) CS
  have hΩ := mom9_env_antitone p kit run (mom9Frame p.S hL) ω (k + 5)
  set E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5) with hE
  have hG0 : ∀ j U, 0 ≤ mom9G p.S (mom9Frame p.S hL) ω j U := fun j U => ENNReal.toReal_nonneg
  have h := hcost E C R (k + 5) (mom9G p.S (mom9Frame p.S hL) ω)
    (mom9Dbeta p.S (mom9Frame p.S hL) ω (k + 5)) (mom9Beta0 p.S (mom9Frame p.S hL) ω) CS
    (p.K.delta1 p.α) (Real.log Mb) (Real.log H) hR hA hΩ hf (by omega) hCS hG0
    (by rw [hmuc]; exact hG) (fun h u => rfl)
    (fun i hi U hU j hj => by
      obtain ⟨hlev, -, h20⟩ := Env.cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
      exact hEn i (by omega) U hlev h20 j hj)
    (fun i h1 hi U hU hD => by
      have hCS0 : 0 ≤ CS := zero_le_one.trans hCS
      refine mom9_osc_le E ?_ (hsp i h1 (by omega) U
        (fun hlt => Env.Q_cell hR (by omega) hU) (fun he => ?_)
        (Env.scaled_four_subset_top hR hA hi hU) hD)
      · have h1' : 0 ≤ (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h2' : 0 ≤ (E.fr.r (i - 1) ^ p.K.delta1 p.α) ^ 3 :=
          pow_nonneg (Real.rpow_nonneg (E.fr.r_pos _).le _) _
        have h3' : 0 ≤ mom9Dbeta p.S E.fr ω (k + 5) U := ENNReal.toReal_nonneg
        exact add_nonneg (mul_nonneg hCS0 (by positivity))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCS0 h1') h2') (Env.side_nonneg U)) h3')
      · have hiI : i = R.I := by omega
        rw [hiI, Env.Q_top, Finset.mem_singleton] at hU
        exact hU)
    (fun i h1 hi U hU => by
      obtain ⟨hlev, -, h20⟩ := Env.cube_n_facts hR h1 hi hU
      have h := hF U (by omega) (by omega) h20
      rwa [hlev] at h)
    (fun u hu => by
      have h0 : (0 : ℕ) ≤ R.I := Nat.zero_le _
      obtain ⟨j, rfl⟩ := Env.Q_cell hR (by omega : 0 < R.I) hu
      refine mom9_osc_le E ?_ (hleaf j (Env.scaled_four_subset_top hR hA h0 hu))
      refine mul_nonneg (zero_le_one.trans hCS) (add_nonneg (add_nonneg zero_le_one
        (mul_nonneg (E.fr.r_pos 0).le ENNReal.toReal_nonneg)) (sum_nonneg fun j _ =>
          mul_nonneg (E.fr.r_pos 0).le ENNReal.toReal_nonneg)))
    hp hx
  rw [Real.log_div hMb.ne' hH.ne', hcount, hmarks]
  refine le_trans h (le_of_eq ?_)
  rw [← hPhi]
  push_cast
  rfl

end IsotropicDrift.Proofs.Moments9

end

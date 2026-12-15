/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Root
public import IsotropicDrift.Proofs.Moments7.Geometry
public import IsotropicDrift.Proofs.Moments9.CubeGlue
public import IsotropicDrift.Proofs.Moments9.Env
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The two comparisons on the cubes of the tree (Section 14)

For the top cube `(c, M)` with `r_{b-5} c = x_Q` and `(2M+1) r_{b-5} = R`, `b = k + 5`:

* `mom9_sparse_of_estimate`: e.mom.sparse on the sparse cubes of the tree (closed cubes, marks
  `marks U`, box hulls `H_U`, sets `Ω_h`) from the sparse comparison on open cubes with marked cells
  meeting the open cube `4U`, in the form of `mom_sparse_estimate`;
* `mom9_leaf_of_estimate`: e.mom.leaf on the cells of level `0` from the form of
  `mom_leaf_estimate`.
-/

public section

open Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7
open scoped ENNReal

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The centre and side of the top cube of the tree. -/
private theorem mom9_top_cx_side (p : ConstructionParams d)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) {k : ℕ} {top : (Fin d → ℤ) × ℕ}
    {xQ : Vec d} {R : ℝ} (hc : p.S.r k • latticePoint top.1 = xQ)
    (hside : (2 * (top.2 : ℝ) + 1) * p.S.r k = R) :
    (mom9Frame p.S hL).cx ⟨k + 1, top.1, 2 * top.2 + 1⟩ = xQ ∧
      (mom9Frame p.S hL).side ⟨k + 1, top.1, 2 * top.2 + 1⟩ = R := by
  refine ⟨?_, ?_⟩
  · rw [← hc]
    rfl
  · rw [← hside]
    change ((2 * top.2 + 1 : ℕ) : ℝ) * p.S.r k = _
    push_cast
    rfl

/-- The level, the side ratio of a cube of the tree. -/
private theorem mom9_cube_ratio (p : ConstructionParams d)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) {k : ℕ} {z : Fin d → ℤ}
    {top : (Fin d → ℤ) × ℕ} (htop : top ∈ mom7Top p k z) {i : ℕ} (h1 : 1 ≤ i) (hik : i ≤ k + 1)
    {U : LCube d} (hcell : i < k + 1 → ∃ j, U = (mom9Frame p.S hL).cellCube i j)
    (htopU : i = k + 1 → U = ⟨k + 1, top.1, 2 * top.2 + 1⟩) :
    U.lev = i ∧ 10 ^ 4 * Real.sqrt d ≤ (U.n : ℝ) ∧ U.n ≤ mom7L p.S (i - 1) := by
  have hmem := (mom7_mem_topSet (hierarchy_radius_pos p.S k)).1 htop
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · obtain ⟨j, hj⟩ := hcell h
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [hj, Frame.cellCube_succ, Nat.add_sub_cancel]
    exact ⟨rfl, hL m, le_rfl⟩
  · have hi : i = k + 1 := by omega
    rw [htopU hi, hi, Nat.add_sub_cancel]
    refine ⟨rfl, ?_, hmem.2.2⟩
    change 10 ^ 4 * Real.sqrt d ≤ ((2 * top.2 + 1 : ℕ) : ℝ)
    push_cast
    exact hmem.2.1

/-- **e.mom.sparse on the cubes of the tree.** -/
theorem mom9_sparse_of_estimate (hd : 0 < d) (p : ConstructionParams d) (kit : Kit d)
    (run : Run d) (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d)
    {k : ℕ} {z : Fin d → ℤ} {top : (Fin d → ℤ) × ℕ} (htop : top ∈ mom7Top p k z) {xQ : Vec d}
    {R : ℝ} (hc : p.S.r k • latticePoint top.1 = xQ)
    (hside : (2 * (top.2 : ℝ) + 1) * p.S.r k = R) {CSg CS : ℝ} (hCSg : CSg ≤ CS)
    (Om : ℕ → Set (Vec d))
    (hOm : ∀ h ≤ k, Om h = momOmega (run.state (k + 5) ω).labels h)
    (hf : Continuous (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).f)
    (hopen : ∀ h ≤ k, IsOpen (momOmega (run.state (k + 5) ω).labels h))
    (hest : ∀ h : ℕ, h ≤ k → ∀ (xU : Vec d) (LU : ℝ), 10 ^ 4 * Real.sqrt d ≤ LU →
      LU ≤ p.S.bigL h → cube xU (4 * (LU * p.S.r h)) ⊆ cube xQ (4 * R) →
      ∀ M : Finset (Fin d → ℤ), (M.card : ℝ) ≤ LU / (100 * Real.sqrt d) →
      (∀ q, q ∈ M ↔ momMarked p kit run h q ω ∧
        (momCell (p.S.r h) q ∩ cube xU (4 * (LU * p.S.r h))).Nonempty) →
      ∀ HU : Set (Vec d),
        (∀ x ∈ cubeUnion (fun q : Fin d → ℤ => p.S.r h • latticePoint q)
            (3 * p.S.r h / 4) M,
          compFill (fun q : Fin d → ℤ => p.S.r h • latticePoint q) (3 * p.S.r h / 4) M x ⊆
            HU) →
      ∀ x ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ Om h,
      ∀ y ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ Om h,
        |Real.log ((run.state (k + 5) ω).fields.rho x) -
            Real.log ((run.state (k + 5) ω).fields.rho y)| ≤
          CSg * (1 + (M.card : ℝ)) +
            CSg * (Real.sqrt (p.S.bigL h) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
              (LU * p.S.r h) *
              (avgLpNorm (2 * d : ℕ) (cube xU (4 * (LU * p.S.r h)))
                (fun w => vecEuclideanNorm
                  (ω.b (p.S.m (k + 5)) w - ω.b (p.S.m h) w))).toReal)) :
    let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
    let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
    ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ U : LCube d,
      (i < k + 1 → ∃ j, U = E.fr.cellCube i j) → (i = k + 1 → U = Q) →
      E.fr.scaled 4 U ⊆ E.fr.scaled 4 Q → ¬E.Dense U →
      ∀ x ∈ E.goodSet U, ∀ y ∈ E.goodSet U,
        |E.f x - E.f y| ≤ CS * (1 + (E.m U : ℝ)) +
          CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ p.K.delta1 p.α) ^ 3 *
            E.fr.side U * mom9Dbeta p.S E.fr ω (k + 5) U := by
  intro E Q i hi1 hik U hcell htopU hsub hD x hx y hy
  obtain ⟨hlev, hnlo, hnhi⟩ := mom9_cube_ratio p hL htop hi1 hik hcell htopU
  have hn0 : 0 < U.n := by
    have hs : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    have : (0 : ℝ) < U.n := by linarith only [hnlo, hs]
    exact_mod_cast this
  obtain ⟨h, hh⟩ : ∃ h, h = i - 1 := ⟨_, rfl⟩
  have hhk : h ≤ k := by omega
  have hlevh : U.lev - 1 = h := by rw [hlev, hh]
  have hu : E.fr.u U.lev = p.S.r h := by
    rw [hlev, hh]
    rfl
  have hsideU : E.fr.side U = (U.n : ℝ) * p.S.r h := by
    unfold Frame.side
    rw [hu]
  obtain ⟨hQc, hQs⟩ := mom9_top_cx_side p hL hc hside
  have hQc' : E.fr.cx Q = xQ := hQc
  have hQs' : E.fr.side Q = R := hQs
  have hsubo : cube (E.fr.cx U) (4 * ((U.n : ℝ) * p.S.r h)) ⊆ cube xQ (4 * R) := by
    have h4 := mom9_cube_subset_of_scaled E.fr (by norm_num : (0 : ℝ) < 4) hsub
    rwa [hQc', hQs', hsideU] at h4
  have hcard : ((E.marks U).card : ℝ) ≤ (U.n : ℝ) / (100 * Real.sqrt d) := not_lt.mp hD
  have hiff : ∀ q, q ∈ E.marks U ↔ momMarked p kit run h q ω ∧
      (momCell (p.S.r h) q ∩ cube (E.fr.cx U) (4 * ((U.n : ℝ) * p.S.r h))).Nonempty := by
    intro q
    have hq := mom9_mem_marks_iff E hn0 q
    rwa [hsideU, hu, hlevh] at hq
  have hfill : ∀ x ∈ cubeUnion (fun q : Fin d → ℤ => p.S.r h • latticePoint q)
      (3 * p.S.r h / 4) (E.marks U),
      compFill (fun q : Fin d → ℤ => p.S.r h • latticePoint q) (3 * p.S.r h / 4)
        (E.marks U) x ⊆ E.hullSet U := by
    have hc' : E.center U = fun q : Fin d → ℤ => p.S.r h • latticePoint q := by
      funext q a
      change E.fr.u U.lev * (q a : ℝ) = _
      rw [hu]
      rfl
    have h' : ∀ x ∈ cubeUnion (E.center U) (3 * E.fr.u U.lev / 4) (E.marks U),
        compFill (E.center U) (3 * E.fr.u U.lev / 4) (E.marks U) x ⊆ E.hullSet U :=
      fun x hx => mom9_compFill_subset_hull E U hx
    rwa [hc', hu] at h'
  have hb := hest h hhk (E.fr.cx U) (U.n : ℝ) hnlo
    (by rw [← mom7_L_eq_bigL, hh]; exact_mod_cast hnhi) hsubo (E.marks U) hcard hiff
    (E.hullSet U) hfill
  rw [hOm h hhk] at hb
  have hΩ : E.Ω h = momOmega (run.state (k + 5) ω).labels h := rfl
  have hW : IsOpen ((E.hullSet U)ᶜ ∩ momOmega (run.state (k + 5) ω).labels h) :=
    (mom9_isClosed_hull E U).isOpen_compl.inter (hopen h hhk)
  set S : Set (Vec d) := (E.hullSet U)ᶜ ∩ momOmega (run.state (k + 5) ω).labels h ∩
    cube (E.fr.cx U) (13 / 5 * E.fr.side U) with hS
  have hgood : ∀ w ∈ E.goodSet U, w ∈ closure S := by
    intro w hw
    refine hW.inter_closure ⟨⟨hw.1.2, ?_⟩, ?_⟩
    · have h' := hw.2
      rwa [hlevh, hΩ] at h'
    · rw [mom9_closure_cube E.fr (by norm_num) hn0]
      exact hw.1.1
  have e : (26 : ℝ) / 10 * ((U.n : ℝ) * p.S.r h) = 13 / 5 * E.fr.side U := by
    rw [hsideU]
    ring
  have hDb : mom9Dbeta p.S E.fr ω (k + 5) U =
      (avgLpNorm (2 * d : ℕ) (cube (E.fr.cx U) (4 * ((U.n : ℝ) * p.S.r h)))
        (fun w => vecEuclideanNorm (ω.b (p.S.m (k + 5)) w - ω.b (p.S.m h) w))).toReal := by
    unfold mom9Dbeta mom7Norm
    rw [hsideU, hlevh]
  have hLsqrt : Real.sqrt (p.S.bigL h) = (E.fr.L h : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← mom7_L_eq_bigL, Real.sqrt_eq_rpow]
    rfl
  rw [e, hLsqrt, ← hDb] at hb
  have hbound := mom9_bound_closure hf (S := S)
    (B := CSg * (1 + ((E.marks U).card : ℝ)) +
      CSg * ((E.fr.L h : ℝ) ^ (1 / 2 : ℝ) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
        ((U.n : ℝ) * p.S.r h) * mom9Dbeta p.S E.fr ω (k + 5) U))
    (fun x hx y hy => hb x ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩ y ⟨⟨hy.2, hy.1.1⟩, hy.1.2⟩)
    x (hgood x hx) y (hgood y hy)
  refine hbound.trans ?_
  have hr0 := hierarchy_radius_pos p.S h
  have hA : 0 ≤ 1 + ((E.marks U).card : ℝ) := by positivity
  have hX : 0 ≤ (E.fr.L h : ℝ) ^ (1 / 2 : ℝ) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
      ((U.n : ℝ) * p.S.r h) * mom9Dbeta p.S E.fr ω (k + 5) U := by
    have h2 : 0 ≤ (E.fr.L h : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h3 : 0 ≤ (p.S.r h ^ p.K.delta1 p.α) ^ 3 := pow_nonneg (Real.rpow_nonneg hr0.le _) _
    exact mul_nonneg (mul_nonneg (mul_nonneg h2 h3)
      (mul_nonneg (Nat.cast_nonneg _) hr0.le)) ENNReal.toReal_nonneg
  refine (add_le_add (mul_le_mul_of_nonneg_right hCSg hA)
    (mul_le_mul_of_nonneg_right hCSg hX)).trans (le_of_eq ?_)
  have hr : E.fr.r (i - 1) = p.S.r h := by
    rw [← hh]
    rfl
  have hm : E.m U = (E.marks U).card := rfl
  rw [← hh, hm, hsideU, show E.fr.r h = p.S.r h from rfl]
  ring

/-- **e.mom.leaf on the cells of level `0`.** -/
theorem mom9_leaf_of_estimate (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d) {k : ℕ}
    {top : (Fin d → ℤ) × ℕ} {xQ : Vec d} {R : ℝ} (hc : p.S.r k • latticePoint top.1 = xQ)
    (hside : (2 * (top.2 : ℝ) + 1) * p.S.r k = R) {CL CS : ℝ} (hCL : CL ≤ CS)
    (hf : Continuous (mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)).f)
    (hest : ∀ j : Fin d → ℤ, cube (p.S.r 0 • latticePoint j) (4 * p.S.r 0) ⊆ cube xQ (5 * R) →
      let Q := cube (p.S.r 0 • latticePoint j) (4 * p.S.r 0)
      ∀ x ∈ cube (p.S.r 0 • latticePoint j) (2.6 * p.S.r 0),
      ∀ y ∈ cube (p.S.r 0 • latticePoint j) (2.6 * p.S.r 0),
        |Real.log ((run.state (k + 5) ω).fields.rho x) -
            Real.log ((run.state (k + 5) ω).fields.rho y)| ≤
          CL * (1 +
            p.S.r 0 * (avgLpNorm (2 * d : ℕ) Q
              (fun w => vecEuclideanNorm (ω.b (p.S.m 0) w))).toReal +
            ∑ j ∈ Finset.range (k + 5), p.S.r 0 * (avgLpNorm (2 * d : ℕ) Q
              (fun w => vecEuclideanNorm
                (ω.b (p.S.m (j + 1)) w - ω.b (p.S.m j) w))).toReal)) :
    let E := mom9Env p kit run (mom9Frame p.S hL) ω (k + 5)
    let Q : LCube d := ⟨k + 1, top.1, 2 * top.2 + 1⟩
    ∀ u : Fin d → ℤ, E.fr.scaled 4 (E.fr.cellCube 0 u) ⊆ E.fr.scaled 4 Q →
      ∀ x ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
      ∀ y ∈ E.fr.scaled (13 / 5) (E.fr.cellCube 0 u),
        |E.f x - E.f y| ≤ CS * (1 + E.fr.r 0 * mom9Beta0 p.S E.fr ω (E.fr.cellCube 0 u) +
          ∑ j ∈ Finset.range (k + 5),
            E.fr.r 0 * mom9G p.S E.fr ω j (E.fr.cellCube 0 u)) := by
  intro E Q u hsub x hx y hy
  obtain ⟨U, hU⟩ : ∃ U, U = E.fr.cellCube 0 u := ⟨_, rfl⟩
  rw [← hU] at hsub hx hy ⊢
  have hUn : 0 < U.n := by
    rw [hU]
    exact Nat.one_pos
  obtain ⟨hQc, hQs⟩ := mom9_top_cx_side p hL hc hside
  have hQc' : E.fr.cx Q = xQ := hQc
  have hQs' : E.fr.side Q = R := hQs
  have hcx : E.fr.cx U = p.S.r 0 • latticePoint u := by
    rw [hU]
    funext a
    exact E.fr.cx_cellCube 0 u a
  have hsd : E.fr.side U = p.S.r 0 := by
    rw [hU]
    exact E.fr.side_cellCube 0 u
  have hR0 : 0 ≤ R := by
    rw [← hside]
    have := hierarchy_radius_pos p.S k
    positivity
  have hsubo : cube (p.S.r 0 • latticePoint u) (4 * p.S.r 0) ⊆ cube xQ (5 * R) := by
    have h4 := mom9_cube_subset_of_scaled E.fr (by norm_num : (0 : ℝ) < 4) hsub
    rw [hQc', hQs', hcx, hsd] at h4
    refine h4.trans (Set.pi_mono fun i _ => Ioo_subset_Ioo ?_ ?_)
    · linarith only [hR0]
    · linarith only [hR0]
  have hb := hest u hsubo
  have hcl : ∀ w ∈ E.fr.scaled (13 / 5) U,
      w ∈ closure (cube (p.S.r 0 • latticePoint u) (2.6 * p.S.r 0)) := by
    intro w hw
    have e : (2.6 : ℝ) * p.S.r 0 = 13 / 5 * E.fr.side U := by
      rw [hsd]
      norm_num
    rw [e, ← hcx, mom9_closure_cube E.fr (by norm_num) hUn]
    exact hw
  have hbound := mom9_bound_closure hf
    (S := cube (p.S.r 0 • latticePoint u) (2.6 * p.S.r 0)) hb x (hcl x hx) y (hcl y hy)
  refine hbound.trans ?_
  have hB : mom9Beta0 p.S E.fr ω U =
      (avgLpNorm (2 * d : ℕ) (cube (p.S.r 0 • latticePoint u) (4 * p.S.r 0))
        (fun w => vecEuclideanNorm (ω.b (p.S.m 0) w))).toReal := by
    unfold mom9Beta0 mom7Norm
    rw [hcx, hsd]
  have hGj : ∀ j, mom9G p.S E.fr ω j U =
      (avgLpNorm (2 * d : ℕ) (cube (p.S.r 0 • latticePoint u) (4 * p.S.r 0))
        (fun w => vecEuclideanNorm (ω.b (p.S.m (j + 1)) w - ω.b (p.S.m j) w))).toReal := by
    intro j
    unfold mom9G mom7Norm mom7Delta
    rw [hcx, hsd]
  rw [hB, show E.fr.r 0 = p.S.r 0 from rfl]
  simp only [hGj]
  refine mul_le_mul_of_nonneg_right hCL ?_
  have hr0 := (hierarchy_radius_pos p.S 0).le
  exact add_nonneg (add_nonneg zero_le_one (mul_nonneg hr0 ENNReal.toReal_nonneg))
    (Finset.sum_nonneg fun _ _ => mul_nonneg hr0 ENNReal.toReal_nonneg)

end IsotropicDrift.Proofs.Moments9

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CostInst
public import IsotropicDrift.Proofs.Moments8.Norms
public import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments8.ScaleSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The cost of the realized tree for the drift of a realization (Section 14)

* `mom8Frame`: the frame `r_h`, `L_h = r_{h+1}/r_h` of the construction scales, available at a large
  base exponent (`mom8_ratio_large`);
* `mom8_ratio_mono`: the ratios `L_h` are nondecreasing;
* **Property G** `mom8_muc_monotone` (Section 14, "this sequence is nondecreasing"):
  `μ_0 = C_S`, `μ_i = C_S L_{i-1}^{1/2} r_{i-1}^{3δ₁}`; `mom8_muc_eq` identifies it with `mom7Mu`;
* `mom8_cost_bound`: `cost_bound` (e.mom.cost) with the norms of `Norms.lean` for the drift of a
  realization. The hypotheses `hG`, `hμmono`, `hψ`, `hnorm`, `htri` are discharged; what remains
  are the two comparisons `e.mom.sparse` and `e.mom.leaf`, the two bounds of Step 2, and the
  requirements on the tree.
-/

public section

open PDE Set Finset

namespace IsotropicDrift.Moments8

open IsotropicDrift.Moments7 IsotropicDrift.Construction IsotropicDrift.Proofs.Moments6

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- The frame of the construction scales. -/
@[expose] noncomputable def mom8Frame (S : ScaleParameters K α)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L S h : ℝ)) : Frame d where
  r := S.r
  L := mom7L S
  r_pos := hierarchy_radius_pos S
  r_succ h := (mom7_L_mul S h).symm
  L_odd _ := (by decide : Odd 3).pow
  L_large := hL

/-- At a large base exponent every ratio `L_h` is at least `10⁴√d`, so the frame exists. -/
theorem mom8_ratio_large (K : DimensionalConstants d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L S h : ℝ) := by
  have hτ := mom_tau_pos K hα
  obtain ⟨N, hN⟩ := mom8_scale_exp K hα (B := 0) (c := Real.log (10 ^ 4 * Real.sqrt d))
    (κ := K.tau α / 2) (by positivity)
  refine ⟨N, fun S hS h => ?_⟩
  have h1 := hN S hS (h + 1) (by omega)
  rw [Nat.add_sub_cancel, zero_mul, zero_add] at h1
  rw [mom7_L_eq_bigL]
  exact (Real.le_exp_log _).trans (h1.trans (mom_ratio_lower S hα h))

/-- The increments `m_{h+1} - m_h` are nondecreasing, so the ratios `L_h` are. -/
theorem mom8_ratio_mono (S : ScaleParameters K α) (n : ℕ) : mom7L S n ≤ mom7L S (n + 1) := by
  have hτ := mom_tau_pos K S.one_lt_alpha
  have hstep (j : ℕ) : S.m (j + 1) = S.m j + ⌈K.tau α / 2 * (S.m j : ℝ)⌉₊ := by
    have h : S.m (j + 1) = ⌈(1 + K.tau α / 2) * (S.m j : ℝ)⌉₊ := by
      unfold ScaleParameters.m
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, ScaleParameters.mShifted]
    rw [h, one_add_mul, add_comm, Nat.ceil_add_natCast (by positivity), add_comm]
  have hm : S.m n ≤ S.m (n + 1) := by rw [hstep n]; exact Nat.le_add_right _ _
  have hceil : ⌈K.tau α / 2 * (S.m n : ℝ)⌉₊ ≤ ⌈K.tau α / 2 * (S.m (n + 1) : ℝ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  unfold mom7L
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := hstep n
  have h2 : S.m (n + 1 + 1) = S.m (n + 1) + ⌈K.tau α / 2 * (S.m (n + 1) : ℝ)⌉₊ := hstep (n + 1)
  omega

/-- A frame with the radii of the construction has its ratios. -/
theorem mom8_frame_L (F : Frame d) (S : ScaleParameters K α) (hF : ∀ h, F.r h = S.r h) (h : ℕ) :
    F.L h = mom7L S h := by
  have h1 := F.r_succ h
  rw [hF, hF, ← mom7_L_mul S h] at h1
  exact_mod_cast (mul_right_cancel₀ (hierarchy_radius_pos S h).ne' h1).symm

/-- The weights `μ_i` of `cost_bound` are those of `Φ`. -/
theorem mom8_muc_eq (E : Env d) (S : ScaleParameters K α) (hF : ∀ h, E.fr.r h = S.r h)
    (CS : ℝ) (i : ℕ) : E.muc CS (K.delta1 α) i = mom7Mu S CS i := by
  unfold Env.muc mom7Mu
  split_ifs with h
  · rfl
  · rw [mom8_frame_L E.fr S hF, hF,
      show 3 * K.delta1 α = K.delta1 α * (3 : ℕ) by push_cast; ring,
      Real.rpow_mul_natCast (hierarchy_radius_pos S _).le]

/-- **Property G** (Section 14): `μ_0 = C_S`,
`μ_i = C_S L_{i-1}^{1/2} r_{i-1}^{3δ}` is nondecreasing, for `C_S ≥ 0` and `δ ≥ 0`. -/
theorem mom8_muc_monotone (E : Env d) (S : ScaleParameters K α) (hF : ∀ h, E.fr.r h = S.r h)
    {CS δ : ℝ} (hCS : 0 ≤ CS) (hδ : 0 ≤ δ) : Monotone (E.muc CS δ) := by
  have hr1 (n : ℕ) : 1 ≤ E.fr.r n := by rw [hF]; exact hierarchy_radius_one_le S n
  have hL1 (n : ℕ) : (1 : ℝ) ≤ E.fr.L n := by
    rw [mom8_frame_L E.fr S hF]; exact_mod_cast mom7_one_le_L S n
  have hpow (n : ℕ) : 1 ≤ (E.fr.r n ^ δ) ^ 3 := one_le_pow₀ (Real.one_le_rpow (hr1 n) hδ)
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero =>
    have h0 : E.muc CS δ 0 = CS := ite_eq_left rfl
    rw [h0, Env.muc_succ]
    have h1 : 1 ≤ (E.fr.L 0 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (hL1 0) (by norm_num)
    exact (le_mul_of_one_le_right hCS h1).trans
      (le_mul_of_one_le_right (mul_nonneg hCS (zero_le_one.trans h1)) (hpow 0))
  | succ n =>
    rw [Env.muc_succ, Env.muc_succ]
    have hL : (E.fr.L n : ℝ) ≤ E.fr.L (n + 1) := by
      rw [mom8_frame_L E.fr S hF, mom8_frame_L E.fr S hF]
      exact_mod_cast mom8_ratio_mono S n
    have hr : E.fr.r n ≤ E.fr.r (n + 1) := by
      rw [hF, hF]; exact hierarchy_radius_mono S (Nat.le_succ n)
    have h1 : (E.fr.L n : ℝ) ^ (1 / 2 : ℝ) ≤ (E.fr.L (n + 1) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hL (by norm_num)
    have h2 : (E.fr.r n ^ δ) ^ 3 ≤ (E.fr.r (n + 1) ^ δ) ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans (hr1 n)) _)
        (Real.rpow_le_rpow (zero_le_one.trans (hr1 n)) hr hδ) 3
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCS) h2
      (zero_le_one.trans (hpow n))
      (mul_nonneg hCS (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- **e.mom.cost** for the drift of a realization (Section 14), `C_T = C_T(d)`:
`cost_bound` with `G j U = ‖Δ_j‖_{L̲^{2d}(4U)}`, `Dβ U = ‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}` and
`β0 u = ‖b_{m_0}‖_{L̲^{2d}(4u)}`, for an environment whose scales are those of the construction and
whose weights `ψ` are the printed sums of these norms. -/
theorem mom8_cost_bound (hd : 1 ≤ d) :
    ∃ CT : ℝ, 1 ≤ CT ∧ ∀ (K : DimensionalConstants d) (α : ℝ) (S : ScaleParameters K α)
      (E : Env d) (C : Choice d) (R : Root d) (b : ℕ) (Lam : ℝ) (ω : Realization d)
      (CS δ M A : ℝ),
      InRealizationSpace Lam ω → (∀ h, E.fr.r h = S.r h) →
      (∀ h u, E.ψ h u = mom8Psi E.fr S ω b h u) →
      RootOK E R → Admissible E C R → Antitone E.Ω → Continuous E.f → R.I < b → 1 ≤ CS →
      0 ≤ δ →
      (∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ¬E.Dense U →
        E.osc (E.goodSet U) ≤ CS * (1 + (E.m U : ℝ)) +
          CS * (E.fr.L (i - 1) : ℝ) ^ (1 / 2 : ℝ) * (E.fr.r (i - 1) ^ δ) ^ 3 * E.fr.side U *
            mom8Dbeta E.fr S ω b U) →
      (∀ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u) ≤
        CS * (1 + E.fr.r 0 * mom8Beta0 E.fr S ω u +
          ∑ j ∈ Finset.range b, E.fr.r 0 * mom8G E.fr S ω j u)) →
      |E.f R.pobs| = M → |E.f R.xA| ≤ A →
      M - A ≤ CS * (∑ i ∈ range (R.I + 1), ((E.Q C R i).card : ℝ)) +
        5 ^ d * CS * (∑ h ∈ range R.I, ((E.Bset C R h).card : ℝ)) +
        ((∑ k ∈ range R.I, (((k + 1 : ℕ) : ℝ) + 1) * CT ^ (k + 1) * E.muc CS δ (k + 1) *
            E.Xc C R (mom8G E.fr S ω) (k + 1)) +
          ((R.I : ℝ) + 1) * CT ^ R.I * E.muc CS δ R.I * E.Yc C R (mom8G E.fr S ω) b R.I +
          CS * ∑ u ∈ E.Q C R 0, E.fr.r 0 * mom8Beta0 E.fr S ω u) := by
  obtain ⟨CT, hCT, hcost⟩ := Env.cost_bound (d := d) hd
  refine ⟨CT, hCT, ?_⟩
  intro K α S E C R b Lam ω CS δ M A hω hF hψ hR hA hΩ hf hb hCS hδ hsparse hleaf hM hAn
  have hd0 : 0 < d := by omega
  refine hcost E C R b (mom8G E.fr S ω) (mom8Dbeta E.fr S ω b) (mom8Beta0 E.fr S ω) CS δ M A
    hR hA hΩ hf hb hCS (mom8_G_nonneg _ S ω)
    (mom8_muc_monotone E S hF (zero_le_one.trans hCS) hδ) hψ ?_ hsparse ?_ hleaf hM hAn
  · intro i hi U hU j _
    obtain ⟨hlev, _, h20⟩ := Env.cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
    exact mom8_overlap hd0 E.fr S hω i j U hlev (by omega)
  · intro i hi1 hiI U hU
    obtain ⟨hlev, _, h20⟩ := Env.cube_n_facts hR hi1 hiI hU
    have h := mom8_triangle hd0 E.fr S hω b U (by omega) (by omega : U.lev - 1 ≤ b)
    rw [hlev] at h
    exact h

end IsotropicDrift.Moments8

end

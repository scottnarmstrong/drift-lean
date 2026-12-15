/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Chain
public import IsotropicDrift.Proofs.Moments9.Region
public import IsotropicDrift.Proofs.Moments2.Omega
public import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Moments2.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The environment of the tree for the run of the construction (Section 14)

* `mom9Frame`: the scales `r_h`, `L_h = r_{h+1}/r_h` of the construction as a `Frame`; the ratios
  are at least `10⁴√d` at a large base exponent (`mom9_scale_frame`);
* `mom9Env`: `f = log ρ_b`, the marks `J_q` (`momMarked`), the sets `Ω_k` of the hierarchy
  `ℋ_b` (`momOmega`), and `ψ_U(u) = ∑_{j=h}^{b-1} r_h ‖Δ_j‖_{L̲^{2d}(4u)}`;
* `mom9G`, `mom9Dbeta`, `mom9Beta0`: the norms `‖Δ_j‖_{L̲^{2d}(4U)}`,
  `‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}` and `‖b_{m_0}‖_{L̲^{2d}(4u)}`;
* property (C) of the tree: `mom9_env_antitone` (`Ω_{k'} ⊆ Ω_k`), `mom9_env_continuous`
  (continuity of `f`), and the volume bound `mom9_env_volume` (Section 14).
-/

public section

open MeasureTheory Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- **The ratios are large** at a large base exponent: `L_h ≥ 10⁴√d`. -/
theorem mom9_scale_frame (K : DimensionalConstants d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase → ∀ h,
      10 ^ 4 * Real.sqrt d ≤ (mom7L S h : ℝ) := by
  have hτ := mom_tau_pos K hα
  set C : ℝ := 10 ^ 4 * Real.sqrt d with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨⌈2 * C / K.tau α⌉₊, fun S hS h => ?_⟩
  have hr := hierarchy_radius_pos S h
  have hlow : S.r h ^ (K.tau α / 2) ≤ (mom7L S h : ℝ) := by
    rw [mom7_L_eq_bigL]
    exact mom_ratio_lower S hα h
  refine le_trans ?_ hlow
  have hm := mom7_m_lower S h
  have hlog := mom7_m_le_log S h
  have hbase : 2 * C / K.tau α ≤ (S.m h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show _ ≤ S.m h by omega))
  rw [div_le_iff₀ hτ] at hbase
  have h1 : (S.m h : ℝ) * (K.tau α / 2) ≤ Real.log (S.r h) * (K.tau α / 2) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  rw [Real.rpow_def_of_pos hr]
  have h2 := Real.add_one_le_exp (Real.log (S.r h) * (K.tau α / 2))
  linarith only [hbase, h1, h2]

/-- The scales of the construction. -/
@[expose] noncomputable def mom9Frame (S : ScaleParameters K α)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L S h : ℝ)) : Frame d where
  r := S.r
  L := mom7L S
  r_pos := hierarchy_radius_pos S
  r_succ h := (mom7_L_mul S h).symm
  L_odd h := by
    unfold mom7L
    exact (by decide : Odd 3).pow
  L_large := hL

/-- `‖Δ_j‖_{L̲^{2d}(4U)}`. -/
@[expose] noncomputable def mom9G (S : ScaleParameters K α) (F : Frame d) (ω : Realization d)
    (j : ℕ) (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) (mom7Delta S ω j)

/-- `‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}`, `h` the level below `U`. -/
@[expose] noncomputable def mom9Dbeta (S : ScaleParameters K α) (F : Frame d) (ω : Realization d)
    (b : ℕ) (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) (fun y => ω.b (S.m b) y - ω.b (S.m (U.lev - 1)) y)

/-- `‖b_{m_0}‖_{L̲^{2d}(4U)}`. -/
@[expose] noncomputable def mom9Beta0 (S : ScaleParameters K α) (F : Frame d) (ω : Realization d)
    (U : LCube d) : ℝ :=
  mom7Norm (F.cx U) (4 * F.side U) (ω.b (S.m 0))

/-- The environment of the tree at the date `b`. -/
@[expose] noncomputable def mom9Env (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (F : Frame d) (ω : Realization d) (b : ℕ) : Env d where
  fr := F
  f x := Real.log ((run.state b ω).fields.rho x)
  marked h q := momMarked p kit run h q ω
  Ω k := momOmega (run.state b ω).labels k
  ψ h u := ∑ j ∈ Finset.Ico h b, F.r h * mom9G p.S F ω j (F.cellCube h u)

/-- Property (C): `Ω_{k'} ⊆ Ω_k` for `k ≤ k'`. -/
theorem mom9_env_antitone (p : ConstructionParams d) (kit : Kit d) (run : Run d) (F : Frame d)
    (ω : Realization d) (b : ℕ) : Antitone (mom9Env p kit run F ω b).Ω :=
  fun _ _ h => momOmega_anti _ h

/-- Property (C): `f = log ρ_b` is continuous when `ρ_b` is continuous and positive. -/
theorem mom9_env_continuous (p : ConstructionParams d) (kit : Kit d) (run : Run d) (F : Frame d)
    (ω : Realization d) (b : ℕ) (hc : Continuous (run.state b ω).fields.rho)
    (hpos : ∀ x, 0 < (run.state b ω).fields.rho x) :
    Continuous (mom9Env p kit run F ω b).f :=
  hc.log fun x => (hpos x).ne'

/-- The volume bound of Section 14 for the construction, at a large base exponent. -/
theorem mom9_env_volume (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ p : ConstructionParams d, ∀ _ : p.K = K, ∀ _ : p.α = α, N ≤ p.S.mBase →
      ∀ (kit : Kit d) (run : Run d) (F : Frame d), F.r = p.S.r →
      ∀ (ω : Realization d) (b : ℕ), IsAdmissibleHierarchy p.S b (run.state b ω).labels →
      ∀ k, Mom9Volume (mom9Env p kit run F ω b) k := by
  obtain ⟨N, hN⟩ := mom_volume_bound_threshold (K := K) hd hα
  refine ⟨N, fun p hK hA hm kit run F hF ω b hH k y s h1 h2 => ?_⟩
  subst hK hA
  change F.r k / 4 ≤ s at h1
  change s ≤ F.r k at h2
  rw [hF] at h1 h2
  exact hN p.S hm b _ hH k y s h1 h2

/-- `μ_i` of the frame is `μ_i` of the construction. -/
theorem mom9_muc_eq (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (ω : Realization d) (b : ℕ) (CS : ℝ) :
    (mom9Env p kit run (mom9Frame p.S hL) ω b).muc CS (p.K.delta1 p.α) = mom7Mu p.S CS := by
  funext i
  unfold Env.muc mom7Mu
  split_ifs
  · rfl
  change CS * (mom7L p.S (i - 1) : ℝ) ^ (1 / 2 : ℝ) *
      (p.S.r (i - 1) ^ p.K.delta1 p.α) ^ 3 = _
  rw [← Real.rpow_mul_natCast (hierarchy_radius_pos p.S _).le]
  congr 2
  push_cast
  ring

end IsotropicDrift.Proofs.Moments9

end

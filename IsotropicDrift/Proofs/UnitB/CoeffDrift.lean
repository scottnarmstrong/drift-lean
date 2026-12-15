/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Foundations.RoughDrift.Exponents
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Proofs.UnitB.CoeffTheta
import IsotropicDrift.Proofs.UpdateLinear.CoeffBound

/-!
# The drift `F = θ_γ e'_t` of the unit-trace problem: integrability and `(T2)`, `(T3)` (Section 13)

* `drift_memLp`: each component of `F` lies in `L^{2d}(W)` for a bounded `W` ("`F ∈ L^{2d}(W)`",
  Section 13), from `∇ρ', ∇h' ∈ L^{2d}_loc`, `b_m ∈ L^{2d}_loc`, boundedness of `a` and continuity of
  `ρ'`, and `0 ≤ θ_γ ≤ 1`.
* `T2_real`: the ENNReal statement `(T2)` as the real inequality read by the unit-trace theorem.
* `T3_ae`: the first clause of `(T3)` for the drift.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal
open PDE IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Components of `e'_t` are `L^{2d}` on every compact set (Section 13). -/
theorem eNew_memLp (c : RepairCtx d) (n : ℕ) (hΛ : 1 ≤ c.p.Lam)
    (hω : InRealizationSpace c.p.Lam c.ω) (hρc : Continuous (c.upd n).rho)
    (hρW : IsW1pLocWithGrad (2 * d : ℕ) (c.upd n).rho (c.upd n).drho)
    (hhW : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (c.upd n).h x i j) ((c.upd n).dh i j))
    {K : Set (Vec d)} (hK : IsCompact K) (j : Fin d) :
    MemLp (fun x => c.eNew n x j) (2 * d : ℕ) (volume.restrict K) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hμ : volume.restrict K ≤ (volume : Measure (Vec d)) := Measure.restrict_le_self
  have hell : ∀ᵐ x ∂(volume.restrict K), IsEllipticMatrix 1 c.p.Lam (c.ω.a x) := by
    filter_upwards [ae_mono hμ hω.2.1] with x hx
    exact ⟨one_pos, hΛ, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
  have hdr (k : Fin d) : MemLp (fun x => (c.upd n).drho x k) (2 * d : ℕ) (volume.restrict K) :=
    hρW.2.2 K hK k
  have ham (k : Fin d) : AEStronglyMeasurable (fun x => c.ω.a x k j) (volume.restrict K) :=
    (continuous_apply j).comp_aestronglyMeasurable
      ((continuous_apply k).comp_aestronglyMeasurable (hω.1.mono_measure hμ))
  -- the term `aᵗ ∇ρ'`
  have h1 : MemLp (fun x => matVecMul (c.ω.a x).transpose ((c.upd n).drho x) j) (2 * d : ℕ)
      (volume.restrict K) := by
    have : (fun x => matVecMul (c.ω.a x).transpose ((c.upd n).drho x) j) =
        fun x => ∑ k, c.ω.a x k j * (c.upd n).drho x k := funext fun x => rfl
    rw [this]
    refine memLp_finsetSum _ fun k _ => ?_
    refine (hdr k).of_le_mul (c := c.p.Lam) ((ham k).mul (hdr k).aestronglyMeasurable) ?_
    filter_upwards [hell] with x hx
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact abs_entry_le_of_isElliptic hx k j
  -- the term `ρ' b_m`
  have h2 : MemLp (fun x => (c.upd n).rho x * c.ω.b (c.p.S.m (n + 1)) x j) (2 * d : ℕ)
      (volume.restrict K) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hρc.continuousOn
    have hb := hω.2.2 (c.p.S.m (n + 1)) K hK j
    refine hb.of_le_mul (c := M) (hρc.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hKm] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  -- the term `∇·h'`
  have h3 : MemLp (fun x => ∑ i, (c.upd n).dh i j x i) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum _ fun i _ => (hhW i j).2.2 K hK i
  have := (h1.add h2).sub h3
  exact this

/-- **(A4)**: each component of `F = θ_γ e'_t` is in `L^{2d}(W)` for bounded `W` (Section 13). -/
theorem drift_memLp (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} {W : Set (Vec d)}
    (hW : Bornology.IsBounded W) (hΛ : 1 ≤ c.p.Lam) (hω : InRealizationSpace c.p.Lam c.ω)
    (hρc : Continuous (c.upd n).rho)
    (hρW : IsW1pLocWithGrad (2 * d : ℕ) (c.upd n).rho (c.upd n).drho)
    (hhW : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (c.upd n).h x i j) ((c.upd n).dh i j))
    (hfin : γ.ancestry.Finite) (hrad : ∀ α ∈ γ.ancestry, 0 < α.radius) (i : Fin d) :
    MemLp (fun x => (c.theta n γ x • c.eNew n x) i) (2 * d : ℕ) (volumeOn W) := by
  have hK : IsCompact (closure W) := hW.isCompact_closure
  have he : MemLp (fun x => c.eNew n x i) (2 * d : ℕ) (volumeOn W) :=
    (eNew_memLp c n hΛ hω hρc hρW hhW hK i).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  refine he.of_le_mul (c := 1)
    ((continuous_theta c n hfin).aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  have hθ := theta_mem_Icc c n hfin hrad x
  change ‖c.theta n γ x * c.eNew n x i‖ ≤ 1 * ‖c.eNew n x i‖
  rw [norm_mul, one_mul, Real.norm_eq_abs (c.theta n γ x), abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

private theorem driftExponent_nat' : driftExponent d = (2 * d : ℕ) := by
  rw [driftExponent, ← ENNReal.ofReal_natCast]
  push_cast
  ring_nf

/-- **(A6)**: `(T2)` as the real inequality `T^{1/2} ‖F‖_{L^{2d}(W_γ^ext)} ≤ 2 ε L^{-5/4}`. -/
theorem T2_real (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (h : c.T2 n γ)
    (hT : 0 < c.p.S.r (n + 1))
    (hb : 0 ≤ 2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) :
    c.p.S.r (n + 1) ^ (1 / 2 : ℝ) *
      (eLpNorm (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (driftExponent d)
        (volumeOn (coreExterior γ))).toReal ≤
      2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
  rw [driftExponent_nat']
  have ha : 0 < c.p.S.r (n + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
  unfold RepairCtx.T2 at h
  set X := eLpNorm (fun x => vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
    (volume.restrict (coreExterior γ)) with hX
  have hXtop : X ≠ ⊤ := by
    intro hXt
    rw [hXt, ENNReal.mul_top (by simpa using ha)] at h
    exact absurd h (by simp)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb] at this

/-- **(A7)**: `(T3)`, first clause: `θ_γ e'_t = 0` a.e. on `W_γ^ext ∩ 𝒦_n`. -/
theorem drift_eq_zero_obstacle (c : RepairCtx d) (n : ℕ) {γ : GroupBall d} (h : c.T3 n γ) :
    ∀ᵐ x ∂volumeOn (coreExterior γ ∩ oldObstacle c.p (c.st n).labels),
      c.theta n γ x • c.eNew n x = 0 :=
  h.1

end IsotropicDrift.Construction

end

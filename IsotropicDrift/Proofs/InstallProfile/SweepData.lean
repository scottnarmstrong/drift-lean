/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Proofs.InstallProfile.Components
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The conclusions of `p.sweep` in integral form

The facts about the sweep set `W_A` and the swept current used in Section 13:
`J` vanishes a.e. on `U' ∩ B` off `W_A`, and the bounds of `p.sweep`(ii) hold on every union
of components of `W_A`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The sweep set is open. -/
theorem installProfile_isOpen_sweepSet (n : ℕ) (Us : Set (Label d)) (VA : Set (Vec d)) :
    IsOpen (sweepSet n Us VA) := by
  refine isOpen_biUnion fun β _ => isOpen_iUnion fun _ => ?_
  unfold sweepBall
  split_ifs
  · exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  · exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const

private theorem installProfile_isOpen_ballsSet (Bs : Set (Label d)) : IsOpen (ballsSet Bs) :=
  isOpen_biUnion fun _ _ =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const

private theorem installProfile_isPreconnected_eBall (c : Vec d) (r : ℝ) :
    IsPreconnected (eBall c r) := by
  rcases le_or_gt r 0 with h | h
  · have e : eBall c r = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      exact absurd ((vecEuclideanNorm_nonneg (y - c)).trans_lt hy) (not_lt.mpr h)
    rw [e]
    exact isPreconnected_empty
  · have e : eBall c r = euclideanBall c r :=
      Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt h).symm
    rw [e]
    exact (convex_euclideanBall _ _).isPreconnected

/-- A point of `W_A` lies on a component of `V` through a point of `V ∩ B̄`. -/
theorem installProfile_sweep_component {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ : ℝ}
    {J : Vec d → Vec d} {VA : Set (Vec d)} (hVA : IsActiveUnion Us Vs x₀ ρ J VA)
    {y : Vec d} (hy : y ∈ VA) :
    y ∈ ballsSet Vs ∧ ∃ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ),
      connectedComponentIn (ballsSet Vs) y = connectedComponentIn (ballsSet Vs) x := by
  obtain ⟨F, hF, _, rfl⟩ := hVA
  obtain ⟨C, hC, hyC⟩ := hy
  obtain ⟨x, hx, rfl⟩ := hF C hC
  exact ⟨connectedComponentIn_subset _ _ hyC, x, hx, (connectedComponentIn_eq hyC).symm⟩

/-- **The inactive components** (Section 13): `J = 0` a.e. on
`(U' ∩ B) ∖ W_A`. -/
theorem installProfile_inactive {n : ℕ} {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ : ℝ}
    {J : Vec d → Vec d} {VA : Set (Vec d)} (hVA : IsActiveUnion Us Vs x₀ ρ J VA)
    (hUV : ballsSet Us ⊆ ballsSet Vs) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ eBall x₀ ρ → y ∈ ballsSet Us →
      y ∉ sweepSet n Us VA → J y = 0 := by
  -- points of `U ∩ V_A` lie in `W_A`
  have hUW : ∀ y ∈ ballsSet Us, y ∈ VA → y ∈ sweepSet n Us VA := by
    intro y hyU hyA
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hyU
    have hβU : eBall β.center β.radius ⊆ ballsSet Us := fun z hz =>
      mem_iUnion₂.mpr ⟨β, hβ, hz⟩
    have hβA : eBall β.center β.radius ⊆ VA := by
      obtain ⟨F, hF, _, rfl⟩ := hVA
      obtain ⟨C, hC, hyC⟩ := hyA
      obtain ⟨x, _, rfl⟩ := hF C hC
      refine fun z hz => mem_sUnion.mpr ⟨_, hC, ?_⟩
      have h := (installProfile_isPreconnected_eBall β.center β.radius
        ).subset_connectedComponentIn hyβ (hβU.trans hUV)
      rw [connectedComponentIn_eq hyC]
      exact h hz
    refine mem_iUnion₂.mpr ⟨β, hβ, mem_iUnion.mpr ⟨hβA, ?_⟩⟩
    have hr : 0 < β.radius := (vecEuclideanNorm_nonneg (y - β.center)).trans_lt hyβ
    have hμ : 0 ≤ muStage d n := by
      unfold muStage
      positivity
    unfold sweepBall
    split_ifs
    · change vecEuclideanNorm (y - β.center) < 1.25 / 1.10 * β.radius
      have h : vecEuclideanNorm (y - β.center) < β.radius := hyβ
      exact h.trans_le (le_mul_of_one_le_left hr.le (by norm_num))
    · change vecEuclideanNorm (y - β.center) < (1 + muStage d n / 4) * β.radius
      have h : vecEuclideanNorm (y - β.center) < β.radius := hyβ
      exact h.trans_le (le_mul_of_one_le_left hr.le (le_add_of_nonneg_right (by positivity)))
  -- the components of `U` carrying such points carry no current
  let 𝒞 : Set (Set (Vec d)) := connectedComponentIn (ballsSet Us) ''
    {y | y ∈ eBall x₀ ρ ∧ y ∈ ballsSet Us ∧ y ∉ VA}
  have h𝒞 : 𝒞 ⊆ components (ballsSet Us) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2.1, rfl⟩
  obtain ⟨hcount, -⟩ := installProfile_components_facts
    (installProfile_isOpen_ballsSet Us) h𝒞
  have hnull : ∀ C ∈ 𝒞, volume {z | z ∈ C ∧ J z ≠ 0} = 0 := by
    rintro _ ⟨y, ⟨hyB, hyU, hyA⟩, rfl⟩
    by_contra hne
    apply hyA
    have hyV : y ∈ ballsSet Vs ∩ closure (eBall x₀ ρ) := ⟨hUV hyU, subset_closure hyB⟩
    have hact : IsActiveComponent Us Vs J y :=
      ⟨y, hyU, connectedComponentIn_mono y hUV, pos_iff_ne_zero.mpr hne⟩
    obtain ⟨F, _, hF, rfl⟩ := hVA
    exact mem_sUnion.mpr ⟨_, hF y hyV hact, mem_connectedComponentIn (hUV hyU)⟩
  have h := (measure_biUnion_null_iff hcount).mpr hnull
  refine measure_mono_null (fun y hy => ?_) h
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hy
  obtain ⟨hyB, hyU, hyW, hJ⟩ := hy
  have hyA : y ∉ VA := fun hA => hyW (hUW y hyU hA)
  exact mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ ⟨hyB, hyU, hyA⟩,
    mem_connectedComponentIn hyU, hJ⟩

/-- The `L^q` bound of `p.sweep`(ii) as a bound of integrals, for a finite exponent. -/
theorem installProfile_lintegral_of_eLpNorm_le {S T : Set (Vec d)} {f g : Vec d → ℝ} {q : ℕ}
    (hq : q ≠ 0) (hf : AEStronglyMeasurable f (volume.restrict S))
    (hg : AEStronglyMeasurable g (volume.restrict T)) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f q (volume.restrict S) ≤
      ENNReal.ofReal M * eLpNorm g q (volume.restrict T)) :
    ∫⁻ y in S, ‖f y‖ₑ ^ (q : ℝ) ≤
      ENNReal.ofReal (M ^ (q : ℝ)) * ∫⁻ y in T, ‖g y‖ₑ ^ (q : ℝ) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hg, ENNReal.toReal_natCast] at h
  have h' := ENNReal.rpow_le_rpow h hqr.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hqr.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hM hqr.le] at h'
  exact h'

/-- A bound `ℓ ‖f‖_{L̲^q(S)} ≤ A` as a bound of the integral of `|f|^q`. -/
theorem installProfile_lintegral_of_avg {S : Set (Vec d)} {f : Vec d → ℝ} {q : ℕ}
    (hq : q ≠ 0) (hf : AEStronglyMeasurable f (volume.restrict S)) (hS0 : volume S ≠ 0)
    (hSt : volume S ≠ ⊤) {ℓ A : ℝ} (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (h : ENNReal.ofReal ℓ * avgLpNorm q S f ≤ ENNReal.ofReal A) :
    ∫⁻ y in S, ‖f y‖ₑ ^ (q : ℝ) ≤
      ENNReal.ofReal ((A / ℓ) ^ (q : ℝ)) * volume S := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqt : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have havg : avgLpNorm q S f ≤ ENNReal.ofReal (A / ℓ) := by
    have h0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ).ne'
    rw [ENNReal.ofReal_div_of_pos hℓ, ENNReal.le_div_iff_mul_le (Or.inl h0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have hm : AEStronglyMeasurable f ((volume S)⁻¹ • volume.restrict S) := hf.smul_measure _
  unfold avgLpNorm at havg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hm, ENNReal.toReal_natCast,
    lintegral_smul_measure] at havg
  have h' := ENNReal.rpow_le_rpow havg hqr.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hA hℓ.le) hqr.le, smul_eq_mul] at h'
  calc
    _ = volume S * ((volume S)⁻¹ * ∫⁻ y in S, ‖f y‖ₑ ^ (q : ℝ)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, one_mul]
    _ ≤ volume S * ENNReal.ofReal ((A / ℓ) ^ (q : ℝ)) := mul_le_mul_right h' _
    _ = _ := mul_comm _ _

end IsotropicDrift.Construction

end

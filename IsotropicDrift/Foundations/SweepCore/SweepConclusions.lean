/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.AssembleCurrent
public import IsotropicDrift.Foundations.SweepCore.ObservedPotential
import IsotropicDrift.Foundations.SweepCore.ObservationEstimate
import IsotropicDrift.Foundations.SweepCore.Riesz
import IsotropicDrift.Foundations.SweepCore.ZeroExtension
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# The analytic conclusions of the sweep

The statements (i)–(iii) of Proposition p.sweep are Section 8.
This module uses the attached parent geometry (Section 7), the
sweep-ball containment (Section 7), and the hierarchy separation
used in Section 8. Both estimates use unnormalized Lebesgue norms.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE DeRham IsotropicDrift.Construction

variable {d : ℕ}

private theorem enlarge_sweep_exponent {A C₀ C₁ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ C₀ ≤ C ∧ C₁ ≤ C ∧ ∀ n : ℕ,
      A * (2 : ℝ) ^ (C₀ * ((n : ℝ) + 10) ^ (2 : ℕ)) ≤
        (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ)) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A (show (1 : ℝ) < 2 by norm_num)
  let C := C₀ + (k : ℝ) + max 0 C₁
  have hC : C₀ + (k : ℝ) ≤ C := le_add_of_nonneg_right (le_max_left _ _)
  have hC' : C₀ ≤ C := (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans hC
  have hC₁ : C₁ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨C, hC₀.trans_le hC', hC', hC₁, fun n => ?_⟩
  let t := ((n : ℝ) + 10) ^ (2 : ℕ)
  have ht : 1 ≤ t := by
    unfold t
    exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hkt : (k : ℝ) ≤ k * t := le_mul_of_one_le_right (Nat.cast_nonneg _) ht
  have hE : (k : ℝ) + C₀ * t ≤ C * t := by
    calc
      _ ≤ k * t + C₀ * t := add_le_add_left hkt _
      _ = (C₀ + k) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans ht)
  calc
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (C₀ * t) :=
      mul_le_mul_of_nonneg_right hk.le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((k : ℝ) + C₀ * t) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

private theorem isW1pMat_restrict {p : ℝ≥0∞} {U V : Set (Vec d)}
    (hU : IsOpen U) (hUV : U ⊆ V) {Q : Vec d → Mat d}
    {DQ : Fin d → Fin d → Vec d → Vec d} (hQ : IsW1pMat p V Q DQ) :
    IsW1pMat p U Q DQ :=
  ⟨fun i j => (hQ.1 i j).mono_measure (Measure.restrict_mono_set _ hUV),
    fun i j => (hQ.2.1 i j).restrict hU hUV,
    fun i j k => (hQ.2.2 i j k).mono_measure (Measure.restrict_mono_set _ hUV)⟩

/-- The selected homotopy on the observation ball of Section 8. -/
@[expose] noncomputable def sweepObserve (c : Vec d) (R : ℝ) (dom : SweepDomain)
    (F : Vec d → Vec d) (Q : Vec d → Mat d) : Vec d → Mat d :=
  let θ := Bogovskii.scaledRoundDensity c R (NewtonGreen.radialMollifier (d := d) (1 / 8))
  match dom with
  | .inward _ => fun x => NeumannForms.inwardHomotopy c R θ F x + Q x
  | .outward => fun x => Bogovskii.roundHomotopy c R θ F x + Q x

/-- Each observation kernel uses the incoming current only up to almost
everywhere equality on the observation ball. -/
theorem sweepObserve_congr_ae (c : Vec d) (R : ℝ) (dom : SweepDomain)
    {F G : Vec d → Vec d} (Q : Vec d → Mat d)
    (h : F =ᵐ[volume.restrict (euclideanBall c R)] G) :
    sweepObserve c R dom F Q = sweepObserve c R dom G Q := by
  cases dom
  · funext x
    unfold sweepObserve
    dsimp only
    congr 1
    ext i j
    unfold Bogovskii.roundHomotopy
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  · funext x
    unfold sweepObserve
    dsimp only
    congr 1
    ext i j
    unfold NeumannForms.inwardHomotopy
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]

/-- The two potentials of Section 8 as functions of the supplied data. -/
@[expose] noncomputable def sweepPotentials (n : ℕ) (Us : Set (Label d)) (c : Vec d) (R : ℝ)
    (dom : SweepDomain) (VA : Set (Vec d)) (J : Vec d → Vec d) :
    (Vec d → Mat d) × (Vec d → Mat d) :=
  let J' := sweepInputRepresentative (sweepBprime c dom) J
  let HQ := sweepAssembled n Us VA J'
  (HQ.2, sweepObserve c R dom (fun x => J x - HQ.1 x) HQ.2)

/-- The existence and pointwise and norm estimates of clauses (i)–(iii)
of Section 8, with the common dimensional constant fixed before the data. -/
theorem sweepPotentials_concl (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : KitConstants d, C ≤ κ.C →
      ∀ (n : ℕ) (Us Vs : Set (Label d)),
        8 ≤ n → IsHierarchy (n + 1) Us → ballsSet Us ⊆ ballsSet Vs →
        AttachedClauseI (varthetaD d) (nominalList Us) →
        (∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs) →
        (∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
          Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius))) →
        ∀ {c : Vec d} {R : ℝ} {dom : SweepDomain} {J : Vec d → Vec d} {VA : Set (Vec d)},
          SweepInput Us Vs c R dom VA J →
          let T := sweepPotentials n Us c R dom VA J
          SweepConcl κ n Us c R dom VA J T.1 T.2 := by
  have hd₂ : 2 ≤ d := by omega
  have hd₀ : 0 < d := by omega
  obtain ⟨C₀, hC₀, hSweep⟩ := exists_swept_current hd
  obtain ⟨CI, hCI, hI⟩ := exists_inward_observation_bound hd₂
  obtain ⟨CR, hCR, hR⟩ := exists_outward_observation_bound hd₂
  obtain ⟨K, hK, hRiesz⟩ := exists_sweep_riesz_bound hd₂
  let C₁ := max CI CR
  have hC₁ : 0 ≤ C₁ := hCI.trans (le_max_left _ _)
  obtain ⟨C, hC, hCbig, hCker, hCnorm⟩ := enlarge_sweep_exponent (A := C₁ * K)
    (C₁ := C₁) hC₀
  refine ⟨C, hC, ?_⟩
  intro κ hκ n Us Vs hn hU hUV hAttach hContain hSep c R dom J VA hInput T
  let B := eBall c R
  let V := sweepBprime c dom
  let W := sweepSet n Us VA
  let S := ballsSet Us
  let P : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  have hp : 1 ≤ P := by dsimp [P]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hpt : P ≠ ∞ := ENNReal.natCast_ne_top _
  let : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  have hR₀ : 0 < R := hInput.1.1
  have hB : B = euclideanBall c R := GoodLambda.eBall_eq_roundBall c hR₀
  have hBo : IsOpen B := hB.symm ▸ isOpen_euclideanBall c R
  have hBV : B ⊆ V := by
    cases dom with
    | outward => exact subset_univ _
    | inward R' =>
      intro x hx
      exact lt_trans hx hInput.1.2.2.2.1
  let Q := T.1
  obtain ⟨DQ, hDiv, hQ, hsk, hDlp, hDs, hDoff, hWA, hComp⟩ :=
    hSweep n Us Vs hn hU hUV hAttach hContain hSep hInput
  have hA := hInput.2.1
  have hVA : IsOpen VA := isOpen_activeUnion hA
  have hAV : VA ⊆ V := activeUnion_subset_sweepBprime hInput.1 hA
  have hDzero (x : Vec d) (hx : x ∉ VA) (i j : Fin d) : DQ i j x = 0 :=
    hDoff x (fun h => hx (hWA h)) i j
  have hQzero (x : Vec d) (hx : x ∉ VA) : Q x = 0 := by
    ext i j
    exact (hQ i j).2.1 x hx
  let F := fun x => J x - colDiv DQ x
  have hJL : VecMemLp P V J := hInput.1.2.1
  have hFL : VecMemLp P V F := fun i =>
    (hJL i).sub ((hDlp i).mono_measure (Measure.restrict_mono_set _ (subset_univ _)))
  have hFsol : IsDivFreeOn V F := isDivFreeOn_sub_ambient hp hJL hDlp hInput.1.2.2.1 hDs
  have hFoff : ∀ x ∉ W, colDiv DQ x = 0 := by
    intro x hx
    funext j
    unfold colDiv
    exact Finset.sum_eq_zero fun i _ => congrFun (hDoff x hx i j) i
  have hZero := ae_zero_on_removed_off_sweep (n := n) hd₀ (countable_sweep_hierarchy hU) hUV
    (fun β hβ => (hU.1 β hβ).1) hA
  let L : ℝ := (2 : ℝ) ^ (C₀ * ((n : ℝ) + 10) ^ (2 : ℕ))
  have hL : 1 ≤ L := Real.one_le_rpow (by norm_num) (by positivity)
  have hFbound : vecLpNorm P B F ≤ ENNReal.ofReal L * vecLpNorm P (V \ S) J :=
    swept_norm_on_observation (zero_lt_one.trans_le hp) hpt
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hL)
      hBo.measurableSet (isOpen_sweep_ballsSet Us).measurableSet (isOpen_sweepSet Us VA) hBV
      (hWA.trans hAV) (aemeasurable_pi_iff.2 fun i => (hJL i).aestronglyMeasurable.aemeasurable)
      (aemeasurable_pi_iff.2 fun i => (hFL i).aestronglyMeasurable.aemeasurable)
      (Filter.Eventually.of_forall fun x hx => by dsimp [F]; rw [hFoff x hx, sub_zero])
      hZero (hComp P (by simp [P]))
  have hExt (U : Set (Vec d)) (hUo : IsOpen U) (hAU : VA ⊆ U) :
      IsW10pMat P U Q DQ ∧ IsW1pMat P U Q DQ := by
    have h := isW10pMat_zeroExtend hVA hUo hAU hQ
    have hEq : (fun i j => VA.indicator (DQ i j)) = DQ := by
      funext i j x
      by_cases hx : x ∈ VA
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hDzero x hx i j]
    change IsW10pMat P U Q (fun i j => VA.indicator (DQ i j)) ∧ _ at h
    rwa [hEq] at h
  have hFB : VecMemLp P B F := fun i =>
    (hFL i).mono_measure (Measure.restrict_mono_set _ hBV)
  let Θ := sweepObserve c R dom F Q
  have hΘ : ∃ DΘ : Fin d → Fin d → Vec d → Vec d,
      IsW1pMat P B Θ DΘ ∧ (∀ x ∈ B, IsSkew (Θ x)) ∧ colDiv DΘ =ᵐ[volume.restrict B] J ∧
      (dom = SweepDomain.outward → IsW10pMat P B Θ DΘ) ∧
      (dom = SweepDomain.outward → (∃ S₀ : Set (Vec d), IsCompact S₀ ∧ S₀ ⊆ B ∧
        ∀ᵐ x ∂volume, x ∉ S₀ → J x = 0) →
        ∃ S₁ : Set (Vec d), IsCompact S₁ ∧ S₁ ⊆ B ∧ ∀ x, x ∉ S₁ → Θ x = 0) ∧
      (∀ x ∈ B \ VA, matNorm (Θ x) ≤ C₁ * ∫ y in B,
        vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y)) := by
    cases dom with
    | inward R' =>
      have hQw := isW1pMat_restrict hBo (subset_univ B)
        (hExt univ isOpen_univ (subset_univ VA)).2
      have hV : MeasurableSet V := (isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
      have hFs := isDivFreeOn_of_subset hBV hV hFsol
      obtain ⟨⟨DΘ, hΘw, hΘsk, hΘd⟩, hΘp⟩ :=
        hI c hR₀ VA Q DQ J (hB ▸ hQw) hsk hQzero (hB ▸ hFB) (hB ▸ hFs)
      refine ⟨DΘ, hB.symm ▸ hΘw, hB.symm ▸ hΘsk, hB.symm ▸ hΘd,
        fun h => SweepDomain.noConfusion h, fun h => SweepDomain.noConfusion h, ?_⟩
      intro x hx
      have h := hΘp x (hB ▸ hx)
      rw [← hB] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun y =>
        mul_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (vecEuclideanNorm_nonneg _)))
    | outward =>
      have hVA_B : closure VA ⊆ B := hInput.2.2 rfl
      have hQw := hExt B hBo (subset_closure.trans hVA_B)
      have hOff : ∀ᵐ x ∂volume, x ∉ B → F x = 0 := by
        filter_upwards [hInput.1.2.2.2] with x hx hxB
        dsimp [F]
        rw [hx hxB, hFoff x (fun h => hxB (hVA_B (subset_closure (hWA h)))), sub_zero]
      have hFInd : B.indicator F =ᵐ[volume] F := by
        filter_upwards [hOff] with x hx
        by_cases h : x ∈ B
        · exact indicator_of_mem h F
        · rw [indicator_of_notMem h, hx h]
      have hIndL : VecMemLp P univ (B.indicator F) := fun i => by
        rw [Measure.restrict_univ]
        have h := (memLp_indicator_iff_restrict hBo.measurableSet).mpr (hFB i)
        convert h using 1
        funext x
        by_cases hx : x ∈ B <;> simp [hx]
      have hFs : is_solenoidal (B.indicator F) :=
        (is_solenoidal_iff_isDivFreeOn_univ (locallyIntegrableOn_of_vecMemLp hp hIndL)).mpr
          ((isDivFreeOn_congr_ae (ae_restrict_of_ae hFInd)).mpr hFsol)
      obtain ⟨⟨DΘ, hΘw, hΘ₀, hΘsk, hΘd⟩, hΘp⟩ :=
        hR c hR₀ VA Q DQ J (hB ▸ hQw.1) (hB ▸ hQw.2) hsk hQzero (hB ▸ hFB) (hB ▸ hFs)
      refine ⟨DΘ, hB.symm ▸ hΘw, hB.symm ▸ hΘsk, hB.symm ▸ hΘd, fun _ => hB.symm ▸ hΘ₀,
        ?_, ?_⟩
      · rintro _ ⟨K₀, hK₀, hKsub, hJ₀⟩
        obtain ⟨T, hTc, hTsub, hT₀⟩ := outward_observation_compact_support hR₀
          (hVA_B.trans hB.subset) hQzero (fun i j x hx => hDzero x hx i j) hK₀
              (hKsub.trans hB.subset) hJ₀
        exact ⟨T, hTc, hTsub.trans hB.symm.subset, hT₀⟩
      · intro x hx
        have h := hΘp x (hB ▸ hx)
        rw [← hB] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
            (vecEuclideanNorm_nonneg _)))
  obtain ⟨DΘ, hΘw, hΘsk, hΘd, hΘ₀, hΘc, hΘp⟩ := hΘ
  have hΘeq : Θ = T.2 := sweepObserve_congr_ae c R dom Q
    (ae_restrict_of_ae (hDiv.mono fun x hx => congrArg (fun v => J x - v) hx))
  rw [← hΘeq]
  have hκE : (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ (2 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hκ (by positivity))
  refine ⟨DQ, DΘ, hQ, hsk, hΘw, hΘsk, hΘd, hΘ₀, hΘc,
    Filter.Eventually.of_forall hFoff,
    fun x _ => connectedComponentIn_mono x hWA, ?_, ?_, ?_⟩
  · intro p hp' x hx
    have hκL : L ≤ (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ (2 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (hCbig.trans hκ) (by positivity))
    exact (hComp p hp' x hx).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hκL) _)
  · intro x hx
    exact (hΘp x hx).trans (mul_le_mul_of_nonneg_right (hCker.trans hκ)
      (integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
        (vecEuclideanNorm_nonneg _)))
  · intro x hx
    let t := R ^ (1 / 2 : ℝ)
    have ht : 0 ≤ t := Real.rpow_nonneg hR₀.le _
    have hKx := (hRiesz c hR₀ x (hB ▸ hx.1) (hB ▸ hFB)).2
    rw [← hB] at hKx
    have hCfine : (C₁ * K) * L ≤ (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ (2 : ℕ)) :=
      (hCnorm n).trans hκE
    calc
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (∫ y in B,
          vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y)) := by
            rw [← ENNReal.ofReal_mul hC₁]
            exact ENNReal.ofReal_le_ofReal (hΘp x hx)
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (K * t) * vecLpNorm P B F) :=
        mul_le_mul_right hKx _
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (K * t) * (ENNReal.ofReal L * vecLpNorm P
          (V \ S) J)) :=
        mul_le_mul_right (mul_le_mul_right hFbound _) _
      _ = ENNReal.ofReal ((C₁ * K) * L * t) * vecLpNorm P (V \ S) J := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₁ hK.le) (zero_le_one.trans hL)),
          ENNReal.ofReal_mul (mul_nonneg hC₁ hK.le), ENNReal.ofReal_mul hC₁,
              ENNReal.ofReal_mul hK.le]
        ac_rfl
      _ ≤ _ := mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCfine ht)) _

end IsotropicDrift.Foundations.SweepCore

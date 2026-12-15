/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Foundations.CoverProb.Density
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Proofs.Density.AbstractIncrement
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.ContactScale

/-!
# One step of the mean density

The increment estimate (e.end.increment) of Section 15 for `p = q = 1`:
`|ρ̄_{k+1} - ρ̄_k| ≤ r_k^{δ₁-τ}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

section RunEstimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}

private theorem stage_density_nonneg (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (n : ℕ) (ω : Realization d) (x : PDE.Vec d) :
    0 ≤ (run.state n ω).fields.rho x := by
  by_cases hw : InRealizationSpace p.Lam ω
  · exact ((hI n).h3 ω hw).2.2.1 x |>.le
  cases n with
  | zero => rw [hrun.state_zero]; exact zero_le_one
  | succ k => rw [(hrun.off k ω hw).1]; exact zero_le_one

private theorem not_contactEvent_of_lt {j : ℕ} (hj : j < 9) (ω : Realization d) :
    ω ∉ contactEvent p kit run j 0 := by
  rintro ⟨γ, hγ, _⟩
  have hh : 9 ≤ (j - 1) + 1 := hγ.1
  omega

private theorem opNormLe_nonneg (hd : 0 < d) {M : PDE.Mat d} {B : ℝ} (h : OpNormLe M B) :
    0 ≤ B := by
  let e : PDE.Vec d := fun i => if i = ⟨0, hd⟩ then 1 else 0
  have he : 0 < PDE.vecEuclideanNorm e := by
    have : e ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨0, hd⟩
      simp [e] at this
    exact (PDE.vecEuclideanNorm_pos_iff.mpr this)
  have := h e
  exact nonneg_of_mul_nonneg_left ((PDE.vecEuclideanNorm_nonneg _).trans this) he

private theorem chi_bound {ω : Realization d} {n : ℕ} {a : ℝ} (hd : 0 < d)
    (hvol : 0 < volume (Vext p (run.state n ω).labels))
    (h : ∃ A B : ℝ,
      (∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ A) ∧
      (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels →
        OpNormLe ((run.upd n ω).h x -
          ((run.upd n ω).rho x / (run.state n ω).fields.rho x) • (run.state n ω).fields.h x) B) ∧
      A + B ≤ a) :
    ∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ a := by
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  have hB0 : 0 ≤ B := by
    by_contra hneg
    have hnull : volume (Vext p (run.state n ω).labels) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hB)
      intro hOp
      exact hneg (opNormLe_nonneg hd (hOp hx))
    exact hvol.ne' hnull
  intro x
  linarith only [hA x, hAB, hB0]

private theorem cell_increment_off_contact (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (n : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (ω : Realization d) (hc : ω ∉ contactEvent p kit run (n + 1) 0)
    (hχ : InRealizationSpace p.Lam ω → ∀ x,
      |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ a) :
    |(∫ x in triadicCube d 0, (run.state (n + 1) ω).fields.rho x) -
      (∫ x in triadicCube d 0, (run.state n ω).fields.rho x)| ≤
        a * ∫ x in triadicCube d 0, (run.state n ω).fields.rho x := by
  let Q := triadicCube d 0
  let u := (run.state n ω).fields.rho
  let v := (run.state (n + 1) ω).fields.rho
  have hu := integrableOn_unitCell_of_continuous (hrun.representative n ω).1.1
  have hv := integrableOn_unitCell_of_continuous (hrun.representative (n + 1) ω).1.1
  have hQo : IsOpen Q := Foundations.PoincareForms.isOpen_cube _ _
  have hρ : ∀ x, 0 ≤ u x := stage_density_nonneg hrun hI n ω
  change |(∫ x in Q, v x) - ∫ x in Q, u x| ≤ a * ∫ x in Q, u x
  rw [← integral_sub hv hu, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono_ae (hv.sub hu).abs (hu.const_mul a)
  by_cases hw : InRealizationSpace p.Lam ω
  · obtain ⟨w, _, hInstall, _⟩ := (hrun.step n ω hw).2.2.2.2
    have hz : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
      funext i
      simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
    have hQ : Q = cube (latticePoint (0 : Fin d → ℤ)) 1 := by rw [hz]; rfl
    apply (ae_restrict_iff' hQo.measurableSet).mpr
    filter_upwards [hInstall] with x hx hxQ
    have hmiss : ∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n, x ∉ repairBall γ := by
      intro γ hγ hxγ
      apply hc
      refine ⟨γ, ?_, ⟨x, ?_, hxγ⟩⟩
      · simpa only [Nat.add_sub_cancel] using hγ
      · rw [← hQ]
        exact subset_closure hxQ
    have hg := ((RepairCtx.ofRun p (good p kit run) run ω).installFactors_off_repairBalls
      kit n w hmiss).1
    have hvx : v x = (run.upd n ω).rho x := by
      show (run.state (n + 1) ω).fields.rho x = (run.upd n ω).rho x
      rw [hx, hg, one_mul]
      rfl
    have hpos : 0 < u x := ((hI n).h3 ω hw).2.2.1 x
    have heq : v x - u x = ((run.upd n ω).rho x / u x - 1) * u x := by
      rw [hvx, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    change |v x - u x| ≤ a * u x
    rw [heq, abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_right (hχ hw x) hpos.le
  · have hs : run.state n ω = State.initial := by
      cases n with
      | zero => exact hrun.state_zero ω
      | succ k => exact (hrun.off k ω hw).1
    refine Eventually.of_forall fun x => ?_
    have h : v x = u x := by
      change (run.state (n + 1) ω).fields.rho x = (run.state n ω).fields.rho x
      rw [(hrun.off n ω hw).1, hs]
    change |v x - u x| ≤ a * u x
    rw [h, sub_self, abs_zero]
    exact mul_nonneg ha (hρ x)

private theorem prob_contact_le {j : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hW : NullMeasurableSet (X ⁻¹' contactEvent p kit run j 0) P)
    (h : ∫⁻ ω, (X ⁻¹' contactEvent p kit run j 0).indicator
      (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
        (q * (contactCores p kit run j 0 (X ω) : ℝ)))) ω ∂P ≤
      ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)))) :
    P.real (X ⁻¹' contactEvent p kit run j 0) ≤
      2 * p.S.r (j - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)) := by
  have hmeas : P (X ⁻¹' contactEvent p kit run j 0) ≤
      ENNReal.ofReal (2 * p.S.r (j - 9) ^ (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
    refine (lintegral_indicator_one₀ hW).ge.trans ((lintegral_mono ?_).trans h)
    intro ω
    apply indicator_le_indicator
    change 1 ≤ ENNReal.ofReal (_ ^ _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow
      (by linarith only [p.K.two_le_cShell]) (mul_nonneg hq (Nat.cast_nonneg _)))
  have hr : 0 < p.S.r (j - 9) := by unfold ScaleParameters.r; positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)))

/-- The cell densities have second moment at most `25`. -/
theorem cell_density_sq_le [IsProbabilityMeasure P] (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (hU2 : 2 ≤ p.K.upsilon p.α)
    (hmeas : ∀ n, AEMeasurable
      (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P) (n : ℕ) :
    MemLp (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) 2 P ∧
      ∫ ω, (∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) ^ 2 ∂P ≤ 25 := by
  have h := cell_density_memLp (P := P) (f := fun ω => (run.state n (X ω)).fields.rho) hU2
    (fun ω => (hrun.representative n (X ω)).1.1) (fun ω => stage_density_nonneg hrun hI n (X ω))
    (hmeas n) ((hI n).h6 0)
  refine ⟨h.1, ?_⟩
  set A := fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x with hAdef
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω => integral_nonneg (fun x => stage_density_nonneg hrun hI n _ x)
  have hN := h.2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.1.aestronglyMeasurable] at hN
  simp only [ENNReal.toReal_ofNat] at hN
  have hI0 : 0 ≤ ∫ ω, ‖A ω‖ ^ (2 : ℝ) ∂P := integral_nonneg fun ω => by positivity
  have hsq : ∫ ω, ‖A ω‖ ^ (2 : ℝ) ∂P ≤ 25 := by
    have h2 : (∫ ω, ‖A ω‖ ^ (2 : ℝ) ∂P) = ((∫ ω, ‖A ω‖ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hI0]
      norm_num
    rw [h2]
    calc
      _ ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hN (by norm_num)
      _ = 25 := by norm_num
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun ω => ?_)) hsq
  change A ω ^ 2 = ‖A ω‖ ^ (2 : ℝ)
  rw [Real.norm_of_nonneg (hA0 ω), Real.rpow_two]

private theorem update_term_le {r τ δ : ℝ} (hr1 : 1 ≤ r) (hτ : 0 ≤ τ) (hδ : δ ≤ τ / 2) :
    13 * ((10 : ℝ) ^ (-4 : ℤ) * r ^ (11 * δ / 10 - 3 * τ / 2)) ≤ 1 / 2 * r ^ (δ - τ) := by
  have h : r ^ (11 * δ / 10 - 3 * τ / 2) ≤ r ^ (δ - τ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ, hτ])
  have hp : 0 ≤ r ^ (δ - τ) := Real.rpow_nonneg (zero_le_one.trans hr1) _
  have : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
  rw [this]
  nlinarith only [h, hp]

/-- The increment estimate (e.end.increment) for `p = q = 1` (Section 15). -/
theorem mean_step_le [IsProbabilityMeasure P] (hd : 3 ≤ d) (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (hsc : DensityScales p)
    (hmeas : ∀ n, AEMeasurable
      (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P)
    (hvol : ∀ n ω, InRealizationSpace p.Lam ω → 0 < volume (Vext p (run.state n ω).labels))
    (hupd : ∀ n ω, InRealizationSpace p.Lam ω → ∃ A B : ℝ,
      (∀ x, |(run.upd n ω).rho x / (run.state n ω).fields.rho x - 1| ≤ A) ∧
      (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels →
        OpNormLe ((run.upd n ω).h x -
          ((run.upd n ω).rho x / (run.state n ω).fields.rho x) • (run.state n ω).fields.h x) B) ∧
      A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n)
    (hcon : ∀ j : ℕ, 9 ≤ j →
      NullMeasurableSet (X ⁻¹' contactEvent p kit run j 0) P ∧
      ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
        ∫⁻ ω, (X ⁻¹' contactEvent p kit run j 0).indicator
          (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
            (q * (contactCores p kit run j 0 (X ω) : ℝ)))) ω ∂P ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)))) (k : ℕ) :
    |meanDensity P X run (k + 1) - meanDensity P X run k| ≤
      p.S.r k ^ (p.K.delta1 p.α - p.K.tau p.α) := by
  obtain ⟨h40, hU2, hr60, -, -, -, hupdsc⟩ := hsc
  have hd0 : 0 < d := by omega
  have hα := p.S.one_lt_alpha
  obtain ⟨hδ0, hδ2⟩ := delta1_le_half (K := p.K) hd hα
  let r := p.S.r k
  let s := p.K.delta1 p.α - p.K.tau p.α
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  let a₀ : ℝ := (10 : ℝ) ^ (-4 : ℤ) * r ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2)
  have ha0 : 0 ≤ a₀ := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [hr1]) _)
  have hχ : ∀ ω, InRealizationSpace p.Lam ω → ∀ x,
      |(run.upd k ω).rho x / (run.state k ω).fields.rho x - 1| ≤ a₀ := fun ω hω x =>
    (chi_bound hd0 (hvol k ω hω) (hupd k ω hω) x).trans (hupdsc k)
  let A : Ω → ℝ := fun ω => ∫ x in triadicCube d 0, (run.state k (X ω)).fields.rho x
  let B : Ω → ℝ := fun ω => ∫ x in triadicCube d 0, (run.state (k + 1) (X ω)).fields.rho x
  obtain ⟨hAm, hA25⟩ := cell_density_sq_le hrun hI hU2 hmeas k
  obtain ⟨hBm, hB25⟩ := cell_density_sq_le hrun hI hU2 hmeas (k + 1)
  have hA0 : ∀ ω, 0 ≤ A ω := fun ω =>
    integral_nonneg fun x => stage_density_nonneg hrun hI k (X ω) x
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω =>
    integral_nonneg fun x => stage_density_nonneg hrun hI (k + 1) (X ω) x
  let W : Set Ω := X ⁻¹' contactEvent p kit run (k + 1) 0
  have hoff : ∀ ω, ω ∉ W → |B ω - A ω| ≤ a₀ * A ω := fun ω hω =>
    cell_increment_off_contact hrun hI k ha0 (X ω) hω (fun hw => hχ _ hw)
  have hContact : NullMeasurableSet W P ∧
      10 * Real.sqrt (P.real W) ≤ 1 / 2 * r ^ s := by
    by_cases hk : k < 8
    · have hWe : W = ∅ := by
        ext ω
        exact ⟨fun h => not_contactEvent_of_lt (by omega) (X ω) h, fun h => h.elim⟩
      refine ⟨hWe ▸ MeasurableSet.empty.nullMeasurableSet, ?_⟩
      rw [hWe]
      simp only [measureReal_empty, Real.sqrt_zero, mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith only [hr1]) _)
    · have hk8 : 8 ≤ k := by omega
      obtain ⟨hWm, hint⟩ := hcon (k + 1) (by omega)
      have hq : (p.K.upsilon p.α : ℝ) ≤ 100 * ((k + 1 : ℕ) + 1 : ℝ) ^ 2 * p.K.upsilon p.α := by
        have hU : (0 : ℝ) ≤ p.K.upsilon p.α := Nat.cast_nonneg _
        have : (1 : ℝ) ≤ 100 * ((k + 1 : ℕ) + 1 : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by
            have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith only [this]
          nlinarith only [this]
        nlinarith only [this, hU]
      have hP := prob_contact_le (X := X) (p := p) (kit := kit) (run := run)
        (P := P) (j := k + 1) (q := p.K.upsilon p.α) (Nat.cast_nonneg _) hWm
        (hint _ le_rfl hq)
      refine ⟨hWm, ?_⟩
      have hidx : k + 1 - 9 = k - 8 := by omega
      rw [hidx] at hP
      refine le_trans ?_ (contact_term_le p.S hd h40 hk8 (hr60 k))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP) (by norm_num)
  obtain ⟨hAi, hint⟩ := integral_abs_sub_le hContact.1 hA0 hB0 hAm hBm hA25 hB25 ha0 hoff
  have hAi' : Integrable A P := hAm.integrable one_le_two
  have hBi' : Integrable B P := hBm.integrable one_le_two
  have hmeanB : meanDensity P X run (k + 1) = ∫ ω, B ω ∂P := rfl
  have hmeanA : meanDensity P X run k = ∫ ω, A ω ∂P := rfl
  rw [hmeanB, hmeanA, ← integral_sub hBi' hAi']
  refine abs_integral_le_integral_abs.trans (hint.trans ?_)
  have hu : 13 * a₀ ≤ 1 / 2 * r ^ s := update_term_le hr1 (p.K.tau_pos hα).le hδ2
  linarith only [hu, hContact.2]


end RunEstimates

end IsotropicDrift.Construction

end

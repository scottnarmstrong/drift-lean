/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# Graph node `e.contrast`

Section 3: by `e.ellipticity.sk` with `Λ ≤ 1 + c₀`, `|a - Id| ≤ c_eff / 4`; hence
(H3) implies `|a_n - Id| ≤ c_eff` almost everywhere on `ℝ^d ∖ 𝒰_n`.

* `graphNode_two_sqrt_c0_le` is `2 c₀^{1/2} ≤ c_eff/4`; with
  `DimensionalConstants.norm_sub_one_le_of_contrast` it gives `|a - Id| ≤ 2 c₀^{1/2} ≤ c_eff/4`;
* `graphNode_contrast_off` takes only the (H3) bound off an arbitrary set `U` and the
  ellipticity of the realization;
* `graphNode_contrast` is the printed statement for the stage-`n` state of a run;
* `graphNode_contrast_matOpNorm` is the same with the operator norm `matOpNorm`.
-/

public section

open MeasureTheory Filter Set PDE Matrix

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `2 c₀^{1/2} ≤ c_eff/4`, from the choice `c₀ ≤ c_eff²/64` alone (Section 3). -/
theorem graphNode_two_sqrt_c0_le (K : DimensionalConstants d) :
    2 * Real.sqrt K.c0 ≤ K.cEff / 4 := by
  have h := Real.sqrt_le_sqrt K.c0_le_cEff
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq K.cEff_pos.le,
    show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  linarith only [h]

/-- `e.contrast` (Section 3), from the bound of (H3) off a set `U`: if
`|h x| ≤ c_eff/2 (1 - 2^{-(n+1)}) - |ρ x - 1|` a.e. off `U` and `Λ ≤ 1 + c₀`, then
`|ρ a - h - Id| ≤ c_eff` a.e. off `U`. -/
theorem graphNode_contrast_off (K : DimensionalConstants d) {Lam : ℝ} (hLam1 : 1 ≤ Lam)
    (hLam : Lam ≤ 1 + K.c0) {ω : Realization d} (hω : InRealizationSpace Lam ω)
    (ρ : Vec d → ℝ) (h : Vec d → Mat d) (n : ℕ) (U : Set (Vec d))
    (h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ U → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (h x) ξ) ≤
        (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |ρ x - 1|) * vecEuclideanNorm ξ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ U →
      Foundations.MatOpNormLE (gaugedCoeff ω.a ρ h x - 1) K.cEff := by
  have hc := K.cEff_pos
  have hc16 := K.cEff_le
  have hLam' : Lam ≤ 1 + K.cEff ^ 2 / 16 := by
    have h0 := K.c0_le_cEff
    have hsq := sq_nonneg K.cEff
    linarith only [hLam, h0, hsq]
  have ha := ae_contrast hω hLam1 hc.le hLam' (by linarith only [hc16])
  filter_upwards [h3, ha] with x hx hax hout ξ
  have hB : K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ K.cEff / 2 := by
    have h2 : (0 : ℝ) ≤ 2 ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
    exact mul_le_of_le_one_right (by linarith only [hc]) (by linarith only [h2])
  have hh : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (h x) ξ) ≤
      (K.cEff / 2 - |ρ x - 1|) * vecEuclideanNorm ξ :=
    fun ξ => (hx hout ξ).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hB]) (vecEuclideanNorm_nonneg _))
  by_cases hd : d = 0
  · subst hd
    have h0 : matVecMul (gaugedCoeff ω.a ρ h x - 1) ξ = 0 := Subsingleton.elim _ _
    rw [h0, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg hc.le (vecEuclideanNorm_nonneg _)
  have hρ : |ρ x - 1| ≤ K.cEff / 2 := by
    let e : Vec d := Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1
    have he : 0 < vecEuclideanNorm e := by
      refine lt_of_le_of_ne (vecEuclideanNorm_nonneg _) fun h0 => ?_
      have h1 := congrFun (vecEuclideanNorm_eq_zero_iff.mp h0.symm) ⟨0, Nat.pos_of_ne_zero hd⟩
      simp [e] at h1
    have h1 := (vecEuclideanNorm_nonneg _).trans (hh e)
    have h2 := nonneg_of_mul_nonneg_left h1 he
    linarith only [h2]
  have hρ0 : 0 ≤ ρ x := by
    have h1 := (abs_le.mp hρ).1
    linarith only [h1, hc16]
  have hρ2 : ρ x ≤ 2 := by
    have h1 := (abs_le.mp hρ).2
    linarith only [h1, hc16]
  refine (opNormLe_gauged_sub_one hρ0 hax hh ξ).trans
    (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
  have h1 := mul_le_mul_of_nonneg_right hρ2 (show 0 ≤ K.cEff / 4 by linarith only [hc])
  linarith only [h1]

/-- **`e.contrast`** (Section 3): (H3) of `𝒮(n)` and `Λ ≤ 1 + c₀` give
`|a_n - Id| ≤ c_eff` almost everywhere on `ℝ^d ∖ 𝒰_n`. -/
theorem graphNode_contrast {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hS : InductionHypothesis p kit P X run n) (hLam1 : 1 ≤ p.Lam)
    (hLam : p.Lam ≤ 1 + p.K.c0) {ω : Realization d} (hω : InRealizationSpace p.Lam ω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n (run.state n ω).labels →
      Foundations.MatOpNormLE ((run.state n ω).coeff ω x - 1) p.K.cEff :=
  graphNode_contrast_off p.K hLam1 hLam hω _ _ n _ (hS.h3 ω hω).2.2.2.2

/-- `e.contrast` with the operator norm `|·|` of Section 3. -/
theorem graphNode_contrast_matOpNorm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hS : InductionHypothesis p kit P X run n) (hLam1 : 1 ≤ p.Lam)
    (hLam : p.Lam ≤ 1 + p.K.c0) {ω : Realization d} (hω : InRealizationSpace p.Lam ω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n (run.state n ω).labels →
      matOpNorm ((run.state n ω).coeff ω x - 1) ≤ p.K.cEff :=
  (graphNode_contrast hS hLam1 hLam hω).mono fun _ h hx =>
    matOpNorm_le_of_opNormLe p.K.cEff_pos.le (h hx)

end IsotropicDrift.GraphNodes

end

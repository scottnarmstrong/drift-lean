/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.DomainFill
public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Proofs.GaugeSensFinal.Pairing

/-!
# The cross identity split over `F` and over the unmarked part

The paper, Section 12. The average over `Q` of the cross integrand is the
sum of the part over `Q ∩ F` and the part over `D₀ = Q ∖ F`. On `D₀` the filled test fields
agree with the minimizers, so the primal–primal and adjoint–adjoint terms cancel and the
integrand is `2(∇v₋ · Δ ∇u₊ + ∇v₊ · Δ ∇u₋)` (`e.S.mixed`).
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

/-- The average over `Q` splits into the part over `Q ∩ F` and the integral over `Q ∖ F`. -/
theorem avg_split_inter_diff {Q F : Set (Vec d)} (hQ : MeasurableSet Q) (hF : MeasurableSet F)
    {f g : Vec d → ℝ} (hfi : IntegrableOn f Q)
    (hg : ∀ᵐ x ∂volume.restrict (Q \ F), f x = g x) :
    ⨍ x in Q, f x = (⨍ x in Q, (Q ∩ F).indicator f x) +
      (∫ x in Q \ F, g x) / volume.real Q := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_indicator (hQ.inter hF), Measure.restrict_restrict_of_subset inter_subset_left,
    ← integral_inter_add_sdiff hF hfi, integral_congr_ae hg, div_eq_inv_mul, mul_add]

theorem norm_matVecMul_sub_le {a b : Mat d} {Ma Mb : ℝ}
    (ha : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul a ξ) ≤ Ma * vecEuclideanNorm ξ)
    (hb : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul b ξ) ≤ Mb * vecEuclideanNorm ξ)
    (ξ : Vec d) :
    vecEuclideanNorm (matVecMul (a - b) ξ) ≤ (Ma + Mb) * vecEuclideanNorm ξ := by
  have : matVecMul (a - b) ξ = matVecMul a ξ + -matVecMul b ξ := by
    change (a - b) *ᵥ ξ = a *ᵥ ξ + -(b *ᵥ ξ)
    rw [sub_mulVec, sub_eq_add_neg]
  rw [this]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg, add_mul]
  exact add_le_add (ha ξ) (hb ξ)

/-- The cross identity split into the part over `Q ∩ F` and the mixed term over `Q ∖ F`. -/
theorem cross_decomp (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {Im : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n Im Q)
    (hpos : ∀ β ∈ Im, 0 < β.radius) (hmeas : FillMeas L Ls Im Q) {F : Set (Vec d)}
    (hF : MeasurableSet F) (hcl : closure (fillBalls Im 9) ⊆ F)
    {ap am : Vec d → Mat d} (hap : IsCGData Q ap) (ham : IsCGData Q am) {Ap Am : Mat2 d}
    {p₀ q₀ : Vec d} {up vp um vm : H1Function Q} {φp φm ψp ψm : H10Function Q}
    {gp gm kp km : Vec d → Vec d}
    (hgp : IsSolZero Q gp) (hgm : IsSolZero Q gm) (hkp' : IsSolZero Q kp) (hkm' : IsSolZero Q km)
    (hrp : ∀ᵐ x ∂volume.restrict Q, p₀ + φp.grad x = up.grad x + vp.grad x ∧
      q₀ + gp x = matVecMul (ap x) (up.grad x) - matVecMul (ap x).transpose (vp.grad x))
    (hrm : ∀ᵐ x ∂volume.restrict Q, p₀ + φm.grad x = um.grad x + vm.grad x ∧
      q₀ + gm x = matVecMul (am x) (um.grad x) - matVecMul (am x).transpose (vm.grad x))
    (hfp : ∀ᵐ x ∂volume.restrict Q, p₀ + ψp.grad x = L Im Q (up + vp).grad x)
    (hfm : ∀ᵐ x ∂volume.restrict Q, p₀ + ψm.grad x = L Im Q (um + vm).grad x)
    (hkp : ∀ x, q₀ + kp x = Ls Im Q (fun y => q₀ + gp y) x)
    (hkm : ∀ x, q₀ + km x = Ls Im Q (fun y => q₀ + gm y) x)
    (hcross : vec2 p₀ q₀ ⬝ᵥ ((Ap - Am) *ᵥ vec2 p₀ q₀) =
      ⨍ x in Q,
        (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x)) :
    vec2 p₀ q₀ ⬝ᵥ ((Ap - Am) *ᵥ vec2 p₀ q₀) =
      (⨍ x in Q, (Q ∩ F).indicator (fun x =>
        (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x)) x) +
        2 * ((∫ x in Q \ F, vecDot (vm.grad x) (matVecMul (ap x - am x) (up.grad x))) +
          ∫ x in Q \ F, vecDot (vp.grad x) (matVecMul (ap x - am x) (um.grad x))) /
          volume.real Q := by
  obtain ⟨hQo, hQb, μp, Mp, hep⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hap
  obtain ⟨-, -, μm, Mm, hem⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp ham
  have hQ : MeasurableSet Q := hQo.measurableSet
  have hfin : volume Q ≠ ⊤ := hQb.measure_lt_top.ne
  have hH9 : closure (fillBalls Im 9) ⊆ F := hcl
  -- integrability of the cross integrand
  have hmem : ∀ {g : Vec d → Vec d} {φ : H10Function Q}, IsSolZero Q g →
      ∀ α, MemLp (fun x => Sum.elim (p₀ + φ.toH1Function.grad x) (q₀ + g x) α) 2
        (volume.restrict Q) := fun {g φ} hg =>
    Foundations.memLp_admissible hQb p₀ q₀ φ ((Foundations.isSolZero_iff_isSolenoidalZero g).mp hg)
  have hI1 : Integrable (fun x => (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
      vec2 (p₀ + ψm.grad x) (q₀ + km x)) (volume.restrict Q) :=
    (hep.integrable_pairing (hmem hkm') (hmem hgp)).congr (Eventually.of_forall fun x => by
      simp only [Foundations.cgBlock_eq_blockMatrix, Foundations.vec2_eq_sumElim]
      exact dotProduct_comm _ _)
  have hI2 : Integrable (fun x => (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
      vec2 (p₀ + ψp.grad x) (q₀ + kp x)) (volume.restrict Q) :=
    (hem.integrable_pairing (hmem hkp') (hmem hgm)).congr (Eventually.of_forall fun x => by
      simp only [Foundations.cgBlock_eq_blockMatrix, Foundations.vec2_eq_sumElim]
      exact dotProduct_comm _ _)
  -- on the unmarked part the filled fields are the minimizers
  have hzp := filled_eq_on_unmarked hd hspec hst hI hpos hQ hfin hmeas hF hH9 hgp
    (hrp.mono fun x h => h.1) hfp hkp
  have hzm := filled_eq_on_unmarked hd hspec hst hI hpos hQ hfin hmeas hF hH9 hgm
    (hrm.mono fun x h => h.1) hfm hkm
  have hrD : volume.restrict (Q \ F) ≤ volume.restrict Q := Measure.restrict_mono_set _ sdiff_subset
  have hg : ∀ᵐ x ∂volume.restrict (Q \ F), ((cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
          vec2 (p₀ + ψm.grad x) (q₀ + km x) -
        (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
          vec2 (p₀ + ψp.grad x) (q₀ + kp x)) =
      2 * (vecDot (vm.grad x) (matVecMul (ap x - am x) (up.grad x)) +
        vecDot (vp.grad x) (matVecMul (ap x - am x) (um.grad x))) := by
    filter_upwards [hzp, hzm, ae_mono hrD hrp, ae_mono hrD hrm, ae_mono hrD hep.elliptic,
      ae_mono hrD hem.elliptic] with x hzp hzm hrpx hrmx hellp hellm
    rw [hzp.1, hzp.2, hzm.1, hzm.2, hrpx.1, hrpx.2, hrmx.1, hrmx.2]
    exact Foundations.GaugeSens.cgBlock_cross_sub (ap x) (am x)
      (Foundations.isUnit_det_symmPart hep.pos hellp) (Foundations.isUnit_det_symmPart hem.pos hellm)
      _ _ _ _
  -- integrability of the mixed terms
  have hBm : AEStronglyMeasurable (fun x => ap x - am x) (volume.restrict (Q \ F)) :=
    (hep.aestronglyMeasurable.sub hem.aestronglyMeasurable).mono_measure hrD
  have hBb : ∀ᵐ x ∂volume.restrict (Q \ F), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (ap x - am x) ξ) ≤ (Mp + Mm) * vecEuclideanNorm ξ := by
    filter_upwards [ae_mono hrD hep.bound, ae_mono hrD hem.bound] with x h1 h2
    exact norm_matVecMul_sub_le h1 h2
  have hL2 : ∀ w : H1Function Q, VecMemLp 2 (Q \ F) w.grad := fun w i =>
    (w.gradMemL2 i).mono_measure hrD
  have hia := integrable_vecDot_matVecMul (hL2 vm) (hL2 up) hBm hBb
  have hib := integrable_vecDot_matVecMul (hL2 vp) (hL2 um) hBm hBb
  have hfi : IntegrableOn (fun x =>
      (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ vec2 (p₀ + ψm.grad x) (q₀ + km x) -
        (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
          vec2 (p₀ + ψp.grad x) (q₀ + kp x)) Q := hI1.sub hI2
  rw [hcross, avg_split_inter_diff hQ hF hfi hg, integral_const_mul, integral_add hia hib,
    mul_div_assoc]

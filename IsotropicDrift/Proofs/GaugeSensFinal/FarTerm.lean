/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
public import IsotropicDrift.Proofs.GaugeSensClose.FluxPairing
public import IsotropicDrift.Proofs.GaugeSensFinal.FillAvgBounds
public import IsotropicDrift.Proofs.GaugeSensFinal.ExteriorBounds
public import IsotropicDrift.Proofs.GaugeSensFinal.CrossPointwise
public import IsotropicDrift.Proofs.GaugeSensFinal.SumBounds
import IsotropicDrift.Foundations.GaugeSens.Holder
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Proofs.Fill.DualSupport
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import PDEFoundation.Measure.VectorForcingZeroExtension

/-!
# The part of the cross identity over `F`

The paper, Section 12. Since the filled test fields vanish on `H(6)`, the part
of the cross identity over `F` is an integral over `F ∖ H(6)`, where the exterior bounds (S2) and
the pointwise flux bound `|𝐀_± Z^±| ≤ 3(|∇u_±| + |∇v_±|)` apply. Hölder's inequality with
exponents `(4d, 4d, 2d/(2d-1))`, the gradient bounds of (S2) and the splitting estimate `e.S.flat`
bound it by `C^{n+1} Λ² ω_F^{1-1/(2d)}`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The part over `F` of the cross identity, bounded by `12 Λ · 4 C^{n+1} Λ · ω_F^{1-1/(2d)}`
(Section 12). -/
theorem far_term_bound (hd : 3 ≤ d) {κ : KitConstants d} {p : ConstructionParams d}
    {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
    {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}
    (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ} {Im : Set (Label d)}
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0) (hfin : volume Q ≠ ⊤)
    (hI : FillHypI p n Im Q)
    (hpos : ∀ β ∈ Im, 0 < β.radius) (hmeas : FillMeas L Ls Im Q)
    {F : Set (Vec d)} (hF : MeasurableSet F) (hFfin : volume F ≠ ⊤)
    (hcl : closure (fillBalls Im 9) ⊆ Q ∩ F)
    {ap am : Vec d → Mat d} (hap : IsCGData Q ap) (ham : IsCGData Q am)
    {Kp Km : Set (Vec d)} (hKp : MeasurableSet Kp) (hKm : MeasurableSet Km)
    (hEE : ∀ᵐ x ∂volume, x ∈ (Q ∩ F) \ fillBalls Im 6 →
      x ∈ Q \ Kp ∧ x ∈ Q \ Km)
    (hbp : ∀ᵐ x ∂volume.restrict (Q \ Kp), matOpNorm (ap x) ≤ 2)
    (hbm : ∀ᵐ x ∂volume.restrict (Q \ Km), matOpNorm (am x) ≤ 2)
    {p₀ q₀ : Vec d} (up vp um vm : H1Function Q)
    (φp φm ψp ψm : H10Function Q) (gp gm kp km : Vec d → Vec d)
    (hgp : IsSolZero Q gp) (hgm : IsSolZero Q gm)
    (hrp : ∀ᵐ x ∂volume.restrict Q, p₀ + φp.grad x = up.grad x + vp.grad x ∧
      q₀ + gp x = matVecMul (ap x) (up.grad x) - matVecMul (ap x).transpose (vp.grad x))
    (hrm : ∀ᵐ x ∂volume.restrict Q, p₀ + φm.grad x = um.grad x + vm.grad x ∧
      q₀ + gm x = matVecMul (am x) (um.grad x) - matVecMul (am x).transpose (vm.grad x))
    (hfp : ∀ᵐ x ∂volume.restrict Q, p₀ + ψp.grad x = L Im Q (up + vp).grad x)
    (hfm : ∀ᵐ x ∂volume.restrict Q, p₀ + ψm.grad x = L Im Q (um + vm).grad x)
    (hkp : ∀ x, q₀ + kp x = Ls Im Q (fun y => q₀ + gp y) x)
    (hkm : ∀ x, q₀ + km x = Ls Im Q (fun y => q₀ + gm y) x)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (S2p : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      ((Q \ Kp).indicator (mixMag ap up vp)) ≤ ENNReal.ofReal Λ)
    (S2m : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      ((Q \ Km).indicator (mixMag am um vm)) ≤ ENNReal.ofReal Λ) :
    ENNReal.ofReal |⨍ x in Q, (Q ∩ F).indicator (fun x =>
        (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x)) x| ≤
      ENNReal.ofReal (12 * Λ) * ENNReal.ofReal (4 * κ.C ^ (n + 1) * Λ) *
        ENNReal.ofReal ((volume.real F / volume.real Q) ^ (1 - 1 / (2 * (d : ℝ)))) := by
  set S := Q ∩ F with hSdef
  set S' := S \ fillBalls Im 6 with hS'def
  have hS : MeasurableSet S := hQ.inter hF
  have hSQ : S ⊆ Q := inter_subset_left
  have hS' : MeasurableSet S' := hS.diff (isOpen_fillBalls Im 6).measurableSet
  have hEp : ∀ᵐ x ∂volume.restrict Q, x ∈ S' → x ∈ Q \ Kp :=
    ae_restrict_of_ae (hEE.mono fun x hx h => (hx h).1)
  have hEm : ∀ᵐ x ∂volume.restrict Q, x ∈ S' → x ∈ Q \ Km :=
    ae_restrict_of_ae (hEE.mono fun x hx h => (hx h).2)
  have hY2 : ∀ {g : Vec d → Vec d}, IsSolZero Q g → VecMemLp 2 Q (fun y => q₀ + g y) :=
    fun {g} hg i => by
      have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin
      exact (memLp_const (q₀ i)).add (hg.1 i)
  have hYp2 : VecMemLp 2 Q (up + vp).grad := (up + vp).gradMemL2
  have hYm2 : VecMemLp 2 Q (um + vm).grad := (um + vm).gradMemL2
  -- the (S2) bounds for the four fields
  have bYp : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm (S'.indicator (up + vp).grad x)) ≤ ENNReal.ofReal Λ :=
    avg_indicator_le_of_mixMag (c := ap) (u := up) (v := vp) hYp2 hS' hEp
      (Eventually.of_forall fun x => by
        simpa using vecEuclideanNorm_add_le_mixMag ap up vp x) S2p
  have bYm : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm (S'.indicator (um + vm).grad x)) ≤ ENNReal.ofReal Λ :=
    avg_indicator_le_of_mixMag (c := am) (u := um) (v := vm) hYm2 hS' hEm
      (Eventually.of_forall fun x => by
        simpa using vecEuclideanNorm_add_le_mixMag am um vm x) S2m
  have bZp : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm (S'.indicator (fun y => q₀ + gp y) x)) ≤ ENNReal.ofReal Λ :=
    avg_indicator_le_of_mixMag (c := ap) (u := up) (v := vp) (hY2 hgp) hS' hEp
      (by
        filter_upwards [hrp] with x hx
        rw [hx.2]
        exact vecEuclideanNorm_flux_le_mixMag ap up vp x) S2p
  have bZm : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q
      (fun x => vecEuclideanNorm (S'.indicator (fun y => q₀ + gm y) x)) ≤ ENNReal.ofReal Λ :=
    avg_indicator_le_of_mixMag (c := am) (u := um) (v := vm) (hY2 hgm) hS' hEm
      (by
        filter_upwards [hrm] with x hx
        rw [hx.2]
        exact vecEuclideanNorm_flux_le_mixMag am um vm x) S2m
  -- the fills of the four fields
  obtain ⟨hLm4, -, hLmavg, -⟩ :=
    fill_split_avg_bound hd hspec hst hI hpos hQ hQ0 hfin hmeas hS hSQ hcl hYm2 bYm
  obtain ⟨-, hLsm4, -, hLsmavg⟩ :=
    fill_split_avg_bound hd hspec hst hI hpos hQ hQ0 hfin hmeas hS hSQ hcl (hY2 hgm) bZm
  obtain ⟨hLp4, -, hLpavg, -⟩ :=
    fill_split_avg_bound hd hspec hst hI hpos hQ hQ0 hfin hmeas hS hSQ hcl hYp2 bYp
  obtain ⟨-, hLsp4, -, hLspavg⟩ :=
    fill_split_avg_bound hd hspec hst hI hpos hQ hQ0 hfin hmeas hS hSQ hcl (hY2 hgp) bZp
  have hμfin : IsFiniteMeasure ((volume Q)⁻¹ • volume.restrict Q) :=
    ⟨by
      simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        smul_eq_mul, ENNReal.inv_mul_cancel hQ0 hfin, ENNReal.one_lt_top]⟩
  have hK0 : 0 ≤ κ.C ^ (n + 1) := pow_nonneg (zero_le_one.trans κ.one_le_C) _
  have ht1 : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 4 * d by omega)
  have hnn : ∀ (X : Vec d → Vec d) (E : Set (Vec d)) (x : Vec d),
      0 ≤ vecEuclideanNorm (E.indicator X x) := fun _ _ _ => vecEuclideanNorm_nonneg _
  -- the factor `A`: gradient magnitudes of (S2)
  obtain ⟨A, hAdef⟩ : ∃ A : Vec d → ℝ, A = fun x =>
      3 * (vecEuclideanNorm (S'.indicator up.grad x) + vecEuclideanNorm (S'.indicator vp.grad x) +
        vecEuclideanNorm (S'.indicator um.grad x) + vecEuclideanNorm (S'.indicator vm.grad x)) :=
    ⟨_, rfl⟩
  have aUp := avg_indicator_le_of_mixMag (c := ap) (u := up) (v := vp) up.gradMemL2 hS' hEp
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag ap up vp x).1) S2p
  have aVp := avg_indicator_le_of_mixMag (c := ap) (u := up) (v := vp) vp.gradMemL2 hS' hEp
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag ap up vp x).2) S2p
  have aUm := avg_indicator_le_of_mixMag (c := am) (u := um) (v := vm) um.gradMemL2 hS' hEm
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag am um vm x).1) S2m
  have aVm := avg_indicator_le_of_mixMag (c := am) (u := um) (v := vm) vm.gradMemL2 hS' hEm
    (Eventually.of_forall fun x => (vecEuclideanNorm_le_mixMag am um vm x).2) S2m
  have hAavg : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q A ≤ ENNReal.ofReal (12 * Λ) := by
    have h := avg_fourSum_le ht1 (c := 3) (by norm_num) hΛ aUp aVp aUm aVm
    rw [show (4 : ℝ) * 3 * Λ = 12 * Λ by ring] at h
    rw [hAdef]
    exact h
  have hAmem : MemLp A ((4 * d : ℕ) : ℝ≥0∞) ((volume Q)⁻¹ • volume.restrict Q) :=
    lt_of_le_of_lt hAavg ENNReal.ofReal_lt_top
  -- the factor `B`: the localized fills
  obtain ⟨B, hBdef⟩ : ∃ B : Vec d → ℝ, B = fun x =>
      1 * (vecEuclideanNorm (S.indicator (L Im Q (um + vm).grad) x) +
        vecEuclideanNorm (S.indicator (Ls Im Q (fun y => q₀ + gm y)) x) +
        vecEuclideanNorm (S.indicator (L Im Q (up + vp).grad) x) +
        vecEuclideanNorm (S.indicator (Ls Im Q (fun y => q₀ + gp y)) x)) := ⟨_, rfl⟩
  have toReal : ∀ {X : ℝ≥0∞}, X ≤ ENNReal.ofReal (κ.C ^ (n + 1)) * ENNReal.ofReal Λ →
      X ≤ ENNReal.ofReal (κ.C ^ (n + 1) * Λ) := fun h => by
    rwa [← ENNReal.ofReal_mul hK0] at h
  have hKΛ : 0 ≤ κ.C ^ (n + 1) * Λ := mul_nonneg hK0 hΛ
  have hBavg : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q B ≤ ENNReal.ofReal (4 * κ.C ^ (n + 1) * Λ) := by
    have h := avg_fourSum_le ht1 (c := 1) (by norm_num) hKΛ (toReal hLmavg) (toReal hLsmavg)
      (toReal hLpavg) (toReal hLspavg)
    rw [show (4 : ℝ) * 1 * (κ.C ^ (n + 1) * Λ) = 4 * κ.C ^ (n + 1) * Λ by ring] at h
    rw [hBdef]
    exact h
  have hBmem : MemLp B ((4 * d : ℕ) : ℝ≥0∞) ((volume Q)⁻¹ • volume.restrict Q) :=
    lt_of_le_of_lt hBavg ENNReal.ofReal_lt_top
  -- the volume factor
  obtain ⟨kF, hkdef⟩ : ∃ kF : Vec d → ℝ, kF = F.indicator (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hkmem : MemLp kF (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞))
      ((volume Q)⁻¹ • volume.restrict Q) := by
    rw [hkdef]
    exact (memLp_const (1 : ℝ)).indicator hF
  -- the pointwise bound
  have hA0 : ∀ x, 0 ≤ A x := fun x => by
    rw [hAdef]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (hnn _ _ _) (hnn _ _ _))
      (hnn _ _ _)) (hnn _ _ _))
  have hB0 : ∀ x, 0 ≤ B x := fun x => by
    rw [hBdef]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (hnn _ _ _) (hnn _ _ _))
      (hnn _ _ _)) (hnn _ _ _))
  have hk0 : ∀ x, 0 ≤ kF x := fun x => by
    rw [hkdef]
    exact indicator_nonneg (fun _ _ => zero_le_one) x
  obtain ⟨-, -, μp, Mp, hep⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hap
  obtain ⟨-, -, μm, Mm, hem⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp ham
  have hb6 : ∀ (Y : Vec d → Vec d), VecMemLp 2 Q Y →
      ∀ᵐ x ∂volume.restrict Q, x ∈ fillBalls Im 6 → L Im Q Y x = 0 ∧ Ls Im Q Y x = 0 :=
    fun Y hY => ae_restrict_of_ae
      ((hspec hst n Im Q hI).2.2.1 Y (fillDomL_of_two hd hfin hY))
  have hEQ : ∀ᵐ x ∂volume.restrict Q, x ∈ S' → x ∈ Q \ Kp ∧ x ∈ Q \ Km :=
    ae_restrict_of_ae hEE
  have hbpQ : ∀ᵐ x ∂volume.restrict Q, x ∈ Q \ Kp → matOpNorm (ap x) ≤ 2 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hQ.diff hKp)).mp hbp)
  have hbmQ : ∀ᵐ x ∂volume.restrict Q, x ∈ Q \ Km → matOpNorm (am x) ≤ 2 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hQ.diff hKm)).mp hbm)
  have hptQ : ∀ᵐ x ∂volume.restrict Q, |(Q ∩ F).indicator (fun x =>
        (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x)) x| ≤ A x * B x * kF x := by
    filter_upwards [hrp, hrm, hfp, hfm, hEQ, hbpQ, hbmQ, hep.elliptic, hem.elliptic,
      hb6 _ hYm2, hb6 _ (hY2 hgm), hb6 _ hYp2, hb6 _ (hY2 hgp)] with x hrpx hrmx hfpx hfmx hEx
      hbpx hbmx hellp hellm zLm zLsm zLp zLsp
    have hprod : 0 ≤ A x * B x * kF x := mul_nonneg (mul_nonneg (hA0 x) (hB0 x)) (hk0 x)
    by_cases hxS : x ∈ S
    swap
    · rw [indicator_of_notMem hxS, abs_zero]
      exact hprod
    rw [indicator_of_mem hxS]
    by_cases h6 : x ∈ fillBalls Im 6
    · have e1 : p₀ + ψm.grad x = 0 := by rw [hfmx]; exact (zLm h6).1
      have e2 : q₀ + km x = 0 := by rw [hkm x]; exact (zLsm h6).2
      have e3 : p₀ + ψp.grad x = 0 := by rw [hfpx]; exact (zLp h6).1
      have e4 : q₀ + kp x = 0 := by rw [hkp x]; exact (zLsp h6).2
      have hv0 : vec2 (0 : Vec d) (0 : Vec d) = 0 := by
        ext α
        cases α <;> simp [vec2]
      rw [e1, e2, e3, e4, hv0]
      simpa using hprod
    · have hxS' : x ∈ S' := ⟨hxS, h6⟩
      obtain ⟨hxp, hxm⟩ := hEx hxS'
      have hf : (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x) =
          crossValue (ap x) (am x) (up.grad x) (vp.grad x) (um.grad x) (vm.grad x)
            (p₀ + ψm.grad x) (q₀ + km x) (p₀ + ψp.grad x) (q₀ + kp x) := by
        unfold crossValue
        rw [hrpx.1, hrpx.2, hrmx.1, hrmx.2]
        rfl
      rw [hf]
      refine (abs_crossValue_le (ap x) (am x) (Foundations.isUnit_det_symmPart hep.pos hellp)
        (Foundations.isUnit_det_symmPart hem.pos hellm) (hbpx hxp) (hbmx hxm) _ _ _ _ _ _ _ _).trans_eq ?_
      rw [hAdef, hBdef, hkdef]
      simp only [indicator_of_mem hxS', indicator_of_mem hxS, indicator_of_mem hxS.2,
        ← hfmx, ← hfpx, ← hkm x, ← hkp x]
      ring
  have hpt : ∀ᵐ x ∂((volume Q)⁻¹ • volume.restrict Q), |(Q ∩ F).indicator (fun x =>
        (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
            vec2 (p₀ + ψm.grad x) (q₀ + km x) -
          (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
            vec2 (p₀ + ψp.grad x) (q₀ + kp x)) x| ≤ A x * B x * kF x :=
    Measure.ae_smul_measure hptQ _
  have hH := Foundations.GaugeSens.avg_abs_integral_le_mul_avgLpNorm d hd hAmem hBmem hkmem hpt
  have hvol : avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q kF ≤
      ENNReal.ofReal ((volume.real F / volume.real Q) ^ (1 - 1 / (2 * (d : ℝ)))) := by
    rw [hkdef]
    exact Foundations.GaugeSens.avgLpNorm_indicator_le_volume_fraction d hd hF hQ0 hfin hFfin
  exact hH.trans (mul_le_mul' (mul_le_mul' hAavg hBavg) hvol)

end IsotropicDrift.Construction

end

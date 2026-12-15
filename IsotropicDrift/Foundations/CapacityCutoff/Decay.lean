/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CapacityCutoff.Potential
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
public import Mathlib.MeasureTheory.Function.EssSup
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.CapacityCutoff.PositiveShift

/-! # Sobolev consequences of the capacity estimate

A set of exterior points on which the potential is at least the cap level
contributes its volume to the critical norm of the cap.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open Set Filter MeasureTheory PDE PDE.Ch4Infra RoughDrift
open scoped ENNReal

variable {d : ℕ} {B E S G : Set (Vec d)} {A : Vec d → Mat d} {κ M : ℝ}

/-- An exterior Sobolev inequality and ellipticity on the exterior control the
squared critical norm by the energy on the whole domain. -/
theorem exterior_sobolev_sq_le_energy
    (hA : IsBoundedCoercive A B κ M) (hκ : 0 ≤ κ)
    (hEB : E ⊆ B)
    (hEll : ∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (A x) v))
    (w : H10Function B) {Λ : ℝ}
    (hSob : (eLpNorm w.toH1Function.toFun (sobolevTwoStar d) (volumeOn E)).toReal ≤
      Λ * (euclideanFieldELpNormOn E 2 w.toH1Function.grad).toReal) :
    (eLpNorm w.toH1Function.toFun (sobolevTwoStar d) (volumeOn E)).toReal ^ 2 ≤
      2 * Λ ^ 2 *
        ∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x)) (w.toH1Function.grad x) := by
  let g := w.toH1Function.grad
  have hμ : volumeOn E ≤ volumeOn B := Measure.restrict_mono_set _ hEB
  have hg : MemVectorL2On E g := fun i => (w.toH1Function.gradMemL2 i).mono_measure hμ
  have hi := integrableOn_vecDot_of_memVectorL2On
    (hA.memVectorL2On_matVecMul w.toH1Function.gradMemL2) w.toH1Function.gradMemL2
  have hnonneg : 0 ≤ᵐ[volumeOn B] fun x => vecDot (matVecMul (A x) (g x)) (g x) := by
    filter_upwards [hA.coercive] with x hx
    rw [Pi.zero_apply, vecDot_comm]
    exact (mul_nonneg hκ (vecNormSq_nonneg _)).trans (hx _)
  have hgrad :
      (1 / 2 : ℝ) * ‖hg.toHilbertVectorLp‖ ^ 2 ≤
        ∫ x in B, vecDot (matVecMul (A x) (g x)) (g x) := by
    rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hg, ← integral_const_mul]
    refine le_trans (b := ∫ x in E, vecDot (matVecMul (A x) (g x)) (g x)) ?_ ?_
    · refine integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On hg).const_mul _)
        (Integrable.mono_measure hi hμ) ?_
      filter_upwards [hEll] with x hx
      rw [vecDot_comm]
      exact hx _
    · exact setIntegral_mono_set hi hnonneg (Filter.Eventually.of_forall hEB)
  rw [euclideanFieldELpNormOn_two_eq_enorm hg, toReal_enorm] at hSob
  calc
    _ ≤ (Λ * ‖hg.toHilbertVectorLp‖) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hSob 2
    _ ≤ _ := by
      rw [mul_pow, show 2 * Λ ^ 2 = Λ ^ 2 * 2 by ring, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg Λ)
      linarith only [hgrad]

/-- If the potential is at least (k) on (S⊆E), the critical norm of its cap
controls (k) times the volume factor of (S). In particular (S) can be an
exterior superlevel set or the exterior portion of the Harnack ball. -/
theorem cap_level_volume_le (hd : 3 ≤ d) (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hSE : S ⊆ E) (hEB : E ⊆ B) (p : H10Function B) {k : ℝ} (hk : 0 ≤ k)
    (hlow : ∀ᵐ x ∂volumeOn S, k ≤ p.toH1Function.toFun x) :
    k * (volume S).toReal ^ (1 / (sobolevTwoStar d : ℝ≥0∞).toReal) ≤
      (eLpNorm (minH10 hB hfin p hk).toH1Function.toFun
        (sobolevTwoStar d) (volumeOn E)).toReal := by
  have hν : volumeOn S ≤ volumeOn E := Measure.restrict_mono_set _ hSE
  have hμ : volumeOn E ≤ volumeOn B := Measure.restrict_mono_set _ hEB
  let w := minH10 hB hfin p hk
  have hnorm := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w
  rw [euclideanFieldELpNormOn_two_eq_enorm w.toH1Function.gradMemL2] at hnorm
  have ht : eLpNorm w.toH1Function.toFun (sobolevTwoStar d) (volumeOn E) ≠ ⊤ :=
    ((eLpNorm_mono_measure _ hμ).trans_lt
      (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        enorm_lt_top))).ne
  have hep : (sobolevTwoStar d : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one ((fact_testExponent hd).out.trans
      (testExponent_lt_twoStar hd).le))
  have heq : (fun _ : Vec d => k) =ᵐ[volumeOn S] w.toH1Function.toFun := by
    filter_upwards [hlow] with x hx
    exact (congrFun (minH10_toFun hB hfin p hk) x).trans (min_eq_right hx) |>.symm
  have he := (eLpNorm_congr_ae (p := (sobolevTwoStar d : ℝ≥0∞)) heq).trans_le
    (eLpNorm_mono_measure _ hν)
  apply (le_trans ?_ (ENNReal.toReal_mono ht he))
  rw [eLpNorm_const' _ hep ENNReal.coe_ne_top, Measure.restrict_apply_univ,
    ENNReal.toReal_mul, ENNReal.toReal_rpow, toReal_enorm, Real.norm_of_nonneg hk]

/-- The weak capacity inequality for any exterior subset on which (p≥k).
Taking the subset to be the exterior superlevel set gives the distribution bound. -/
theorem potential_cap_volume_sq_le (hd : 3 ≤ d) (hB : IsOpen B) (hfin : volume B ≠ ⊤)
    (hA : IsBoundedCoercive A B κ M) (hκ : 0 ≤ κ)
    (hSE : S ⊆ E) (hEB : E ⊆ B)
    (hEll : ∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (A x) v))
    {Λ : ℝ} (hSob : ∀ w : H10Function B,
      (eLpNorm w.toH1Function.toFun (sobolevTwoStar d) (volumeOn E)).toReal ≤
        Λ * (euclideanFieldELpNormOn E 2 w.toH1Function.grad).toReal)
    (p : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0)
    {k : ℝ} (hk : 0 ≤ k) (hk₁ : k ≤ 1)
    (hlow : ∀ᵐ x ∂volumeOn S, k ≤ p.toH1Function.toFun x) :
    (k * (volume S).toReal ^ (1 / (sobolevTwoStar d : ℝ≥0∞).toReal)) ^ 2 ≤
      2 * Λ ^ 2 * (k *
        ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (p.toH1Function.grad x)) := by
  let w := minH10 hB hfin p hk
  have h1 := cap_level_volume_le hd hB hfin hSE hEB p hk hlow
  have h2 := exterior_sobolev_sq_le_energy hA hκ hEB hEll w (hSob w)
  have h3 := potential_cap_energy hB hfin hA p hp hsol hk hk₁
  change (∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x))
    (w.toH1Function.grad x)) = _ at h3
  rw [h3] at h2
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2

/-- The scalar cancellation used after Sobolev and the positive-shift Harnack comparison.
Here (V) is the exterior volume factor and (L) is the squared Sobolev prefactor. -/
theorem decay_of_cap_and_shifted_harnack {u k V L I C : ℝ}
    (hk : 0 ≤ k) (hV : 0 < V) (hC : 0 ≤ C) (hLI : 0 ≤ L * I)
    (hcap : (k * V) ^ 2 ≤ L * (k * I))
    (hH : ∀ ε : ℝ, 0 < ε → u + ε ≤ C * (k + ε)) :
    u ≤ C * (L * I / V ^ 2) := by
  apply (le_mul_of_forall_positive_shift hH).trans
  apply mul_le_mul_of_nonneg_left _ hC
  by_cases h₀ : k = 0
  · rw [h₀]
    exact div_nonneg hLI (sq_nonneg _)
  · apply (le_div_iff₀ (sq_pos_of_pos hV)).mpr
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hk (Ne.symm h₀))
    calc
      _ = (k * V) ^ 2 := by ring
      _ ≤ _ := hcap.trans_eq (by ring)

/-- Radius decay from the exterior volume lower bound and a uniform Harnack
comparison for positive shifts. In the application (u,k) are the essential
supremum and infimum on the Harnack ball, while (V) is the volume of its exterior part. -/
theorem radius_decay_of_cap_and_shifted_harnack (hd : 3 ≤ d)
    {u k V L I C K c ℓ D : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hI : 0 ≤ I) (hc : 0 < c) (hD : 0 < D)
    (hvol : c * D ^ d ≤ V) (henergy : I ≤ K * ℓ ^ (d - 2))
    (hcap : (k * V ^ (1 / (sobolevTwoStar d : ℝ≥0∞).toReal)) ^ 2 ≤ L * (k * I))
    (hH : ∀ ε : ℝ, 0 < ε → u + ε ≤ C * (k + ε)) :
    u ≤ C * (L * K / c ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal)) * (ℓ / D) ^ (d - 2) := by
  let e := 1 / (sobolevTwoStar d : ℝ≥0∞).toReal
  have he : 0 ≤ e := by positivity
  have hvol₀ : 0 < c * D ^ d := mul_pos hc (pow_pos hD _)
  have hmono := Real.rpow_le_rpow hvol₀.le hvol he
  have hcap' : (k * (c * D ^ d) ^ e) ^ 2 ≤ L * (k * I) :=
    (pow_le_pow_left₀ (mul_nonneg hk (Real.rpow_nonneg hvol₀.le _))
      (mul_le_mul_of_nonneg_left hmono hk) 2).trans hcap
  have hu := decay_of_cap_and_shifted_harnack hk (Real.rpow_pos_of_pos hvol₀ e) hC
    (mul_nonneg hL hI) hcap' hH
  have heq : ((c * D ^ d) ^ e) ^ 2 =
      c ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal) * D ^ (d - 2) := by
    rw [← Real.rpow_mul_natCast hvol₀.le, Real.mul_rpow hc.le (pow_nonneg hD.le _),
      ← Real.rpow_natCast_mul hD.le]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have ht : ((d : ℝ) * (e * (2 : ℕ))) = ((d - 2 : ℕ) : ℝ) := by
      dsimp [e]
      rw [one_div, inv_sobolevTwoStar hd, Nat.cast_sub (by omega : 2 ≤ d)]
      push_cast
      field_simp
    rw [ht, Real.rpow_natCast]
    congr 2
    dsimp [e]
    ring
  rw [heq] at hu
  have hcp := Real.rpow_pos_of_pos hc (2 / (sobolevTwoStar d : ℝ≥0∞).toReal)
  calc
    _ ≤ C * (L * I / (c ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal) * D ^ (d - 2))) := hu
    _ ≤ C * (L * (K * ℓ ^ (d - 2)) / (c ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal) *
        D ^ (d - 2))) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left henergy hL)
            (mul_pos hcp (pow_pos hD _)).le) hC
    _ = _ := by
      rw [div_pow]
      ring

/-- Capacitary decay on a Harnack ball (T), using the volume of its exterior
part (S⊆T∩E). The Harnack input is its multiplicative comparison for (p+ε). -/
theorem potential_essSup_le_of_shifted_harnack (hd : 3 ≤ d) (hB : IsOpen B)
    (hfin : volume B ≠ ⊤)
    (hA : IsBoundedCoercive A B κ M) (hκ : 0 < κ)
    {T : Set (Vec d)} (hST : S ⊆ T) (hTB : T ⊆ B) (hSE : S ⊆ E) (hEB : E ⊆ B)
    (hEll : ∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (A x) v))
    {Λ : ℝ} (hSob : ∀ w : H10Function B,
      (eLpNorm w.toH1Function.toFun (sobolevTwoStar d) (volumeOn E)).toReal ≤
        Λ * (euclideanFieldELpNormOn E 2 w.toH1Function.grad).toReal)
    (p : H10Function B)
    (hp : ∀ᵐ x ∂volume.restrict G, p.toH1Function.toFun x = 1)
    (hsol : ∀ v : H10Function B,
      (∀ᵐ x ∂volume.restrict G, v.toH1Function.toFun x = 0) →
      ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x)) (v.toH1Function.grad x) = 0)
    {C K c ℓ D : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 < D)
    (hvol : c * D ^ d ≤ (volume S).toReal)
    (henergy : (∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x))
      (p.toH1Function.grad x)) ≤ K * ℓ ^ (d - 2))
    (hH : ∀ ε : ℝ, 0 < ε →
      essSup (fun x => p.toH1Function.toFun x + ε) (volumeOn T) ≤
        C * essInf (fun x => p.toH1Function.toFun x + ε) (volumeOn T)) :
    essSup p.toH1Function.toFun (volumeOn T) ≤
      C * (2 * Λ ^ 2 * K / c ^ (2 / (sobolevTwoStar d : ℝ≥0∞).toReal)) * (ℓ / D) ^ (d - 2) := by
  let f := p.toH1Function.toFun
  let μ := volumeOn T
  let k := essInf f μ
  have hSpos : 0 < (volume S).toReal := (mul_pos hc (pow_pos hD _)).trans_le hvol
  have hμ : μ ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
    exact fun ht => (ENNReal.toReal_pos_iff.mp hSpos).1.ne'
      (le_antisymm ((measure_mono hST).trans_eq ht) bot_le)
  have : NeBot (ae μ) := ae_neBot.mpr hμ
  have hb : ∀ᵐ x ∂μ, f x ∈ Icc (0 : ℝ) 1 := ae_mono (Measure.restrict_mono_set volume hTB)
    (potential_ae_mem_Icc hd hB hfin hA hκ p hp hsol)
  have hl : ∀ᵐ x ∂μ, 0 ≤ f x := hb.mono fun _ hx => hx.1
  have hu : ∀ᵐ x ∂μ, f x ≤ 1 := hb.mono fun _ hx => hx.2
  have hbelow : IsBoundedUnder (· ≥ ·) (ae μ) f := ⟨0, hl⟩
  have habove : IsBoundedUnder (· ≤ ·) (ae μ) f := ⟨1, hu⟩
  have hk : 0 ≤ k := le_essInf_of_ae_le 0 hl habove.isCoboundedUnder_ge
  have hlow : ∀ᵐ x ∂μ, k ≤ f x := ae_essInf_le hbelow
  have hk₁ : k ≤ 1 := by
    obtain ⟨x, hx, hx'⟩ := (hlow.and hu).exists
    exact hx.trans hx'
  have hcap := potential_cap_volume_sq_le hd hB hfin hA hκ.le hSE hEB hEll hSob p hp hsol
    hk hk₁ (ae_mono (Measure.restrict_mono_set volume hST) hlow)
  have hI : 0 ≤ ∫ x in B, vecDot (matVecMul (A x) (p.toH1Function.grad x))
      (p.toH1Function.grad x) := by
    apply integral_nonneg_of_ae
    filter_upwards [hA.coercive] with x hx
    rw [Pi.zero_apply, vecDot_comm]
    exact (mul_nonneg hκ.le (vecNormSq_nonneg _)).trans (hx _)
  apply radius_decay_of_cap_and_shifted_harnack hd hk hC (by positivity) hI hc hD hvol henergy hcap
  intro ε hε
  let a : ℝ ≃o ℝ := OrderIso.addRight ε
  have hl' : IsBoundedUnder (· ≥ ·) (ae μ) (fun x => a (f x)) :=
    ⟨ε, hl.mono fun _ hx => by change ε ≤ _ + ε; linarith only [hx]⟩
  have hu' : IsBoundedUnder (· ≤ ·) (ae μ) (fun x => a (f x)) :=
    ⟨1 + ε, hu.mono fun _ hx => by change _ + ε ≤ _; linarith only [hx]⟩
  have hs := OrderIso.essSup_apply f μ a habove hbelow.isCoboundedUnder_le hu'
    hl'.isCoboundedUnder_le
  have hi := OrderIso.essInf_apply f μ a hbelow habove.isCoboundedUnder_ge hl'
    hu'.isCoboundedUnder_ge
  change a (essSup f μ) ≤ C * a (essInf f μ)
  rw [hs, hi]
  exact hH ε hε

end IsotropicDrift.Foundations.CapacityCutoff

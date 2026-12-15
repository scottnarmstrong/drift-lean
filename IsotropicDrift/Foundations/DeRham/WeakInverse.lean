/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.DualRay

/-!
# The averaged supported right inverse in weak form

The supported kernel in Sections 2 and 4, (e.homotopy.kernel) and
(e.homotopy), inverts column divergence on compactly supported solenoidal
currents. This part of the skew-potential construction holds at the integrable endpoint.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem integrable_integral_time_source {d : ℕ} {F : Vec d → ℝ → Vec d → ℝ}
    (hF : Integrable (fun p : Vec d × (ℝ × Vec d) => F p.1 p.2.1 p.2.2)
      (volume.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume))) :
    Integrable (fun y => ∫ s in Ioo (0 : ℝ) 1, ∫ z, F y s z) := by
  apply hF.integral_prod_left.congr
  filter_upwards [hF.prod_right_ae] with y hy
  exact integral_prod _ hy

private theorem integral_sum_inwardPair {d : ℕ} {A : Fin d → Vec d → ℝ → Vec d → ℝ}
    (hA : ∀ i, Integrable (fun p : Vec d × (ℝ × Vec d) => A i p.1 p.2.1 p.2.2)
      (volume.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume))) :
    (∑ i, ∫ y, ∫ s in Ioo (0 : ℝ) 1, ∫ z, A i y s z) =
      ∫ y, ∫ s in Ioo (0 : ℝ) 1, ∫ z, ∑ i, A i y s z := by
  rw [← integral_finsetSum _ (fun i _ => integrable_integral_time_source (hA i))]
  apply integral_congr_ae
  have hy : ∀ᵐ y : Vec d ∂volume, ∀ i : Fin d,
      Integrable (fun p : ℝ × Vec d => A i y p.1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    ae_all_iff.mpr fun i => (hA i).prod_right_ae
  filter_upwards [hy] with y h
  rw [← integral_finsetSum _ (fun i _ => (h i).integral_prod_left)]
  apply integral_congr_ae
  have hs : ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ i : Fin d,
      Integrable (fun z => A i y s z) := ae_all_iff.mpr fun i => (h i).prod_right_ae
  filter_upwards [hs] with s hs
  exact (integral_finsetSum _ fun i _ => hs i).symm

/-- The supported averaged homotopy inverts the manuscript's column
divergence on measurable integrable compactly supported solenoidal currents. -/
theorem has_column_divergence_skewHomotopy {d : ℕ} (hd : 2 ≤ d)
    {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθ : Integrable θ) (hθm : Measurable θ) (hθc : HasCompactSupport θ)
    (hθone : ∫ y, θ y = 1)
    (hJ : ∀ i, Integrable (fun z => J z i)) (hJm : Measurable J)
    (hJc : HasCompactSupport J) (hdiv : is_solenoidal J) :
    has_column_divergence (skewHomotopy θ J) J := by
  intro j φ
  let q := φ.partialDeriv
  have hq (i : Fin d) : Continuous (q i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqc (i : Fin d) : HasCompactSupport (q i) :=
    φ.hasCompactSupport.fderiv_apply ℝ (basisVec i)
  choose B hB using fun i => (hq i).bounded_above_of_compact_support (hqc i)
  have hJmi (i : Fin d) : Measurable (fun z => J z i) := (measurable_pi_apply i).comp hJm
  have hJci (i : Fin d) : HasCompactSupport (fun z => J z i) :=
    hJc.comp_left (g := fun v : Vec d => v i) rfl
  have hpair (i k l : Fin d) := integrable_rayKernel_pair_and_integral_eq hd hθ
    (hJ k) hθm (hJmi k) (hq l).measurable hθc (hJci k)
    (le_max_right (B l) 0) (fun x => (hB l x).trans (le_max_left _ _)) i
  let A (i : Fin d) (y : Vec d) (s : ℝ) (z : Vec d) :=
    inwardPair θ (fun z => J z j) (q i) i z y s -
      inwardPair θ (fun z => J z i) (q i) j z y s
  have hA₀ (i k l : Fin d) := integrable_inwardPair_centre_time_source hθ
    (hJ k) hθm (hJmi k) (hq l).measurable hθc (hJci k)
    (le_max_right (B l) 0) (fun x => (hB l x).trans (le_max_left _ _)) i
  have hA (i : Fin d) : Integrable
      (fun p : Vec d × (ℝ × Vec d) => A i p.1 p.2.1 p.2.2)
      (volume.prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) :=
    (hA₀ i j i).sub (hA₀ j i i)
  have heq (i : Fin d) : (fun x => skewHomotopy θ J x i j * q i x) =ᵐ[volume]
      (fun x => (∫ z, rayKernel θ x z i * J z j) * q i x -
        (∫ z, rayKernel θ x z j * J z i) * q i x) := by
    filter_upwards [(hpair i j i).1, (hpair j i i).1] with x ha hb
    change (∫ z, rayKernel θ x z i * J z j - rayKernel θ x z j * J z i) * q i x = _
    simp_rw [← integral_mul_const, sub_mul]
    exact integral_sub ha hb
  have hH (i : Fin d) : Integrable (fun x => skewHomotopy θ J x i j * q i x) :=
    (((hpair i j i).2.1).sub ((hpair j i i).2.1)).congr (heq i).symm
  have hterm (i : Fin d) : (∫ x, skewHomotopy θ J x i j * q i x) =
      ∫ y, ∫ s in Ioo (0 : ℝ) 1, ∫ z, A i y s z := by
    rw [integral_congr_ae (heq i), integral_sub (hpair i j i).2.1 (hpair j i i).2.1,
      (hpair i j i).2.2, (hpair j i i).2.2,
      ← integral_sub (integrable_integral_time_source (hA₀ i j i))
        (integrable_integral_time_source (hA₀ j i i))]
    apply integral_congr_ae
    filter_upwards [(hA₀ i j i).prod_right_ae, (hA₀ j i i).prod_right_ae] with y hy₁ hy₂
    rw [← integral_sub hy₁.integral_prod_left hy₂.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [hy₁.prod_right_ae, hy₂.prod_right_ae] with s hs₁ hs₂
    exact (integral_sub hs₁ hs₂).symm
  change (∫ x, J x j * φ x) = -(∫ x, ∑ i, skewHomotopy θ J x i j * q i x)
  rw [integral_finsetSum _ (fun i _ => hH i)]
  simp_rw [hterm]
  rw [integral_sum_inwardPair hA]
  have hpoint (y z : Vec d) (s : ℝ) :
      (∑ i, A i y s z) = -(θ y * ∑ i, dualRayIntegrand φ J y z s i j) := by
    simp only [A, inwardPair, weightedInwardPair, id_eq, dualRayIntegrand, q, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpoint, integral_neg, integral_const_mul, neg_neg]
  simp_rw [integral_time_sum_dualRayIntegrand_eq hJc hJ hdiv]
  rw [integral_mul_const, hθone, one_mul]

end IsotropicDrift.Foundations.DeRham

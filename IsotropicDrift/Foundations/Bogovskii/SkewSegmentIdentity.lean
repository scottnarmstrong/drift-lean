/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.WeightedPairing
public import IsotropicDrift.Foundations.Bogovskii.SkewSegmentCalculus

/-!
# Column divergence of the weighted affine skew current

The proof integrates the first displacement in time and
the other against ambient solenoidality in the source variable.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The weighted affine skew field before its kernel identification. -/
@[expose] noncomputable def affineSkewCurrent {d : ℕ}
    (θ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d) : Mat d :=
  fun i j => weightedAffineCurrent (fun s => 1 - s) (fun z => J z j) θ x i -
    weightedAffineCurrent (fun s => 1 - s) (fun z => J z i) θ x j

private theorem integrableOn_one_sub_Ioc :
    IntegrableOn (fun s : ℝ => 1 - s) (Ioc 0 1) :=
  ((continuous_const.sub continuous_id).continuousOn.intervalIntegrable_of_Icc zero_le_one).1

private theorem exists_partialDeriv_bound {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d))) (i : Fin d) :
    ∃ B : ℝ, Continuous (φ.partialDeriv i) ∧ ∀ x, ‖φ.partialDeriv i x‖ ≤ B := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (φ.partialDeriv i) :=
    (φ.contDiff.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hcs : HasCompactSupport (φ.partialDeriv i) :=
    φ.hasCompactSupport.fderiv_apply ℝ (basisVec i)
  obtain ⟨B, _, hB⟩ := hcs.exists_bound_iteratedFDeriv hc 0
  exact ⟨B, hc.continuous, fun x => by simpa only [norm_iteratedFDeriv_zero] using hB 0 le_rfl x⟩

private theorem integral_skewSegment_first {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    {f θ : Vec d → ℝ} (hf : Integrable f) (hθ : Integrable θ)
    (hθone : (∫ y, θ y) = 1)
    (hfmom : ∀ i : Fin d, Integrable (fun z => f z * z i))
    (hθmom : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∫ w : ℝ × (Vec d × Vec d), ∑ i : Fin d, (1 - w.1) * (f w.2.1 * θ w.2.2) *
        (w.2.2 i - w.2.1 i) * φ.partialDeriv i (w.2.1 + w.1 • (w.2.2 - w.2.1))
          ∂segmentMeasure d) =
      -(∫ z, f z * φ z) +
      ∫ w : ℝ × (Vec d × Vec d), (f w.2.1 * θ w.2.2) *
        φ (w.2.1 + w.1 • (w.2.2 - w.2.1)) ∂segmentMeasure d := by
  let L := fun (w : ℝ × (Vec d × Vec d)) => ∑ i : Fin d, (1 - w.1) * (f w.2.1 * θ w.2.2) *
    (w.2.2 i - w.2.1 i) * φ.partialDeriv i (w.2.1 + w.1 • (w.2.2 - w.2.1))
  let Q := fun (w : ℝ × (Vec d × Vec d)) => (f w.2.1 * θ w.2.2) *
    φ (w.2.1 + w.1 • (w.2.2 - w.2.1))
  have hL : Integrable L (segmentMeasure d) := by
    apply integrable_finsetSum _
    intro i _
    obtain ⟨B', hG, hGB⟩ := exists_partialDeriv_bound φ i
    exact integrable_segmentDisplacement integrableOn_one_sub_Ioc hf hθ i (hfmom i) (hθmom i) hG hGB
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hQ : Integrable Q (segmentMeasure d) := by
    simpa only [one_mul] using integrable_segmentProduct hone hf hθ φ.contDiff.continuous hB
  have hfφ := hf.mul_bdd φ.contDiff.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hM : Integrable (fun q : Vec d × Vec d => -(f q.1 * φ q.1 * θ q.2)) (volume.prod volume) :=
    (hfφ.mul_prod hθ).neg
  change (∫ w, L w ∂segmentMeasure d) = -(∫ z, f z * φ z) + ∫ w, Q w ∂segmentMeasure d
  rw [segmentMeasure, integral_prod_symm _ hL, integral_prod_symm _ hQ]
  have hsplit (z y : Vec d) :
      (∫ s in Ioc (0 : ℝ) 1, L (s, (z, y))) =
        -(f z * φ z * θ y) + ∫ s in Ioc (0 : ℝ) 1, Q (s, (z, y)) := by
    have he (s : ℝ) : L (s, (z, y)) = (f z * θ y) *
        ((1 - s) * ∑ i, (y i - z i) * φ.partialDeriv i (z + s • (y - z))) := by
      dsimp only [L]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [he, integral_const_mul, integral_one_sub_smul_fderiv_segment]
    simp only [Q, integral_const_mul]
    ring
  have hterm : (∫ q : Vec d × Vec d, -(f q.1 * φ q.1 * θ q.2) ∂volume.prod volume) =
      -(∫ z, f z * φ z) := by
    rw [integral_neg]
    congr 1
    have H := integral_prod_mul (μ := (volume : Measure (Vec d))) (ν := (volume : Measure (Vec d)))
      (fun z => f z * φ z) θ
    rw [hθone, mul_one] at H
    exact H
  rw [← hterm, ← integral_add hM hQ.integral_prod_right]
  apply integral_congr_ae
  exact ae_of_all _ fun q => hsplit q.1 q.2

private theorem integral_skewSegment_second {d : ℕ} (φ : WeakTestFunction (univ : Set (Vec d)))
    {J : Vec d → Vec d} {θ : Vec d → ℝ} (hθ : Integrable θ)
    (hj : ∀ i, Integrable (fun z => J z i))
    (hjmom : ∀ i k : Fin d, Integrable (fun z => J z i * z k))
    (hθmom : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    (hsol : DeRham.is_solenoidal J) (j : Fin d) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) :
    (∫ w : ℝ × (Vec d × Vec d), ∑ i : Fin d, (1 - w.1) * (J w.2.1 i * θ w.2.2) *
        (w.2.2 j - w.2.1 j) * φ.partialDeriv i (w.2.1 + w.1 • (w.2.2 - w.2.1))
          ∂segmentMeasure d) =
      ∫ w : ℝ × (Vec d × Vec d), (J w.2.1 j * θ w.2.2) *
        φ (w.2.1 + w.1 • (w.2.2 - w.2.1)) ∂segmentMeasure d := by
  let L := fun (w : ℝ × (Vec d × Vec d)) => ∑ i : Fin d, (1 - w.1) * (J w.2.1 i * θ w.2.2) *
    (w.2.2 j - w.2.1 j) * φ.partialDeriv i (w.2.1 + w.1 • (w.2.2 - w.2.1))
  let Q := fun (w : ℝ × (Vec d × Vec d)) => (J w.2.1 j * θ w.2.2) *
    φ (w.2.1 + w.1 • (w.2.2 - w.2.1))
  have hL : Integrable L (segmentMeasure d) := by
    apply integrable_finsetSum _
    intro i _
    obtain ⟨B', hG, hGB⟩ := exists_partialDeriv_bound φ i
    exact integrable_segmentDisplacement integrableOn_one_sub_Ioc (hj i) hθ j (hjmom i j) (hθmom j) hG hGB
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hQ : Integrable Q (segmentMeasure d) := by
    simpa only [one_mul] using integrable_segmentProduct hone (hj j) hθ φ.contDiff.continuous hB
  change (∫ w, L w ∂segmentMeasure d) = ∫ w, Q w ∂segmentMeasure d
  rw [segmentMeasure, integral_prod _ hL, integral_prod _ hQ]
  have hs : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s < 1 := by
    have hs := (ae_restrict_mem measurableSet_Ioc :
      ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioc (0 : ℝ) 1)
    have ht : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
      rw [ae_iff]
      have he : {a : ℝ | ¬a ≠ 1} = {1} := by ext a; simp
      rw [he, measure_singleton]
    filter_upwards [hs, ae_restrict_of_ae ht] with s hs ht
    exact lt_of_le_of_ne hs.2 ht
  apply integral_congr_ae
  filter_upwards [hs, hL.prod_right_ae, hQ.prod_right_ae] with s hs hLs hQs
  rw [integral_prod_symm _ hLs, integral_prod_symm _ hQs]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let P := fun z : Vec d => ∑ i : Fin d, J z i * ((1 - s) * (y j - z j) *
    φ.partialDeriv i (z + s • (y - z)))
  have hI : Integrable P := by
    apply integrable_finsetSum _
    intro i _
    obtain ⟨B', hG, hGB⟩ := exists_partialDeriv_bound φ i
    have hb := ((hG.comp (show Continuous (fun z : Vec d => z + s • (y - z)) from by fun_prop)))
    have hbase : Integrable (fun z => J z i * ((1 - s) * (y j - z j))) := by
      apply (((hj i).mul_const (y j)).sub (hjmom i j)).const_mul (1 - s) |>.congr
      exact ae_of_all _ fun _ => by simp only [Pi.sub_apply]; ring
    exact (hbase.mul_bdd hb.aestronglyMeasurable (ae_of_all _ fun _ => hGB _)).congr
      (ae_of_all _ fun _ => by dsimp only [Function.comp_apply]; ring)
  have hφ : Integrable (fun z => J z j * φ (z + s • (y - z))) :=
    (hj j).mul_bdd ((φ.contDiff.continuous.comp (by fun_prop :
      Continuous (fun z : Vec d => z + s • (y - z)))).aestronglyMeasurable) (ae_of_all _ fun _ => hB _)
  have heL (z : Vec d) : L (s, (z, y)) = θ y * P z := by
    dsimp only [L, P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have heQ (z : Vec d) : Q (s, (z, y)) = θ y * (J z j * φ (z + s • (y - z))) := by
    dsimp only [Q]
    ring
  simp_rw [heL, heQ, integral_const_mul]
  rw [integral_solenoidal_ioc_source_term hsol φ y j hs hI hφ]

/-- The weighted skew affine current inverts ambient column
divergence on integrable solenoidal currents with integrable first moments. -/
theorem has_column_divergence_affineSkewCurrent {d : ℕ} {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθm : Measurable θ) (hθ : Integrable θ) (hθone : (∫ y, θ y) = 1)
    (hθmom : ∀ i : Fin d, Integrable (fun y => θ y * y i))
    (hJm : ∀ i : Fin d, Measurable (fun z => J z i))
    (hJ : ∀ i : Fin d, Integrable (fun z => J z i))
    (hJmom : ∀ i k : Fin d, Integrable (fun z => J z i * z k))
    (hsol : DeRham.is_solenoidal J) :
    DeRham.has_column_divergence (affineSkewCurrent θ J) J := by
  intro j φ
  obtain ⟨B, _, HB⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff 0
  have hB (x : Vec d) : ‖φ x‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using HB 0 le_rfl x
  let a := fun s : ℝ => 1 - s
  have ham : Measurable a := (continuous_const.sub continuous_id).measurable
  let L (i : Fin d) := fun x => weightedAffineCurrent a (fun z => J z j) θ x i * φ.partialDeriv i x
  let N (i : Fin d) := fun x => weightedAffineCurrent a (fun z => J z i) θ x j * φ.partialDeriv i x
  have hg (i : Fin d) := exists_partialDeriv_bound φ i
  have hIp (i k l : Fin d) :
      Integrable (fun x => weightedAffineCurrent a (fun z => J z k) θ x l * φ.partialDeriv i x) := by
    obtain ⟨B', hG, hGB⟩ := hg i
    have h₁ := integrable_affineAverage (hJm k) (hJ k) (hθm.mul (measurable_pi_apply l))
      (hθmom l) measurableSet_Ioc (fun _ hs => hs.1) ham integrableOn_one_sub_Ioc
    have h₂ := integrable_affineAverage ((hJm k).mul (measurable_pi_apply l)) (hJmom k l)
      hθm hθ measurableSet_Ioc (fun _ hs => hs.1) ham integrableOn_one_sub_Ioc
    exact (h₁.sub h₂).mul_bdd hG.aestronglyMeasurable (ae_of_all _ hGB)
  have hL (i : Fin d) : Integrable (L i) := hIp i j i
  have hN (i : Fin d) : Integrable (N i) := hIp i i j
  let X (k l i : Fin d) (w : ℝ × (Vec d × Vec d)) :=
    a w.1 * (J w.2.1 k * θ w.2.2) * (w.2.2 l - w.2.1 l) *
      φ.partialDeriv i (w.2.1 + w.1 • (w.2.2 - w.2.1))
  have hX (k l i : Fin d) : Integrable (X k l i) (segmentMeasure d) := by
    obtain ⟨B', hG, hGB⟩ := hg i
    exact integrable_segmentDisplacement integrableOn_one_sub_Ioc (hJ k) hθ l (hJmom k l) (hθmom l) hG hGB
  have he (k l i : Fin d) :
      (∫ x, weightedAffineCurrent a (fun z => J z k) θ x l * φ.partialDeriv i x) =
      ∫ w, X k l i w ∂segmentMeasure d := by
    obtain ⟨B', hG, hGB⟩ := hg i
    exact integral_weightedAffineCurrent_mul_eq_segmentProduct ham integrableOn_one_sub_Ioc
      (hJm k) (hJ k) hθm hθ l (hJmom k l) (hθmom l) hG hGB
  have hLeft (i : Fin d) : (∫ x, L i x) = ∫ w, X j i i w ∂segmentMeasure d := he j i i
  have hRight (i : Fin d) : (∫ x, N i x) = ∫ w, X i j i w ∂segmentMeasure d := he i j i
  simp only [affineSkewCurrent, sub_mul, Finset.sum_sub_distrib]
  change (∫ x, J x j * φ x) = -(∫ x, (∑ i, L i x) - ∑ i, N i x)
  rw [integral_sub (integrable_finsetSum _ fun i _ => hL i) (integrable_finsetSum _ fun i _ => hN i),
    integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hN i)]
  simp_rw [hLeft, hRight]
  rw [← integral_finsetSum _ (fun i _ => hX j i i), ← integral_finsetSum _ (fun i _ => hX i j i)]
  dsimp only [X, a]
  rw [integral_skewSegment_first φ (hJ j) hθ hθone (hJmom j) hθmom hB,
    integral_skewSegment_second φ hθ hJ hJmom hθmom hsol j hB]
  ring

end IsotropicDrift.Foundations.Bogovskii

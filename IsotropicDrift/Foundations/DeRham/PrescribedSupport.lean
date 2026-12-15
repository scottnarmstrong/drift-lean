/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.AttachedDomains
public import IsotropicDrift.Foundations.DeRham.ClosedBallZeroBoundary
public import IsotropicDrift.Foundations.DeRham.RoundContinuity
public import IsotropicDrift.Foundations.DeRham.CurrentRepresentative

/-!
# Prescribed-support skew potentials for the two Section 4 of an earlier version uses

The outer-component theorem applies to the fixed compact union of
assigned inner closures. The solve-ball theorem uses the prescribed
mass-one density and covers currents that touch the wall.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem tsupport_sobolevMatrix_entry_subset {d : ℕ} {q : ℝ≥0∞}
    (H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) q) (i j : Fin d) :
    tsupport (H i j).toFun ⊆ tsupport (sobolevMatrix H) :=
  closure_mono fun _ hx hz => hx (congrFun (congrFun hz i) j)

/-- The Section 4 of an earlier version outer-domain primitive for a given compact inner support
and a finite ball-attachment geometry with connected overlaps. -/
theorem exists_assignedOuter_skew_potential {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Vec d)} (hU : BallAttachmentDomain U) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {J : Vec d → Vec d}, AEMeasurable J volume →
      tsupport J ⊆ K → is_solenoidal J →
      MemLp (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume →
      ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
        has_column_divergence (sobolevMatrix H) J ∧
        HasCompactSupport (sobolevMatrix H) ∧ tsupport (sobolevMatrix H) ⊆ U ∧
        (∀ x i j, sobolevMatrix H x j i = -sobolevMatrix H x i j) ∧
        matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume ∧
        ∀ i j, ((H i j).restrict hU.isOpen (subset_univ U)).toW1pGraph ∈
          (w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.isOpen).toSubmodule := by
  obtain ⟨C, hC, h⟩ := exists_supported_sobolev_skew_of_ballAttachments hd hU hK hKU hp
  refine ⟨C, hC, ?_⟩
  intro J hm hJK hdiv hJ
  obtain ⟨J', hm', hJ'K, hJ'eq⟩ := exists_measurable_current_of_aemeasurable hm hK.isClosed hJK
  have hn : (fun x => vecEuclideanNorm (J' x)) =ᵐ[volume] (fun x => vecEuclideanNorm (J x)) :=
    hJ'eq.mono fun _ hx => congrArg vecEuclideanNorm hx
  obtain ⟨H, hD, hHc, hHs, hskew, hbound⟩ :=
    h hm' hJ'K (is_solenoidal_congr_current hJ'eq.symm hdiv) (hJ.ae_eq hn.symm)
  rw [eLpNorm_congr_ae hn] at hbound
  refine ⟨H, has_column_divergence_congr_current hJ'eq hD, hHc, hHs, hskew, hbound, fun i j => ?_⟩
  have hs := tsupport_sobolevMatrix_entry_subset H i j
  exact restrict_mem_w10pGraph_of_compact_support Fact.out ENNReal.ofReal_ne_top hU.isOpen (H i j)
    (hHc.isCompact.of_isClosed_subset isClosed_closure hs) (hs.trans hHs)

/-- The Section 4 of an earlier version solve-ball homotopy gives a continuous Sobolev skew
potential with zero boundary values, compact closure support, and the
ambient column divergence for the prescribed density. -/
theorem exists_solveBall_skew_potential {d : ℕ} (hd : 2 ≤ d)
    {c : Vec d} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : (d : ℝ) < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c (R / 4)) (hθone : ∫ y, θ y = 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {J : Vec d → Vec d}, AEMeasurable J volume →
      tsupport J ⊆ euclideanClosedBall c R → is_solenoidal J →
      MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
      ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
        sobolevMatrix H = skewHomotopy θ J ∧ Continuous (sobolevMatrix H) ∧
        has_column_divergence (sobolevMatrix H) J ∧ tsupport (sobolevMatrix H) ⊆ euclideanClosedBall c R ∧
        (∀ x i j, sobolevMatrix H x j i = -sobolevMatrix H x i j) ∧
        matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume ∧
        ∀ i j, ((H i j).restrict (isOpen_euclideanBall c R) (subset_univ _)).toW1pGraph ∈
          (w10pGraphClosedSubmodule (p := ENNReal.ofReal p) (isOpen_euclideanBall c R)).toSubmodule := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, h⟩ := supported_closedBall_skewHomotopy_sobolev_bound_of_density hd hR (hd'.trans hp.le)
    hθ hθc hθs hθone
  refine ⟨C, hC, ?_⟩
  intro J hm hJs hdiv hJ
  obtain ⟨J', hm', hJ's, hJ'eq⟩ := exists_measurable_current_of_aemeasurable hm
    (isClosed_euclideanClosedBall c R) hJs
  have hn : (fun x => vecEuclideanNorm (J' x)) =ᵐ[volume] (fun x => vecEuclideanNorm (J x)) :=
    hJ'eq.mono fun _ hx => congrArg vecEuclideanNorm hx
  have hJ'p := hJ.ae_eq hn.symm
  obtain ⟨H, hH, hD, hHs, hskew, hbound⟩ := h hm' hJ's (is_solenoidal_congr_current hJ'eq.symm hdiv) hJ'p
  have hJc : HasCompactSupport J' := (isCompact_euclideanClosedBall c hR.le).of_isClosed_subset isClosed_closure hJ's
  have hlarge : euclideanClosedBall c R ⊆ euclideanBall c (R + 1) :=
    euclideanClosedBall_subset_euclideanBall hR.le (by linarith)
  have hsub : euclideanBall c (R / 4) ⊆ euclideanBall c (R + 1) := euclideanBall_mono (by positivity) (by linarith)
  have hcont : Continuous (sobolevMatrix H) := by
    rw [hH]
    exact continuous_skewHomotopy hd (hθ.of_le (by simp)) hθc hm' hJc (by positivity) hp
      ((subset_tsupport _).trans (hθs.trans hsub)) ((subset_tsupport _).trans (hJ's.trans hlarge)) hJ'p
  rw [eLpNorm_congr_ae hn] at hbound
  refine ⟨H, hH.trans (skewHomotopy_congr_current θ hJ'eq), hcont,
    has_column_divergence_congr_current hJ'eq hD, hHs, hskew, hbound, fun i j => ?_⟩
  exact restrict_mem_w10pGraph_of_closedBall_support Fact.out ENNReal.ofReal_ne_top hR (H i j)
    ((tsupport_sobolevMatrix_entry_subset H i j).trans hHs)

end IsotropicDrift.Foundations.DeRham

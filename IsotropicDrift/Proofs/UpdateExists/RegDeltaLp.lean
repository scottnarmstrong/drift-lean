/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegSum
public import IsotropicDrift.Proofs.UpdateExists.RegGlue
public import IsotropicDrift.Proofs.UpdateExists.RegPatch
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Foundations.UpdateKernel.Skew

/-!
# `Δχ_ν` and `Δh_ν` are in `W^{1,2d}_loc` (Section 11)

Together with the weak gradients of `RegDelta` (the product rule, in `H¹_loc`), the values and
gradients of `Δχ_ν = ψ_ν + Σ_D w_{ν,D}` and `Δh_ν = 𝕛_ν + Σ_D P_{ν,D}` are in `L^{2d}_loc`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- **The substep corrections are in `W^{1,2d}_loc`** (Section 11). -/
theorem linb_delta_regular (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hA : ∀ ν < nSub d, UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : UpdateLinearBlock p kit dat n σ Pm st ω)
    (hcl : LinPatchClauses p kit dat n σ Pm st ω) {B : ℝ}
    (hpsi : ∀ ν < nSub d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      |psiNu p dat n σ Pm st ω ν x| ≤ B) (ν : ℕ) (hν : ν < nSub d) :
    ∃ (Dc : Vec d → Vec d) (DH : Fin d → Fin d → Vec d → Vec d),
      UpdResH1 (updResDeltaChi p dat n σ Pm st ω ν) Dc ∧
      MemLpLocOn univ (2 * d : ℕ) (updResDeltaChi p dat n σ Pm st ω ν) ∧
      (∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => Dc x k)) ∧
      ∀ i j, UpdResH1 (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) (DH i j) ∧
        MemLpLocOn univ (2 * d : ℕ) (fun x => updResDeltaH p kit dat n σ Pm st ω ν x i j) ∧
        ∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => DH i j x k) := by
  classical
  have hd0 : 0 < d := by omega
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  choose! Dw DP hP using hcl ν hν
  have hS : 0 < substepScale p n (ν + 1) := hG.scale_pos ν
  have hJ : ∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => jNu p kit dat n σ Pm st ω ν x k) :=
    fun k K hK _ => ((hdat.2.2.2.2 ν hν).2.2.1 K hK).1 k
  have hjj : ∀ i j : Fin d, ∃ Dj : Vec d → Vec d,
      UpdResH1 (fun x => jjNu p kit dat n σ Pm st ω ν x i j) Dj ∧
        MemLpLocOn univ (2 * d : ℕ) (fun x => jjNu p kit dat n σ Pm st ω ν x i j) ∧
        ∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => Dj x k) := fun i j =>
    linb_exists_w1p_of_balls (p := ((2 * d : ℕ) : ℝ≥0∞)) h2 fun k =>
      Foundations.UpdateKernel.memW1p_updateSkew_on_ball hd kit hΦ hS hJ 0
        (show (0 : ℝ) < k + 1 by positivity) i j
  choose Dj hDj1 hDj2 hDj3 using hjj
  have hpatch : ∀ D ∈ selectedHoles p n Pm st ω,
      MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ (Dw D) ∧
      HasWeakGradientOn univ (dat.lin ν D).w (Dw D) ∧
      IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P (DP D) ∧
      ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.lin ν D).w x = 0 :=
    fun D hD => ⟨(hP D hD).1, (hP D hD).2.1, (hP D hD).2.2.1, (hP D hD).2.2.2.1,
      (hP D hD).2.2.2.2.1⟩
  obtain ⟨hχ, hH⟩ := linb_delta_h1 hd0 hG (hA ν hν) hdat hν hDj1 hpatch
  have hsupp : ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume,
      x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).w x = 0 ∧ Dw D x = 0 ∧ (dat.lin ν D).P x = 0 ∧ ∀ i j, DP D i j x = 0 :=
    fun D hD => linb_correction_support hdat hν hG hD (hP D hD).2.1 (hP D hD).2.2.1
      (hP D hD).2.2.2.1 hd0 (hP D hD).2.2.2.2.1
  have hvol {f : Vec d → ℝ} (hf : MemLp f (2 * d : ℕ) (volume.restrict univ)) :
      MemLp f (2 * d : ℕ) volume := by rwa [Measure.restrict_univ] at hf
  refine ⟨fun x => updResGradPsi p dat n σ Pm st ω ν x +
      ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw D x,
    fun i j x => Dj i j x + ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP D i j x, hχ, ?_, ?_,
    fun i j => ⟨hH i j, ?_, ?_⟩⟩
  · intro K hK _
    have hψ := (linb_psi_h1 hG (hA ν hν) hdat hν).1 K hK (subset_univ _)
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hψ' : MemLp (psiNu p dat n σ Pm st ω ν) (2 * d : ℕ) (volume.restrict K) :=
      MemLp.of_bound hψ.aestronglyMeasurable B (ae_restrict_of_ae (hpsi ν hν))
    have hw := linb_selected_sum_locLp hG (g := fun D x => (dat.lin ν D).w x)
      (fun D hD => (hP D hD).1) (fun D hD => (hsupp D hD).mono fun x hx h => (hx h).1) hK
    exact hψ'.add hw
  · intro k K hK _
    have h1 := linb_gradPsi_locLp hd hG (hA ν hν) hdat hν hK k
    have h2' := linb_selected_vecsum_locLp hG (g := Dw) k
      (fun D hD => hvol ((hP D hD).2.1 k)) (fun D hD => (hsupp D hD).mono fun x hx h =>
        (hx h).2.1) hK
    exact h1.add h2'
  · intro K hK _
    have hPsum := linb_selected_matsum_locLp hG (g := fun D => (dat.lin ν D).P) i j
      (fun D hD => hvol ((hP D hD).2.2.2.1.1 i j))
      (fun D hD => (hsupp D hD).mono fun x hx h => (hx h).2.2.1) hK
    exact (hDj2 i j K hK (subset_univ _)).add hPsum
  · intro k K hK _
    have h2' := linb_selected_vecsum_locLp hG (g := fun D => DP D i j) k
      (fun D hD => hvol ((hP D hD).2.2.2.1.2.2 i j k)) (fun D hD => (hsupp D hD).mono
        fun x hx h => (hx h).2.2.2 i j) hK
    exact (hDj3 i j k K hK (subset_univ _)).add h2'

end IsotropicDrift.Construction

end

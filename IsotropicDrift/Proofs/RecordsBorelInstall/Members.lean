/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.RecordsBorelInstall.Listing
import IsotropicDrift.Foundations.MeasFields.RandomSums

/-!
# Members of the admitted groups: the cutoff `θ_γ` and the new labels (Section 13)

A measurable listing of the candidates (members) of the admitted groups, with measurable centres
and radii, gives

* `θ_γ = 1 - ∏_{α ∈ γ} (1 - φ_α)` (Section 13) a jointly measurable version: a finite random product of
  the cutoffs `φ_α`, which are built from `dist_n`;
* the new labels `(x_α, r̃_α, t)` of the candidates of the admitted groups (Section 13) a measurable
  configuration, if the listing of the labels is injective.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields PDE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **A jointly measurable version of `θ_γ`** along the listing of the admitted groups, from the
listing of their members. -/
theorem exists_measurable_theta (n : ℕ) (c : Ω → RepairCtx d) {I J : Type*} [Countable J]
    (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I) (cand : J → Ω → CandBall d)
    (T : Ω → Set J) (hcc : ∀ j, Measurable fun ω => (cand j ω).center)
    (hcr : ∀ j, Measurable fun ω => (cand j ω).radius)
    (hT : ∀ j, MeasurableSet {ω | j ∈ T ω}) (hfinT : ∀ ω, (T ω).Finite)
    (hinj : ∀ ω, i ∈ S ω → InjOn (fun j => cand j ω) (T ω))
    (himg : ∀ ω, i ∈ S ω → (fun j => cand j ω) '' T ω = (ℓ i ω).ancestry)
    (hdist : Measurable fun q : Ω × Vec d × Vec d =>
      distN (c q.1).p ((c q.1).st n).labels q.2.1 q.2.2) :
    ∃ Θ : Ω × Vec d → ℝ, Measurable Θ ∧ ∀ ω, i ∈ S ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), Θ (ω, x) = (c ω).theta n (ℓ i ω) x := by
  classical
  let φ : J → Ω × Vec d → ℝ := fun j q =>
    min 1 (max (3.92 * (cRad d * (cand j q.1).radius) -
      distN (c q.1).p ((c q.1).st n).labels q.2 (cand j q.1).center) 0 /
      (0.42 * (cRad d * (cand j q.1).radius)))
  have hφ : ∀ j, Measurable (φ j) := fun j => by
    have hmap : Measurable fun q : Ω × Vec d => (q.1, q.2, (cand j q.1).center) :=
      measurable_fst.prodMk (measurable_snd.prodMk ((hcc j).comp measurable_fst))
    have h1c := hdist.comp hmap
    have h1 : Measurable fun q : Ω × Vec d =>
        distN (c q.1).p ((c q.1).st n).labels q.2 (cand j q.1).center := h1c
    have h2 : Measurable fun q : Ω × Vec d => cRad d * (cand j q.1).radius :=
      ((hcr j).comp measurable_fst).const_mul _
    have h3 : Measurable fun q : Ω × Vec d => (3.92 : ℝ) * (cRad d * (cand j q.1).radius) -
        distN (c q.1).p ((c q.1).st n).labels q.2 (cand j q.1).center := (h2.const_mul _).sub h1
    have h4 : Measurable fun q : Ω × Vec d => max ((3.92 : ℝ) * (cRad d * (cand j q.1).radius) -
        distN (c q.1).p ((c q.1).st n).labels q.2 (cand j q.1).center) 0 :=
      h3.max measurable_const
    have h5 : Measurable fun q : Ω × Vec d => (0.42 : ℝ) * (cRad d * (cand j q.1).radius) :=
      h2.const_mul _
    exact Measurable.min measurable_const (h4.div h5)
  have hF : ∀ j, HasMeasVersion volume (fun (ω : Ω) (x : Vec d) => 1 - φ j (ω, x)) := fun j =>
    HasMeasVersion.of_measurable (measurable_const.sub (hφ j))
  obtain ⟨G, hG, hGF⟩ := HasMeasVersion.finprod_mem_random (μ := volume) (S := T) hT hfinT hF
  refine ⟨fun q => 1 - G q, measurable_const.sub hG, fun ω hω => ?_⟩
  filter_upwards [hGF ω] with x hx
  rw [hx]
  unfold RepairCtx.theta
  rw [← himg ω hω, finprod_mem_image (hinj ω hω)]
  rfl

/-- **The new labels are a measurable configuration**, from the listings of the admitted groups
and of their members, if the induced listing of the labels is injective (the candidates of one
step are separated, so distinct candidates have distinct centres). -/
theorem measurable_newLabels_of_listing (n : ℕ) (c : Ω → RepairCtx d) {I J : Type*} [Countable I]
    [Countable J] (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (cand : I → J → Ω → CandBall d)
    (T : I → Ω → Set J) (hcc : ∀ i j, Measurable fun ω => (cand i j ω).center)
    (hcr : ∀ i j, Measurable fun ω => (cand i j ω).radius)
    (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) (hT : ∀ i j, MeasurableSet {ω | j ∈ T i ω})
    (hadm : ∀ ω, (fun i => ℓ i ω) '' S ω = (c ω).admitted n)
    (himg : ∀ ω i, i ∈ S ω → (fun j => cand i j ω) '' T i ω = (ℓ i ω).ancestry)
    (hinj : ∀ ω, InjOn (fun k : I × J =>
      (⟨(cand k.1 k.2 ω).center, (cand k.1 k.2 ω).radius, n + 1⟩ : Label d))
      {k | k.1 ∈ S ω ∧ k.2 ∈ T k.1 ω}) :
    @Measurable Ω (Set (Label d)) _ (configSigma (Label d)) fun ω => (c ω).newLabels n := by
  refine measurable_config_of_listing
    (ℓ := fun (k : I × J) (ω : Ω) =>
      (⟨(cand k.1 k.2 ω).center, (cand k.1 k.2 ω).radius, n + 1⟩ : Label d))
    (S := fun ω => {k : I × J | k.1 ∈ S ω ∧ k.2 ∈ T k.1 ω}) (fun k => ?_) (fun k => ?_) hinj
    (fun ω => ?_)
  · refine measurable_comap_iff.2 ?_
    exact (hcc k.1 k.2).prodMk ((hcr k.1 k.2).prodMk measurable_const)
  · exact (hS k.1).inter (hT k.1 k.2)
  · ext β
    simp only [mem_image, mem_ofPred_eq, RepairCtx.newLabels, ← hadm ω]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨ℓ k.1 ω, ⟨k.1, hk1, rfl⟩, cand k.1 k.2 ω, ?_, rfl⟩
      rw [← himg ω k.1 hk1]
      exact ⟨k.2, hk2, rfl⟩
    · rintro ⟨γ, ⟨i, hi, rfl⟩, α, hα, rfl⟩
      rw [← himg ω i hi] at hα
      obtain ⟨j, hj, rfl⟩ := hα
      exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

end IsotropicDrift.Proofs.RecordsBorelInstall

end

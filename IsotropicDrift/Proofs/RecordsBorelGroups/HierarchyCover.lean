/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Cover
public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.RecordsBorelGroups.RandomSets
import IsotropicDrift.Proofs.Enlargement.FiniteConfigurations
import IsotropicDrift.Proofs.Fill.ConfigurationEnumeration
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.Measurable
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateMeasurable.ConfigEnumeration
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The retained balls of the fixed obstacles of a random hierarchy are listed (Section 7, Section 13)

For a random admissible hierarchy whose labels are listed, the retained balls of the fixed
obstacle on a rescaled list of the labels (the holes `𝒟(ℋ)` and the old obstacle `𝒦(ℋ)`) form a
listed random family of balls of positive radius.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {d : ℕ}

/-- A listed random set is a measurable random configuration. -/
theorem rbg_measurable_config_of_listed {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {X : Ω → Set Z} (hX : RbgListed X) :
    @Measurable Ω (Set Z) _ (configSigma Z) X := by
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := hX
  refine measurable_of_configuration_counts fun E hE => ?_
  have he : (fun ω => (X ω ∩ E).encard) =
      fun ω => ({i | i ∈ S ω ∧ ℓ i ω ∈ E} : Set ℕ).encard := by
    funext ω
    have h1 : X ω ∩ E = (fun i => ℓ i ω) '' {i | i ∈ S ω ∧ ℓ i ω ∈ E} := by
      rw [← himg ω]
      ext z
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hz⟩
        exact ⟨i, ⟨hi, hz⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
    rw [h1, ((hinj ω).mono fun i hi => hi.1).encard_image]
  rw [he]
  exact rbg_measurable_encard fun i => (hS i).and
    (measurableSet_setOfPred.1 (hℓ i hE))

private theorem exists_lball_real_embedding (d : ℕ) :
    ∃ e : LBall d → ℝ, MeasurableEmbedding e := by
  obtain ⟨eL, heL⟩ := exists_fillLabel_real_embedding d
  let φ : LBall d ≃ᵐ Label d × PDE.Vec d × ℝ :=
    { toEquiv := ⟨fun B => (B.label, B.center, B.radius), fun t => ⟨t.1, t.2.1, t.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
      measurable_toFun := Measurable.of_comap_le le_rfl
      measurable_invFun := by
        apply Measurable.of_comap_le
        change (MeasurableSpace.comap (fun B : LBall d => (B.label, B.center, B.radius))
          inferInstance).comap _ ≤ _
        rw [MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_id (m := (inferInstance :
          MeasurableSpace (Label d × PDE.Vec d × ℝ)))).le }
  refine ⟨embeddingReal (ℝ × PDE.Vec d × ℝ) ∘ Prod.map eL id ∘ φ, ?_⟩
  exact (measurableEmbedding_embeddingReal _).comp
    ((heL.prodMap MeasurableEmbedding.id).comp φ.measurableEmbedding)

/-- **The retained balls of a rescaled list of a random admissible hierarchy are listed.** -/
theorem rbg_exists_obstacle_cover (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (k : ℕ) {Ω : Type} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy S k (H ω)) → RbgListed H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d → ∀ f : Label d → LBall d, Measurable f →
        (∀ β, (f β).label = β) → (∀ ω, IsRescaledList (H ω) A (f '' H ω)) →
        ∃ C : RbgCover Ω d, ∀ ω, C.balls ω = obstacleBalls 2.50 (f '' H ω) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_measurable hd)
    (fixed_obstacle_attached hd))
  intro K α S ⟨hmeas, hatt⟩ k Ω _ H hH hlist A hA1 hA f hf hlab hres
  let Bs : Ω → Set (LBall d) := fun ω => obstacleBalls 2.50 (f '' H ω)
  have hpos : ∀ ω, ∀ B ∈ Bs ω, 0 < B.radius := fun ω B hB =>
    retained_member_pos hd (hH ω) (hres ω) (by norm_num) le_rfl hB
  have hconf : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d))
      (fun ω => f '' H ω) := by
    have hinj : Function.Injective f := fun a b h => by
      rw [← hlab a, ← hlab b, h]
    have h := measurable_configuration_image_inter
      (rbg_measurable_config_of_listed hlist) hf hinj (A := univ) MeasurableSet.univ
    simp only [inter_univ] at h
    exact h
  have hBs : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d)) Bs := by
    let Y := {L : Set (LBall d) // ∃ G, IsAdmissibleHierarchy S k G ∧ IsRescaledList G A L}
    let : MeasurableSpace Y := MeasurableSpace.comap Subtype.val (configSigma (LBall d))
    let φ : Ω → Y := fun ω => ⟨f '' H ω, H ω, hH ω, hres ω⟩
    have hφ : Measurable φ := by
      apply Measurable.of_comap_le
      change MeasurableSpace.comap φ (MeasurableSpace.comap Subtype.val
        (configSigma (LBall d))) ≤ _
      rw [MeasurableSpace.comap_comp]
      exact hconf.comap_le
    exact (hmeas k A 2.50 hA1 hA (by norm_num) le_rfl).comp hφ
  let W : ℕ → Set (LBall d) := fun m => (fun B : LBall d => ⌊‖B.label.center‖⌋₊) ⁻¹' {m}
  have hcenter : Measurable fun B : LBall d => B.label.center :=
    (continuous_label_center.comp continuous_ball_label).measurable
  have hfin : ∀ ω m, (Bs ω ∩ W m).Finite := by
    intro ω m
    have hr : IsRescaledList (H ω) (2 * cRad d * cAttach d) (Bs ω) :=
      (hatt k (H ω) (hH ω) _ hA1 hA _ (hres ω) 2.50 (by norm_num) le_rfl).2.2.1.1
    have hl := (hH ω).1.2 (Metric.closedBall 0 ((m : ℝ) + 1)) Metric.isBounded_closedBall
    refine Set.Finite.of_finite_image (f := LBall.label) (hl.subset ?_)
      (hr.1.mono inter_subset_left)
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(hr.2 B hB.1).1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ⌊‖B.label.center‖⌋₊ = m := hB.2
    have h2 := Nat.lt_floor_add_one ‖B.label.center‖
    rw [h1] at h2
    exact h2.le
  have : Nonempty (LBall d) := ⟨⟨⟨0, 0, 0⟩, 0, 0⟩⟩
  obtain ⟨e, he⟩ := exists_lball_real_embedding d
  obtain ⟨ℓ, T, hℓ, hT, hinj, himg⟩ := exists_measurable_config_listing e he hBs (W := W)
    (fun m => (Measurable.nat_floor (measurable_norm.comp hcenter)) (measurableSet_singleton m))
    (fun m m' hne => Set.disjoint_left.2 fun B h h' => hne (h.symm.trans h'))
    (fun B => ⟨_, rfl⟩) hfin
  have hlisted : RbgListed Bs := rbg_listed_of_injOn hℓ
    (fun i => measurableSet_setOfPred.1 (hT i)) hinj himg
  obtain ⟨m, U, hm, hU, -, hmimg⟩ := hlisted
  refine ⟨⟨m, U, hm, hU, fun ω i hi => hpos ω _ ?_⟩, hmimg⟩
  rw [← hmimg ω]
  exact ⟨i, hi, rfl⟩

end IsotropicDrift.Proofs.RecordsBorelGroups

end

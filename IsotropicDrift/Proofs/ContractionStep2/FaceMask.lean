/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Enlargement.FiniteConfigurations
import IsotropicDrift.Proofs.Hierarchy.ConfigurationRoutes
import IsotropicDrift.Proofs.ContractionStep.FailureLocal
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-! # Joint measurability of the face replacement region (Section 10) -/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem label_toTuple_injective : Function.Injective (Label.toTuple (d := d)) := by
  intro β γ h
  exact congrArg (fun t : Vec d × ℝ × ℕ => (⟨t.1, t.2.1, t.2.2⟩ : Label d)) h

/-- Borel label counts give a jointly measurable face replacement mask,
including the detector test against the frontier. -/
theorem measurableSet_face_mask {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Set (Label d)}
    (hH : ∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard)
    {Q : Set (Vec d)} (hQ : IsOpen Q) (K : DimensionalConstants d) :
    MeasurableSet {z : Ω × Vec d | z.2 ∈
      ⋃ β ∈ H z.1, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))} := by
  let Z := Vec d × ℝ × ℕ
  let F (z : Ω × Vec d) : Set Z := Label.toTuple '' H z.1
  have hF : @Measurable (Ω × Vec d) (Set Z) _ (configSigma Z) F := by
    have hc : @Measurable Ω (Set (Label d)) _ (configSigma (Label d)) H :=
      measurable_of_configuration_counts hH
    have hT : Measurable (Label.toTuple (d := d)) := comap_measurable _
    have hi := measurable_configuration_image_inter hc hT label_toTuple_injective
      (A := univ) MeasurableSet.univ
    have hfst : Measurable (fun z : Ω × Vec d => z.1) := measurable_fst
    have hcomp := hi.comp hfst
    simpa only [inter_univ, Function.comp_def, F, Z] using hcomp
  let O : Set (Vec d × (Fin 1 → Z)) := {t |
    t.1 ∈ Q ∧
    (∃ y ∈ frontier Q, vecEuclideanNorm (y - (t.2 0).1) < K.rSep * (t.2 0).2.1) ∧
    vecEuclideanNorm (t.1 - (t.2 0).1) < 4 * (cRad d * (t.2 0).2.1)}
  have hEval : Continuous (fun t : Vec d × (Fin 1 → Z) => t.2 0) :=
    (continuous_apply 0).comp continuous_snd
  have hCenter := continuous_fst.comp hEval
  have hRadius := continuous_fst.comp (continuous_snd.comp hEval)
  have hdet : IsOpen {t : Vec d × (Fin 1 → Z) |
      ∃ y ∈ frontier Q, vecEuclideanNorm (y - (t.2 0).1) < K.rSep * (t.2 0).2.1} := by
    rw [show {t : Vec d × (Fin 1 → Z) |
        ∃ y ∈ frontier Q, vecEuclideanNorm (y - (t.2 0).1) < K.rSep * (t.2 0).2.1} =
        ⋃ y ∈ frontier Q, {t : Vec d × (Fin 1 → Z) |
          vecEuclideanNorm (y - (t.2 0).1) < K.rSep * (t.2 0).2.1} from
      by ext t; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]]
    exact isOpen_biUnion fun _ _ => isOpen_lt
      (continuous_vecEuclideanNorm.comp (continuous_const.sub hCenter)) (continuous_const.mul hRadius)
  have hmat : IsOpen {t : Vec d × (Fin 1 → Z) |
      vecEuclideanNorm (t.1 - (t.2 0).1) < 4 * (cRad d * (t.2 0).2.1)} :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_fst.sub hCenter))
      (continuous_const.mul (continuous_const.mul hRadius))
  have hO : IsOpen O := (hQ.preimage continuous_fst).inter (hdet.inter hmat)
  have hmeas := measurableSet_exists_configuration_tuple
    (measurable_snd (α := Ω) (β := Vec d)) hF 1 hO
  convert hmeas using 1
  ext z
  constructor
  · intro hz
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hz
    obtain ⟨he, hQ, hx⟩ := mem_iUnion.mp hb
    refine ⟨fun _ => β.toTuple, fun _ => mem_image_of_mem _ hβ, hQ, ?_, hx⟩
    obtain ⟨y, hyD, hyF⟩ := he
    exact ⟨y, hyF, hyD⟩
  · rintro ⟨t, ht, hQ, ⟨y, hyF, hyD⟩, hx⟩
    obtain ⟨β, hβ, he⟩ := ht 0
    change vecEuclideanNorm (y - (t 0).1) < K.rSep * (t 0).2.1 at hyD
    change vecEuclideanNorm (z.2 - (t 0).1) < 4 * (cRad d * (t 0).2.1) at hx
    rw [← he] at hyD hx
    exact mem_iUnion₂.mpr ⟨β, hβ, mem_iUnion.mpr ⟨⟨y, hyD, hyF⟩, hQ, hx⟩⟩

private theorem detector_hits_window {Q : Set (Vec d)} {r A : ℝ} (hr : 0 < r)
    {β : Label d} (hβ : 0 < β.radius) (hA : A ≤ r)
    (hdet : (eBall β.center A ∩ frontier Q).Nonempty) :
    (eBall β.center β.radius ∩ thicken (3 * r) Q).Nonempty := by
  obtain ⟨y, hy, hyF⟩ := hdet
  have hc : dist β.center y < r := by
    rw [dist_comm, dist_eq_norm]
    exact ((norm_le_vecEuclideanNorm _).trans_lt hy).trans_le hA
  obtain ⟨z, hzQ, hzy⟩ := Metric.mem_closure_iff.mp hyF.1 r hr
  refine ⟨β.center, eBall_center_mem hβ, Or.inr ⟨z, hzQ, ?_⟩⟩
  have ht := dist_triangle β.center y z
  linarith only [ht, hc, hzy, hr]

private theorem thicken_cube_subset_ball {u : Vec d} {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    thicken s (cube u R) ⊆ Metric.ball u (R / 2 + s) := by
  rw [Foundations.PoincareForms.cube_eq_metric_ball _ hR]
  intro x hx
  rw [Metric.mem_ball]
  rcases hx with hx | ⟨y, hy, hxy⟩
  · have h := Metric.mem_ball.mp hx
    linarith only [h, hs]
  · have h := Metric.mem_ball.mp hy
    exact (dist_triangle x y u).trans_lt (by linarith only [h, hxy])

/-- The face replacement in the paper is local with reach `15 r_n`.
The detector width allows the mask to be formed from the label counts in the smaller window. -/
theorem measurableSet_face_mask_of_induction {Ω : Type*} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω}
    {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n)
    (hwidth : ∀ ω, InRealizationSpace p.Lam ω → ∀ β ∈ (run.state n ω).labels,
      p.K.rSep * β.radius ≤ p.S.r n)
    (x : Vec d) {R : ℝ} (hR : 0 < R) :
    MeasurableSet[(realSigmaOn p.Lam (p.S.m n) (thicken (15 * p.S.r n) (cube x R))).prod
      inferInstance] {z : RealSpace d p.Lam × Vec d | z.2 ∈
        ⋃ β ∈ (run.state n z.1.val).labels,
          ⋃ (_ : (eBall β.center (p.K.rSep * β.radius) ∩ frontier (cube x R)).Nonempty),
            cube x R ∩ eBall β.center (4 * (cRad d * β.radius))} := by
  let r := p.S.r n
  let Q := cube x R
  let U := thicken (3 * r) Q
  let W := thicken (15 * r) Q
  let m := realSigmaOn p.Lam (p.S.m n) W
  let _ : MeasurableSpace (RealSpace d p.Lam) := m
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hQ := Foundations.PoincareForms.isOpen_cube x R
  have hU : IsOpen U := by
    have hu : U = Q ∪ ⋃ y ∈ Q, Metric.ball y (3 * r) := by
      ext z
      simp only [U, thicken, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop, Metric.mem_ball]
    rw [hu]
    exact hQ.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset (thicken_cube_subset_ball hR (by positivity))
  have hUW : thicken (12 * r) U ⊆ W := by
    intro z hz
    rcases hz with (hz | ⟨y, hy, hzy⟩) | ⟨y, hy | ⟨t, ht, hyt⟩, hzy⟩
    · exact Or.inl hz
    · exact Or.inr ⟨y, hy, by linarith only [hzy, hr]⟩
    · exact Or.inr ⟨y, hy, by linarith only [hzy, hr]⟩
    · exact Or.inr ⟨t, ht, by linarith only [hzy, hyt, dist_triangle z y t]⟩
  let H (ω : RealSpace d p.Lam) := labelsMeeting U (run.state n ω.val).labels
  have hH : ∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard := by
    intro E hE
    exact ((hInd.h1_state.1 U hU hUb).2.1 E hE).mono (realSigmaOn_mono_region hUW) le_rfl
  change MeasurableSet _
  refine (measurableSet_face_mask hH hQ p.K).congr ?_
  ext z
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hdet, hz⟩
    exact ⟨β, hβ.1, hdet, hz⟩
  · rintro ⟨β, hβ, hdet, hz⟩
    have hpos := ((hInd.h2 z.1.val z.1.property).1.1.1 β hβ).1
    have hdet' := detector_hits_window hr hpos (hwidth z.1.val z.1.property β hβ) hdet
    exact ⟨β, ⟨hβ, hdet'⟩, hdet, hz⟩

end IsotropicDrift.Construction

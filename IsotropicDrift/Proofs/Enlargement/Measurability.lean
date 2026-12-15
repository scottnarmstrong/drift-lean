/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.FiniteConfigurations
import IsotropicDrift.Proofs.Enlargement.FiniteStages
import IsotropicDrift.Proofs.Enlargement.Locality
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-!
# Borel measurability of enlargement

A count in a bounded window of label centers can be evaluated from finitely
many input labels by locality. Increasing the window recovers the whole
count in the counting sigma algebra.
-/

public section

open Set PDE MeasureTheory
open scoped ENNReal ENat

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem label_coordinates_left_inv (β : Label d) :
    enlargementLabelOfCoordinates β.toTuple = β := by cases β; rfl

private theorem label_coordinates_right_inv (z : EnlargementLabelCoordinates d) :
    (enlargementLabelOfCoordinates z).toTuple = z := by rcases z with ⟨_, _, _⟩; rfl

private theorem measurable_label_coordinates : Measurable (Label.toTuple : Label d → EnlargementLabelCoordinates d) :=
  Measurable.of_comap_le le_rfl

private theorem measurable_label_from_coordinates :
    Measurable (enlargementLabelOfCoordinates : EnlargementLabelCoordinates d → Label d) := by
  apply measurable_comap_iff.2
  have h : Label.toTuple ∘ enlargementLabelOfCoordinates = (id : EnlargementLabelCoordinates d → _) :=
    funext label_coordinates_right_inv
  rw [h]
  exact measurable_id

private theorem measurable_ball_label : Measurable (LBall.label : LBall d → Label d) :=
  measurable_fst.comp (Measurable.of_comap_le
    (f := fun B : LBall d => (B.label, B.center, B.radius)) le_rfl)

private theorem label_norm_measurable : Measurable (fun β : Label d => vecEuclideanNorm β.center) :=
  measurable_vecEuclideanNorm.comp (measurable_label_coordinates.fst)

private noncomputable def countFiniteArray {N : ℕ} (n : ℕ) (i : Fin 8) (E : Set (LBall d))
    (L : Fin N → EnlargementLabelCoordinates d) : ℕ∞ :=
  open Classical in
  let P := finiteWBallArray n L i
  ((Finset.univ.filter fun j => 0 < (P j).2 ∧
    (⟨enlargementLabelOfCoordinates (L j), (P j).1, (P j).2⟩ : LBall d) ∈ E).card : ℕ)

private theorem measurable_countFiniteArray {N : ℕ} (n : ℕ) (i : Fin 8)
    {E : Set (LBall d)} (hE : MeasurableSet E) :
    Measurable (countFiniteArray (N := N) n i E) := by
  classical
  let X := Fin N → EnlargementLabelCoordinates d
  let P (L : X) := finiteWBallArray n L i
  have hp : Measurable P := measurable_finiteWBallArray measurable_id n i
  let B (j : Fin N) (L : X) : LBall d := ⟨enlargementLabelOfCoordinates (L j), (P L j).1, (P L j).2⟩
  have hb (j : Fin N) : Measurable (B j) := by
    apply measurable_comap_iff.2
    exact (measurable_label_from_coordinates.comp (measurable_pi_apply j)).prodMk
      ((measurable_pi_apply j).comp hp)
  let bit (L : X) (j : Fin N) := if 0 < (P L j).2 ∧ B j L ∈ E then true else false
  have hbit : Measurable bit := by
    apply measurable_pi_iff.mpr
    intro j
    exact Measurable.ite ((measurableSet_lt measurable_const ((measurable_pi_apply j).comp hp).snd).inter
      (hE.preimage (hb j))) measurable_const measurable_const
  let c (v : Fin N → Bool) : ℕ∞ := ((Finset.univ.filter fun j => v j).card : ℕ)
  have hm := (measurable_of_countable c).comp hbit
  convert hm using 1
  funext L
  change ((Finset.univ.filter (fun j => 0 < (P L j).2 ∧ B j L ∈ E)).card : ℕ∞) =
    ((Finset.univ.filter (fun j => bit L j)).card : ℕ∞)
  apply congrArg (fun U : Finset (Fin N) => (U.card : ℕ∞))
  apply Finset.filter_congr
  intro j _
  by_cases h : 0 < (P L j).2 ∧ B j L ∈ E
  · rw [show bit L j = true from ite_eq_left h]
    exact ⟨fun _ => rfl, fun _ => h⟩
  · rw [show bit L j = false from ite_eq_right h]
    exact ⟨fun hf => (h hf).elim, fun hf => (Bool.false_ne_true hf).elim⟩

private theorem countFiniteArray_eq {N : ℕ} (n : ℕ) (i : Fin 8) (E : Set (LBall d))
    (L : Fin N → EnlargementLabelCoordinates d) (hL : Function.Injective L) :
    countFiniteArray n i E L = (liveTrialBalls L (finiteWBallArray n L i) ∩ E).encard := by
  classical
  let P := finiteWBallArray n L i
  let B (j : Fin N) : LBall d := ⟨enlargementLabelOfCoordinates (L j), (P j).1, (P j).2⟩
  let A := Finset.univ.filter fun j => 0 < (P j).2 ∧ B j ∈ E
  have hb : Function.Injective B := by
    intro j k he
    apply hL
    have hl := congrArg (fun C : LBall d => C.label.toTuple) he
    simpa only [B, label_coordinates_right_inv] using hl
  have he : liveTrialBalls L P ∩ E = B '' (A : Set (Fin N)) := by
    ext C
    constructor
    · rintro ⟨⟨⟨j, rfl⟩, hp⟩, hc⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hc⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨_, hp, he⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨mem_range_self j, hp⟩, he⟩
  change (A.card : ℕ∞) = (liveTrialBalls L P ∩ E).encard
  rw [he, hb.encard_image, encard_coe_eq_coe_finsetCard]

private theorem admissible_subset {S : ScaleParameters K α} {m : ℕ}
    {H T : Set (Label d)} (hH : IsAdmissibleHierarchy S m H) (hT : T ⊆ H) :
    IsAdmissibleHierarchy S m T := by
  refine ⟨⟨fun β hb => hH.1.1 β (hT hb), fun E hE =>
    (hH.1.2 E hE).subset fun β hb => ⟨hT hb.1, hb.2⟩⟩,
    fun β hb γ hc => hH.2.1 β (hT hb) γ (hT hc),
    fun β hb => hH.2.2.1 β (hT hb), fun k y => ?_⟩
  exact (encard_mono (show {β ∈ T | β.generation = k ∧ β.center ∈ cube y (S.r k)} ⊆
    {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)}
    from fun β hβ => ⟨hT hβ.1, hβ.2⟩)).trans (hH.2.2.2 k y)

private theorem label_norm_in_window {β : Label d} {r k : ℝ} (hr : 0 < r)
    (hβ : eucInfDist β.center (closedEBall 0 k) ≤ ENNReal.ofReal r) :
    vecEuclideanNorm β.center ≤ k + r + 1 := by
  have ht : eucInfDist β.center (closedEBall 0 k) < ENNReal.ofReal (r + 1) :=
    hβ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr])).2 (by linarith))
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp ht
  obtain ⟨hyW, hy'⟩ := iInf_lt_iff.mp hy
  have hyp := (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr] : 0 < r + 1)).mp hy'
  have htri := vecEuclideanNorm_add_le (β.center - y) y
  rw [sub_add_cancel] at htri
  change vecEuclideanNorm (y - 0) ≤ k at hyW
  rw [sub_zero] at hyW
  linarith only [htri, hyp, hyW]

private theorem phase_count_exhaustion {W E : Set (LBall d)} :
    (W ∩ E).encard = ⨆ k : ℕ, (W ∩ (E ∩ {B | vecEuclideanNorm B.label.center ≤ k})).encard := by
  apply le_antisymm
  · apply ENat.forall_natCast_le_iff_le.mp
    intro k hk
    obtain ⟨T, hT, hTk⟩ := exists_subset_encard_eq hk
    have ht := finite_of_encard_eq_coe hTk
    obtain ⟨c, hc⟩ := (ht.image (fun B : LBall d => vecEuclideanNorm B.label.center)).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_gt c
    rw [← hTk]
    refine (encard_mono ?_).trans (le_iSup (fun k : ℕ =>
      (W ∩ (E ∩ {B | vecEuclideanNorm B.label.center ≤ k})).encard) m)
    intro B hb
    exact ⟨(hT hb).1, (hT hb).2, (hc (mem_image_of_mem _ hb)).trans hm.le⟩
  · apply iSup_le
    intro k
    exact encard_mono fun B hB => ⟨hB.1, hB.2.1⟩

private theorem measurable_iSup_encard {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℕ∞}
    (hf : ∀ k, Measurable (f k)) : Measurable fun x => ⨆ k, f k x := by
  let g (x : Ω) := ⨆ k, f k x
  have hle (a : ℕ∞) : MeasurableSet {x | g x ≤ a} := by
    have he : {x | g x ≤ a} = ⋂ k, f k ⁻¹' Iic a := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iic, g, iSup_le_iff]
    rw [he]
    exact MeasurableSet.iInter fun k => hf k (Set.to_countable _).measurableSet
  have heq (a : ℕ∞) : MeasurableSet {x | g x = a} := by
    have he : {x | g x = a} = {x | g x ≤ a} ∩ (⋃ b : Iio a, {x | g x ≤ b.val})ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun ⟨b, hb⟩ => b.property.not_ge hb⟩
      · rintro ⟨hle, hn⟩
        exact hle.antisymm (le_of_not_gt fun h => hn ⟨⟨g x, h⟩, le_rfl⟩)
    rw [he]
    exact (hle a).inter (MeasurableSet.iUnion (fun b : Iio a => hle b.val)).compl
  intro E _
  have he : g ⁻¹' E = ⋃ a : E, {x | g x = a.val} := by
    ext x
    simp only [mem_preimage, mem_iUnion, Subtype.exists, mem_ofPred_eq]
    exact ⟨fun hx => ⟨g x, hx, rfl⟩, fun ⟨a, ha, he⟩ => he.symm ▸ ha⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => heq a.val

/-- **`p.enlargement`(d)**, Borel measurability (Section 7). -/
theorem enlargement_measurable (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (i : Fin 8),
      @Measurable {H : Set (Label d) // IsAdmissibleHierarchy S (n + 1) H} (Set (LBall d))
        (MeasurableSpace.comap Subtype.val (configSigma (Label d))) (configSigma (LBall d))
        (fun H => wBalls n H.1 i) := by
  apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
  intro K hSep α hα _
  obtain ⟨M, hM⟩ := enlargement_stage_threshold hd hSep hα
  obtain ⟨L, hL⟩ := enlargement_local_threshold hd hSep hα
  refine ⟨max M L, fun S hS n i => ?_⟩
  let Ω := {H : Set (Label d) // IsAdmissibleHierarchy S (n + 1) H}
  let : MeasurableSpace Ω := MeasurableSpace.comap Subtype.val (configSigma (Label d))
  have hΩ : @Measurable Ω (Set (Label d)) _ (configSigma (Label d)) Subtype.val :=
    Measurable.of_comap_le le_rfl
  let r := S.r (n + 1)
  have hr : 0 < r := hierarchy_radius_pos S _
  apply measurable_of_configuration_counts
  intro E hE
  have hm (k : ℕ) :
      Measurable (fun ω : Ω =>
        (wBalls n ω.val i ∩ (E ∩ {B | vecEuclideanNorm B.label.center ≤ k})).encard) := by
    let A : Set (Label d) := {β | vecEuclideanNorm β.center ≤ (k : ℝ) + r + 1}
    let E' : Set (LBall d) := E ∩ {B | vecEuclideanNorm B.label.center ≤ k}
    let F (ω : Ω) : Set (EnlargementLabelCoordinates d) := Label.toTuple '' (ω.val ∩ A)
    have hA : MeasurableSet A := measurableSet_le label_norm_measurable measurable_const
    have hE' : MeasurableSet E' :=
      hE.inter (measurableSet_le (label_norm_measurable.comp measurable_ball_label) measurable_const)
    have hF : @Measurable Ω _ _ (configSigma _) F :=
      measurable_configuration_image_inter hΩ measurable_label_coordinates
        (Function.LeftInverse.injective label_coordinates_left_inv) hA
    have hFin (ω : Ω) : (F ω).Finite := by
      apply Set.Finite.image
      refine (ω.property.1.2 (Metric.closedBall 0 ((k : ℝ) + r + 1))
        Metric.isBounded_closedBall).subset ?_
      intro β hβ
      refine ⟨hβ.1, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact (norm_le_vecEuclideanNorm _).trans hβ.2
    apply measurable_of_finite_configuration hF hFin
    intro N
    refine ⟨countFiniteArray n i E', measurable_countFiniteArray n i hE', ?_⟩
    intro ω e he hRange
    let T := ω.val ∩ A
    have hT : IsAdmissibleHierarchy S (n + 1) T := admissible_subset ω.property inter_subset_left
    have hR : range (fun j => enlargementLabelOfCoordinates (e j)) = T := by
      calc
        _ = enlargementLabelOfCoordinates '' range e := range_comp _ _
        _ = enlargementLabelOfCoordinates '' (Label.toTuple '' T) := by rw [hRange]
        _ = T := (show Function.LeftInverse enlargementLabelOfCoordinates Label.toTuple
          from label_coordinates_left_inv).image_image T
    have hPos (j : Fin N) : 0 < (e j).2.1 :=
      (hT.1.1 _ (hR ▸ mem_range_self j)).1
    have hP := (hM S ((le_max_left _ _).trans hS) n T hT).1
    have hEq : liveTrialBalls e (finiteWBallArray n e i) = wBalls n T i :=
      liveTrialBalls_finiteWBallArray e hR hPos hP n i
    let W := closedEBall (0 : Vec d) k
    have hWin :
        {β ∈ ω.val | eucInfDist β.center W ≤ ENNReal.ofReal r} =
        {β ∈ T | eucInfDist β.center W ≤ ENNReal.ofReal r} := by
      ext β
      exact ⟨fun h => ⟨⟨h.1, label_norm_in_window hr h.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    have hLocal := hL S ((le_max_right _ _).trans hS) n ω.val ω.property T hT W hWin i
    have hCount : wBalls n ω.val i ∩ E' = wBalls n T i ∩ E' := by
      have hIn (H : Set (Label d)) (hH : IsAdmissibleHierarchy S (n + 1) H)
          (B : LBall d) (hB : B ∈ wBalls n H i ∩ E') : B ∈ ballsMeeting W (wBalls n H i) := by
        have h := (wBalls_label_mem_radius_lower (fun β hβ => (hH.1.1 _ hβ).1) n i B hB.1).2.2
        have hx : B.label.center ∈ B.ball := by
          change vecEuclideanNorm (B.label.center - B.center) < B.radius
          rwa [vecEuclideanNorm_sub_comm]
        exact ⟨hB.1, B.label.center, hx, by
          change vecEuclideanNorm (B.label.center - 0) ≤ k
          rw [sub_zero]
          exact hB.2.2⟩
      ext B
      constructor
      · intro hB
        exact ⟨(hLocal ▸ hIn ω.val ω.property B hB).1, hB.2⟩
      · intro hB
        exact ⟨(hLocal.symm ▸ hIn T hT B hB).1, hB.2⟩
    rw [countFiniteArray_eq n i E' e he, hEq]
    exact congrArg Set.encard hCount
  have hex : (fun ω : Ω => (wBalls n ω.val i ∩ E).encard) =
      fun ω : Ω => ⨆ k : ℕ, (wBalls n ω.val i ∩ (E ∩ {B | vecEuclideanNorm B.label.center ≤ k})).encard :=
    funext fun _ => phase_count_exhaustion
  rw [hex]
  exact measurable_iSup_encard hm

end IsotropicDrift.Construction

end

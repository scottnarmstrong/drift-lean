/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Cutoffs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The admission tests (T1)–(T3) of a listed group are events (Section 13)

(T1) counts listed records whose clusters meet a cube; (T2) is an integral over the core
exterior of a jointly measurable version of `θ_γ e'_t`; (T3) says that a measurable set is null
and bounds the diameters of the components of the old obstacle which meet the core annuli.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

namespace RbgStage

variable {m : ℕ} {R : RbgRecords c n} {A : Ω → Set (Record d)} (St : RbgStage R m A)

/-- (T1) for a listed group is an event (Section 13). -/
theorem measurable_T1 (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable fun ω => (c ω).T1 m (St.group g ω) := by
  let J : ℕ → Ω → Set ℕ := fun h ω => {j | (j ∈ R.S ω ∧ R.date j = h) ∧
    (R.cl j ω ∩ cube (St.groups.c g ω) (3 * p.S.r (m + 1))).Nonempty}
  have hJ : ∀ h j, Measurable fun ω => j ∈ J h ω := fun h j =>
    ((R.hS j).and measurable_const).and (rbg_measurable_inter_nonempty (R.hcl j)
      (rbgOpen_cube (St.groups.hc g) _))
  have he : (fun ω => (c ω).T1 m (St.group g ω)) = fun ω => ∀ h : ℕ, m + 1 ≤ h + 9 →
      h + 5 ≤ m + 1 → (J h ω).encard ≤ ((20 + p.S.capN (h + 8) : ℕ) : ℕ∞) := by
    funext ω
    refine forall_congr fun h => propext (forall_congr' fun h9 => forall_congr' fun h5 => ?_)
    have hhn : h ≤ n := by omega
    have hpar : (c ω).p.S.r (m + 1) = p.S.r (m + 1) :=
      congrArg (fun P : ConstructionParams d => P.S.r (m + 1)) (H.par ω)
    have hcap : (c ω).p.S.capN (h + 8) = p.S.capN (h + 8) :=
      congrArg (fun P : ConstructionParams d => P.S.capN (h + 8)) (H.par ω)
    have hset : {q ∈ (c ω).recordsOfDate h |
        ((c ω).cluster q ∩ cube (St.group g ω).center (3 * (c ω).p.S.r (m + 1))).Nonempty} =
        (fun j => R.q j ω) '' J h ω := by
      rw [hpar, R.image ω h hhn]
      ext q
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hne⟩
        rw [R.cluster_eq ω j hj.1] at hne
        exact ⟨j, ⟨hj, hne⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hne⟩, rfl⟩
        refine ⟨⟨j, hj, rfl⟩, ?_⟩
        rw [R.cluster_eq ω j hj.1]
        exact hne
    rw [hset, hcap, ((R.injOn ω).mono fun j hj => hj.1.1).encard_image]
  rw [he]
  refine Measurable.forall fun h => measurable_const.imp (measurable_const.imp ?_)
  exact (measurable_from_top
    (f := fun x : ℕ∞ => x ≤ ((20 + p.S.capN (h + 8) : ℕ) : ℕ∞))).comp
      (rbg_measurable_encard (hJ h))

/-- The graph of the core exterior of a listed group is measurable. -/
theorem measurableSet_coreExterior (g : ℕ) :
    MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ coreExterior (St.group g q.1)} := by
  have he : {q : Ω × PDE.Vec d | q.2 ∈ coreExterior (St.group g q.1)} =
      {q | PDE.vecEuclideanNorm (q.2 - St.groups.c g q.1) < 2 * St.groups.r g q.1 ∧
        ∀ k, k ∈ St.coreIdx g q.1 →
          ¬ PDE.vecEuclideanNorm (q.2 - St.cores.c k q.1) ≤ St.cores.r k q.1} := by
    ext q
    rw [mem_ofPred_eq, mem_ofPred_eq]
    unfold coreExterior
    rw [St.groupCores_eq, biUnion_image]
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
    rfl
  rw [he]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.forall fun k => ?_))
  · exact (rbg_measurable_norm_sub measurable_snd
      ((St.groups.hc g).comp measurable_fst)).lt
        (((St.groups.hr g).comp measurable_fst).const_mul 2)
  · refine ((St.measurable_coreIdx g k).comp measurable_fst).imp (Measurable.not ?_)
    exact (rbg_measurable_norm_sub measurable_snd
      ((St.cores.hc k).comp measurable_fst)).le' ((St.cores.hr k).comp measurable_fst)

/-- (T2) for a listed group is an event (Section 13). -/
theorem measurable_T2 (hd : 0 < d) (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable fun ω => g ∈ St.groups.S ω ∧ (c ω).T2 m (St.group g ω) := by
  obtain ⟨G, hG, hGe⟩ := (H.residual m hm).hasMeasVersion
  let F : Ω × PDE.Vec d → ℝ := fun q =>
    PDE.vecEuclideanNorm (St.thetaIdx p g q • G q)
  have hF : Measurable F := PDE.continuous_vecEuclideanNorm.measurable.comp
    ((St.measurable_thetaIdx H hm g).smul hG)
  let E : Set (Ω × PDE.Vec d) := {q | q.2 ∈ coreExterior (St.group g q.1)}
  have hE : MeasurableSet E := St.measurableSet_coreExterior g
  have hsec : ∀ ω, MeasurableSet (coreExterior (St.group g ω)) := fun ω =>
    measurable_prodMk_left hE
  let e : ℝ := ((2 * d : ℕ) : ℝ≥0∞).toReal
  have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 2 * d ≠ 0 := by omega
    exact_mod_cast this
  have hptop : ((2 * d : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hnorm : Measurable fun ω => (∫⁻ x, E.indicator (fun q => ‖F q‖ₑ ^ e) (ω, x)) ^
      (1 / e) :=
    (Measurable.lintegral_prod_right' ((hF.enorm.pow_const e).indicator hE)).pow_const _
  have he : (fun ω => g ∈ St.groups.S ω ∧ (c ω).T2 m (St.group g ω)) = fun ω =>
      g ∈ St.groups.S ω ∧ ENNReal.ofReal (p.S.r (m + 1) ^ (1 / 2 : ℝ)) *
        (∫⁻ x, E.indicator (fun q => ‖F q‖ₑ ^ e) (ω, x)) ^ (1 / e) ≤
        ENNReal.ofReal (2 * p.S.eps (m + 1) * p.S.bigL (m + 1) ^ (-(5 / 4 : ℝ))) := by
    funext ω
    refine propext (and_congr_right fun hg => ?_)
    have h1 : (c ω).p.S.r (m + 1) = p.S.r (m + 1) :=
      congrArg (fun P : ConstructionParams d => P.S.r (m + 1)) (H.par ω)
    have h2 : 2 * (c ω).p.S.eps (m + 1) * (c ω).p.S.bigL (m + 1) ^ (-(5 / 4 : ℝ)) =
        2 * p.S.eps (m + 1) * p.S.bigL (m + 1) ^ (-(5 / 4 : ℝ)) :=
      congrArg (fun P : ConstructionParams d =>
        2 * P.S.eps (m + 1) * P.S.bigL (m + 1) ^ (-(5 / 4 : ℝ))) (H.par ω)
    have h3 : eLpNorm (fun x => PDE.vecEuclideanNorm
          ((c ω).theta m (St.group g ω) x • (c ω).eNew m x)) ((2 * d : ℕ) : ℝ≥0∞)
          (volume.restrict (coreExterior (St.group g ω))) =
        (∫⁻ x, E.indicator (fun q => ‖F q‖ₑ ^ e) (ω, x)) ^ (1 / e) := by
      have hae : (fun x => PDE.vecEuclideanNorm
            ((c ω).theta m (St.group g ω) x • (c ω).eNew m x)) =ᵐ[volume.restrict
              (coreExterior (St.group g ω))] fun x => F (ω, x) := by
        filter_upwards [ae_restrict_of_ae (hGe ω)] with x hx
        simp only [F, St.theta_eq H hg x, hx]
      have hsm : AEStronglyMeasurable (fun x => F (ω, x))
          (volume.restrict (coreExterior (St.group g ω))) :=
        (hF.comp measurable_prodMk_left).aestronglyMeasurable
      refine (eLpNorm_congr_ae hae).trans
        ((eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hsm).trans ?_)
      rw [← lintegral_indicator (hsec ω)]
      rfl
    unfold RepairCtx.T2
    rw [h1, h2, h3]
  rw [he]
  exact (St.groups.hS g).and ((measurable_const.mul hnorm).le' measurable_const)

/-- The first clause of (T3) for a listed group is an event (Section 13). -/
private theorem measurable_T3a (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable fun ω => g ∈ St.groups.S ω ∧
      ∀ᵐ x ∂(volume.restrict (coreExterior (St.group g ω) ∩
        oldObstacle (c ω).p ((c ω).st m).labels)),
        (c ω).theta m (St.group g ω) x • (c ω).eNew m x = 0 := by
  obtain ⟨G, hG, hGe⟩ := (H.residual m hm).hasMeasVersion
  have hK := H.rbgOpen_oldObstacle hm
  obtain ⟨C, hC⟩ := H.oldCover m hm
  have hKg : MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ oldObstacle (c q.1).p ((c q.1).st m).labels} := by
    have he : {q : Ω × PDE.Vec d | q.2 ∈ oldObstacle (c q.1).p ((c q.1).st m).labels} =
        {q | ∃ i, i ∈ C.S q.1 ∧ PDE.vecEuclideanNorm (q.2 - (C.ℓ i q.1).center) <
          (C.ℓ i q.1).radius} := by
      ext q
      have h : oldObstacle (c q.1).p ((c q.1).st m).labels = ballsUnion (C.balls q.1) := by
        rw [hC q.1]
        rfl
      change q.2 ∈ oldObstacle (c q.1).p ((c q.1).st m).labels ↔ _
      rw [h, C.mem_ballsUnion]
      rfl
    rw [he]
    refine measurableSet_setOfPred.2 (Measurable.exists fun i =>
      ((C.hS i).comp measurable_fst).and ?_)
    exact (rbg_measurable_norm_sub measurable_snd
      ((C.measurable_center i).comp measurable_fst)).lt
        ((C.measurable_radius i).comp measurable_fst)
  let B : Set (Ω × PDE.Vec d) := {q | ¬ St.thetaIdx p g q • G q = 0} ∩
    ({q | q.2 ∈ coreExterior (St.group g q.1)} ∩
      {q | q.2 ∈ oldObstacle (c q.1).p ((c q.1).st m).labels})
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter ?_ ((St.measurableSet_coreExterior g).inter hKg)
    exact (((St.measurable_thetaIdx H hm g).smul hG) (measurableSet_singleton 0)).compl
  have hvol : Measurable fun ω => volume (Prod.mk ω ⁻¹' B) = 0 :=
    (measurable_measure_prodMk_left hB).eq measurable_const
  have he : (fun ω => g ∈ St.groups.S ω ∧
      ∀ᵐ x ∂(volume.restrict (coreExterior (St.group g ω) ∩
        oldObstacle (c ω).p ((c ω).st m).labels)),
        (c ω).theta m (St.group g ω) x • (c ω).eNew m x = 0) =
      fun ω => g ∈ St.groups.S ω ∧ volume (Prod.mk ω ⁻¹' B) = 0 := by
    funext ω
    refine propext (and_congr_right fun hg => ?_)
    have hsec : MeasurableSet (coreExterior (St.group g ω) ∩
        oldObstacle (c ω).p ((c ω).st m).labels) :=
      measurable_prodMk_left (x := ω) ((St.measurableSet_coreExterior g).inter hKg)
    have hae : (∀ᵐ x ∂(volume.restrict (coreExterior (St.group g ω) ∩
          oldObstacle (c ω).p ((c ω).st m).labels)),
          (c ω).theta m (St.group g ω) x • (c ω).eNew m x = 0) ↔
        ∀ᵐ x ∂(volume.restrict (coreExterior (St.group g ω) ∩
          oldObstacle (c ω).p ((c ω).st m).labels)),
          St.thetaIdx p g (ω, x) • G (ω, x) = 0 := by
      refine Filter.eventually_congr ?_
      filter_upwards [ae_restrict_of_ae (hGe ω)] with x hx
      rw [St.theta_eq H hg x, hx]
    rw [hae, ae_iff, Measure.restrict_apply' hsec]
    rfl
  rw [he]
  exact (St.groups.hS g).and hvol

/-- An open set meets a closed annulus of positive radius iff it meets the open annulus. -/
private theorem inter_annulus_nonempty_iff {U : Set (PDE.Vec d)} (hU : IsOpen U)
    {z : PDE.Vec d} {t : ℝ} (ht : 0 < t) :
    (U ∩ (closedEBall z (4 * t) \ eBall z (2 * t))).Nonempty ↔
      (U ∩ {x | 2 * t < PDE.vecEuclideanNorm (x - z) ∧
        PDE.vecEuclideanNorm (x - z) < 4 * t}).Nonempty := by
  constructor
  · rintro ⟨x, hxU, hx4, hx2⟩
    change PDE.vecEuclideanNorm (x - z) ≤ 4 * t at hx4
    change ¬ PDE.vecEuclideanNorm (x - z) < 2 * t at hx2
    have h2 := not_lt.1 hx2
    set D := PDE.vecEuclideanNorm (x - z) with hD
    have hD0 : 0 < D := lt_of_lt_of_le (by linarith only [ht]) h2
    have hnorm : ∀ s : ℝ, 0 ≤ s → PDE.vecEuclideanNorm (z + s • (x - z) - z) = s * D := by
      intro s hs
      rw [add_sub_cancel_left, PDE.vecEuclideanNorm_smul, abs_of_nonneg hs]
    have hopen : IsOpen {s : ℝ | z + s • (x - z) ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h1 : (1 : ℝ) ∈ {s : ℝ | z + s • (x - z) ∈ U} := by
      change z + (1 : ℝ) • (x - z) ∈ U
      rwa [one_smul, add_sub_cancel]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 1 h1
    have key : ∀ s : ℝ, |s - 1| < δ → 0 ≤ s → 2 * t < s * D → s * D < 4 * t →
        (U ∩ {x | 2 * t < PDE.vecEuclideanNorm (x - z) ∧
          PDE.vecEuclideanNorm (x - z) < 4 * t}).Nonempty := by
      intro s hs hs0 hl hu
      refine ⟨z + s • (x - z), hball (by rwa [Metric.mem_ball, Real.dist_eq]), ?_⟩
      change 2 * t < PDE.vecEuclideanNorm (z + s • (x - z) - z) ∧
        PDE.vecEuclideanNorm (z + s • (x - z) - z) < 4 * t
      rw [hnorm s hs0]
      exact ⟨hl, hu⟩
    rcases lt_or_eq_of_le hx4 with h4 | h4
    · -- push outwards
      set ε := min (δ / 2) ((4 * t - D) / (2 * D)) with hε
      have hε0 : 0 < ε := lt_min (by linarith only [hδ])
        (div_pos (by linarith only [h4]) (by linarith only [hD0]))
      have hεD : ε * D ≤ (4 * t - D) / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) ((4 * t - D) / (2 * D)))
          hD0.le
        rw [← hε] at this
        refine this.trans (le_of_eq ?_)
        field_simp
      have hεpos := mul_pos hε0 hD0
      refine key (1 + ε) ?_ (by linarith only [hε0]) ?_ ?_
      · rw [add_sub_cancel_left, abs_of_pos hε0]
        exact (min_le_left _ _).trans_lt (by linarith only [hδ])
      · rw [add_mul, one_mul]
        linarith only [h2, hεpos]
      · rw [add_mul, one_mul]
        linarith only [hεD, h4]
    · -- push inwards
      set ε := min (δ / 2) (1 / 4 : ℝ) with hε
      have hε0 : 0 < ε := lt_min (by linarith only [hδ]) (by norm_num)
      have hε4 : ε ≤ 1 / 4 := min_le_right _ _
      have hεpos := mul_pos hε0 hD0
      have hεD := mul_le_mul_of_nonneg_right hε4 hD0.le
      refine key (1 - ε) ?_ (by linarith only [hε4]) ?_ ?_
      · rw [show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε0]
        exact (min_le_left _ _).trans_lt (by linarith only [hδ])
      · rw [sub_mul, one_mul]
        linarith only [hεD, h4, ht]
      · rw [sub_mul, one_mul]
        linarith only [hεpos, h4]
  · rintro ⟨x, hxU, h2, h4⟩
    exact ⟨x, hxU, le_of_lt h4, fun h => lt_asymm h2 h⟩

/-- The second clause of (T3) for a listed group is an event (Section 13). -/
private theorem measurable_T3b (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable fun ω => g ∈ St.groups.S ω ∧
      ∀ co ∈ groupCores (St.group g ω),
        ∀ x ∈ oldObstacle (c ω).p ((c ω).st m).labels ∩
          (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)),
        ∀ y ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
        ∀ y' ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
          PDE.vecEuclideanNorm (y - y') ≤
            min (gammaStar (c ω).p.S)
              ((c ω).p.S.r (m + 1 - 9) ^ (-(0.25 * (c ω).p.K.tau (c ω).p.α))) *
              co.radius := by
  obtain ⟨C, hC⟩ := H.oldCover m hm
  let M : ℝ := min (gammaStar p.S) (p.S.r (m + 1 - 9) ^ (-(0.25 * p.K.tau p.α)))
  let Ann : ℕ → Ω → Set (PDE.Vec d) := fun k ω =>
    {x | 2 * St.cores.r k ω < PDE.vecEuclideanNorm (x - St.cores.c k ω) ∧
      PDE.vecEuclideanNorm (x - St.cores.c k ω) < 4 * St.cores.r k ω}
  have hAnn : ∀ k, RbgOpen (Ann k) := by
    intro k
    refine ⟨fun ω => ?_, fun x => ?_⟩
    · have hc : Continuous fun x : PDE.Vec d =>
          PDE.vecEuclideanNorm (x - St.cores.c k ω) :=
        PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
      exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    · have hn := rbg_measurable_norm_sub (measurable_const (a := x)) (St.cores.hc k)
      exact (((St.cores.hr k).const_mul 2).lt hn).and (hn.lt ((St.cores.hr k).const_mul 4))
  have he : (fun ω => g ∈ St.groups.S ω ∧
      ∀ co ∈ groupCores (St.group g ω),
        ∀ x ∈ oldObstacle (c ω).p ((c ω).st m).labels ∩
          (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)),
        ∀ y ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
        ∀ y' ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
          PDE.vecEuclideanNorm (y - y') ≤
            min (gammaStar (c ω).p.S)
              ((c ω).p.S.r (m + 1 - 9) ^ (-(0.25 * (c ω).p.K.tau (c ω).p.α))) *
              co.radius) =
      fun ω => g ∈ St.groups.S ω ∧ ∀ k, k ∈ St.coreIdx g ω → ∀ i, i ∈ C.S ω →
        ((C.ℓ i ω).ball ∩ Ann k ω).Nonempty →
        ∀ y ∈ C.comp i ω, ∀ y' ∈ C.comp i ω,
          PDE.vecEuclideanNorm (y - y') ≤ M * St.cores.r k ω := by
    funext ω
    refine propext (and_congr_right fun hg => ?_)
    have hM : min (gammaStar (c ω).p.S)
        ((c ω).p.S.r (m + 1 - 9) ^ (-(0.25 * (c ω).p.K.tau (c ω).p.α))) = M :=
      congrArg (fun P : ConstructionParams d => min (gammaStar P.S)
        (P.S.r (m + 1 - 9) ^ (-(0.25 * P.K.tau P.α)))) (H.par ω)
    have hKeq : oldObstacle (c ω).p ((c ω).st m).labels = ballsUnion (C.balls ω) := by
      rw [hC ω]
      rfl
    rw [St.groupCores_eq, hM, hKeq, forall_mem_image]
    refine forall₂_congr fun k hk => ?_
    have hpos := St.core_radius_pos (St.coreIdx_subset hg hk)
    constructor
    · intro h i hi hne y hy y' hy'
      obtain ⟨x, hxb, hxa⟩ := (inter_annulus_nonempty_iff (rbg_isOpen_eBall _ _) hpos).2 hne
      have hxK : x ∈ ballsUnion (C.balls ω) := C.mem_ballsUnion.2 ⟨i, hi, hxb⟩
      have hcomp := C.component_of_mem hi hxb
      exact h x ⟨hxK, hxa⟩ y (hcomp.symm ▸ hy) y' (hcomp.symm ▸ hy')
    · rintro h x ⟨hxK, hxa⟩ y hy y' hy'
      obtain ⟨i, hi, hxb⟩ := C.mem_ballsUnion.1 hxK
      have hcomp := C.component_of_mem hi hxb
      rw [hcomp] at hy hy'
      exact h i hi ((inter_annulus_nonempty_iff (rbg_isOpen_eBall _ _) hpos).1
        ⟨x, hxb, hxa⟩) y hy y' hy'
  rw [he]
  refine (St.groups.hS g).and (Measurable.forall fun k =>
    (St.measurable_coreIdx g k).imp (Measurable.forall fun i => (C.hS i).imp ?_))
  exact (rbg_measurable_inter_nonempty (C.rbgOpen_ball i) (hAnn k)).imp
    (rbg_measurable_forall_dist_le (C.rbgOpen_comp i) ((St.cores.hr k).const_mul M))

/-- **Admission of a listed group is an event** (Section 13). -/
theorem measurable_admitted (hd : 0 < d) (H : RbgData p c n) (hm : m ≤ n) (g : ℕ) :
    Measurable fun ω => g ∈ St.groups.S ω ∧
      St.group g ω ∈ (c ω).admittedWith (A ω) m := by
  have he : (fun ω => g ∈ St.groups.S ω ∧ St.group g ω ∈ (c ω).admittedWith (A ω) m) =
      fun ω => 9 ≤ m + 1 ∧ (c ω).T1 m (St.group g ω) ∧
        (g ∈ St.groups.S ω ∧ (c ω).T2 m (St.group g ω)) ∧
        (g ∈ St.groups.S ω ∧ ∀ᵐ x ∂(volume.restrict (coreExterior (St.group g ω) ∩
          oldObstacle (c ω).p ((c ω).st m).labels)),
          (c ω).theta m (St.group g ω) x • (c ω).eNew m x = 0) ∧
        (g ∈ St.groups.S ω ∧ ∀ co ∈ groupCores (St.group g ω),
          ∀ x ∈ oldObstacle (c ω).p ((c ω).st m).labels ∩
            (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)),
          ∀ y ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
          ∀ y' ∈ connectedComponentIn (oldObstacle (c ω).p ((c ω).st m).labels) x,
            PDE.vecEuclideanNorm (y - y') ≤
              min (gammaStar (c ω).p.S)
                ((c ω).p.S.r (m + 1 - 9) ^ (-(0.25 * (c ω).p.K.tau (c ω).p.α))) *
                co.radius) := by
    funext ω
    refine propext ⟨?_, ?_⟩
    · rintro ⟨hg, h9, -, h1, h2, h3a, h3b⟩
      exact ⟨h9, h1, ⟨hg, h2⟩, ⟨hg, h3a⟩, hg, h3b⟩
    · rintro ⟨h9, h1, ⟨hg, h2⟩, ⟨-, h3a⟩, -, h3b⟩
      refine ⟨hg, h9, ?_, h1, h2, h3a, h3b⟩
      rw [← St.groups_image ω]
      exact ⟨g, hg, rfl⟩
  rw [he]
  exact measurable_const.and ((St.measurable_T1 H hm g).and
    ((St.measurable_T2 hd H hm g).and
      ((St.measurable_T3a H hm g).and (St.measurable_T3b H hm g))))

end RbgStage

end IsotropicDrift.Proofs.RecordsBorelGroups

end

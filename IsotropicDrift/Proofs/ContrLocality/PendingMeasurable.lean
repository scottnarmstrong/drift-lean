/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Holes
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.ContrLocality.Selection
import IsotropicDrift.Proofs.Enlargement.FiniteConfigurations
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.Measurable
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.Hierarchy.ConfigurationRoutes
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Ambient.EuclideanNorm

/-!
# Joint measurability of the pending material

The pending material of a finite admissible hierarchy and a pending family with measurable
counts is jointly Borel in the realization and the point (Section 10).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_ball_meets {X : Type*} [TopologicalSpace X] {a b : X → PDE.Vec d}
    {r s : X → ℝ} (ha : Continuous a) (hr : Continuous r) (hb : Continuous b)
    (hs : Continuous s) :
    IsOpen {x | (eBall (a x) (r x) ∩ eBall (b x) (s x)).Nonempty} := by
  have he : {x | (eBall (a x) (r x) ∩ eBall (b x) (s x)).Nonempty} =
      ⋃ w : PDE.Vec d, {x | PDE.vecEuclideanNorm (w - a x) < r x} ∩
        {x | PDE.vecEuclideanNorm (w - b x) < s x} := by
    ext x
    exact ⟨fun ⟨w, hw⟩ => mem_iUnion.mpr ⟨w, hw⟩, fun h => mem_iUnion.mp h⟩
  rw [he]
  exact isOpen_iUnion fun w =>
    (isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_const.sub ha)) hr).inter
      (isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_const.sub hb)) hs)

private theorem measurable_holeBall :
    Measurable (fun β : Label d => (⟨β, β.center, 1.2 * (cRad d * β.radius)⟩ : LBall d)) := by
  have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
  apply measurable_comap_iff.mpr
  exact measurable_id.prodMk ((measurable_fst.comp ht).prodMk
    (((measurable_fst.comp (measurable_snd.comp ht)).const_mul (cRad d)).const_mul 1.2))

private theorem measurable_pendingBase :
    Measurable (fun e : PendingEntry d => (e.baseCenter, e.baseRadius)) := by
  have ht : Measurable (PendingEntry.toTuple (d := d)) :=
    measurable_iff_comap_le.mpr le_sup_left
  exact measurable_snd.comp (measurable_snd.comp ht)

universe u in
/-- The pending material is jointly measurable in the parameter and the point. -/
theorem measurableSet_mem_pendingMaterial (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) {Ω : Type u} [MeasurableSpace Ω]
      (H : Ω → Set (Label d)) (Q : Ω → Set (PendingEntry d)),
      (∀ ω, IsAdmissibleHierarchy S n (H ω)) → (∀ ω, (H ω).Finite) →
      (∀ E : Set (Label d), MeasurableSet E → Measurable fun ω => (H ω ∩ E).encard) →
      (∀ E : Set (PendingEntry d), MeasurableSet E → Measurable fun ω => (Q ω ∩ E).encard) →
      MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)} := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (fixed_measurable hd)
    (fixed_obstacle_attached hd))
  intro K α S ⟨hmeas, hatt⟩ n Ω _ H Q hH hHfin hHm hQm
  obtain ⟨hA1, hA⟩ := holeList_scale_bounds hd
  let Bs (ω : Ω) : Set (LBall d) := obstacleBalls 2.50 (holeList (H ω))
  have hres (ω : Ω) : IsRescaledList (H ω) (1.2 * cRad d) (holeList (H ω)) :=
    holeList_isRescaledList (hH ω).1
  have hpos (ω : Ω) (R : LBall d) (hR : R ∈ Bs ω) : 0 < R.radius :=
    retained_member_pos hd (hH ω) (hres ω) (by norm_num) le_rfl hR
  have hlist : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d))
      (fun ω => holeList (H ω)) := by
    have hinj : Function.Injective
        (fun β : Label d => (⟨β, β.center, 1.2 * (cRad d * β.radius)⟩ : LBall d)) :=
      fun a b h => congrArg LBall.label h
    have h := measurable_configuration_image_inter (measurable_of_configuration_counts hHm)
      measurable_holeBall hinj (A := univ) MeasurableSet.univ
    simp only [inter_univ] at h
    exact h
  have hBs : @Measurable Ω (Set (LBall d)) _ (configSigma (LBall d)) Bs := by
    let Y := {L : Set (LBall d) // ∃ G, IsAdmissibleHierarchy S n G ∧
      IsRescaledList G (1.2 * cRad d) L}
    let : MeasurableSpace Y := MeasurableSpace.comap Subtype.val (configSigma (LBall d))
    let φ : Ω → Y := fun ω => ⟨holeList (H ω), H ω, hH ω, hres ω⟩
    have hφ : Measurable φ := by
      apply Measurable.of_comap_le
      change MeasurableSpace.comap φ (MeasurableSpace.comap Subtype.val
        (configSigma (LBall d))) ≤ _
      rw [MeasurableSpace.comap_comp]
      exact hlist.comap_le
    exact (hmeas n (1.2 * cRad d) 2.50 hA1 hA (by norm_num) le_rfl).comp hφ
  have hBsm (E : Set (LBall d)) (hE : MeasurableSet E) :
      Measurable fun ω => (Bs ω ∩ E).encard := measurable_configuration_count hBs hE
  have hBsfin (ω : Ω) : (Bs ω).Finite := by
    have hr : IsRescaledList (H ω) (2 * cRad d * cAttach d) (Bs ω) :=
      (hatt n (H ω) (hH ω) _ hA1 hA _ (hres ω) 2.50 (by norm_num) le_rfl).2.2.1.1
    refine Set.Finite.of_finite_image ((hHfin ω).subset ?_) hr.1
    rintro _ ⟨R, hR, rfl⟩
    exact (hr.2 R hR).1
  have hbase (E : Set (PDE.Vec d × ℝ)) (hE : MeasurableSet E) :
      MeasurableSet {ω | ∃ e ∈ Q ω, (e.baseCenter, e.baseRadius) ∈ E} := by
    have h := hQm _ (measurable_pendingBase hE) (measurableSet_singleton (0 : ℕ∞)).compl
    convert h using 1
    ext ω
    exact Set.encard_ne_zero.symm
  -- the point lies in a pending base
  have h1 : MeasurableSet {q : Ω × PDE.Vec d |
      ∃ e ∈ Q q.1, q.2 ∈ eBall e.baseCenter e.baseRadius} := by
    let O : Set (PDE.Vec d × (PDE.Vec d × ℝ)) :=
      {t | PDE.vecEuclideanNorm (t.1 - t.2.1) < t.2.2}
    have hO : IsOpen O := isOpen_lt (PDE.continuous_vecEuclideanNorm.comp
      (continuous_fst.sub (continuous_fst.comp continuous_snd)))
      (continuous_snd.comp continuous_snd)
    exact measurableSet_exists_mark_isOpen (Ω := Ω × PDE.Vec d) (p := Prod.snd) measurable_snd
      (F := fun q => Q q.1) (fun e => (e.baseCenter, e.baseRadius))
      (fun E hE => measurable_fst (hbase E hE)) hO
  -- the root ball of a hole sees a pending base
  have h2 : MeasurableSet {q : (Ω × PDE.Vec d) × LBall d | ∃ e ∈ Q q.1.1,
      (eBall q.2.center (1.85 * q.2.radius) ∩ eBall e.baseCenter e.baseRadius).Nonempty} := by
    let O : Set (LBall d × (PDE.Vec d × ℝ)) :=
      {t | (eBall t.1.center (1.85 * t.1.radius) ∩ eBall t.2.1 t.2.2).Nonempty}
    have hO : IsOpen O := isOpen_ball_meets (continuous_ball_center.comp continuous_fst)
      (continuous_const.mul (continuous_ball_radius.comp continuous_fst))
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    exact measurableSet_exists_mark_isOpen (Ω := (Ω × PDE.Vec d) × LBall d) (p := Prod.snd)
      measurable_snd (F := fun q => Q q.1.1) (fun e => (e.baseCenter, e.baseRadius))
      (fun E hE => (measurable_fst.comp measurable_fst) (hbase E hE)) hO
  -- the point and the root center lie in one component
  have h3 : MeasurableSet {q : (Ω × PDE.Vec d) × LBall d |
      q.2.center ∈ connectedComponentIn (ballsUnion (Bs q.1.1)) q.1.2} := by
    have hk (k : ℕ) : MeasurableSet {q : (Ω × PDE.Vec d) × LBall d |
        ∃ t : Fin (k + 1) → LBall d, (∀ i, t i ∈ Bs q.1.1) ∧ q.1.2 ∈ (t 0).ball ∧
          q.2.center ∈ (t (Fin.last k)).ball ∧
          ∀ i : Fin k, ((t i.castSucc).ball ∩ (t i.succ).ball).Nonempty} := by
      let O : Set ((PDE.Vec d × PDE.Vec d) × (Fin (k + 1) → LBall d)) :=
        {s | s.1.1 ∈ (s.2 0).ball ∧ s.1.2 ∈ (s.2 (Fin.last k)).ball ∧
          ∀ i : Fin k, ((s.2 i.castSucc).ball ∩ (s.2 i.succ).ball).Nonempty}
      have hev (i : Fin (k + 1)) : Continuous
          (fun s : (PDE.Vec d × PDE.Vec d) × (Fin (k + 1) → LBall d) => s.2 i) :=
        (continuous_apply i).comp continuous_snd
      have hmem (i : Fin (k + 1))
          {a : (PDE.Vec d × PDE.Vec d) × (Fin (k + 1) → LBall d) → PDE.Vec d}
          (ha : Continuous a) : IsOpen {s | a s ∈ (s.2 i).ball} :=
        isOpen_lt (PDE.continuous_vecEuclideanNorm.comp
          (ha.sub (continuous_ball_center.comp (hev i)))) (continuous_ball_radius.comp (hev i))
      have hO : IsOpen O := by
        have hchain : IsOpen {s : (PDE.Vec d × PDE.Vec d) × (Fin (k + 1) → LBall d) |
            ∀ i : Fin k, ((s.2 i.castSucc).ball ∩ (s.2 i.succ).ball).Nonempty} := by
          rw [show {s : (PDE.Vec d × PDE.Vec d) × (Fin (k + 1) → LBall d) |
              ∀ i : Fin k, ((s.2 i.castSucc).ball ∩ (s.2 i.succ).ball).Nonempty} =
              ⋂ i : Fin k, {s | ((s.2 i.castSucc).ball ∩ (s.2 i.succ).ball).Nonempty} from by
            ext s
            rw [mem_iInter]
            rfl]
          exact isOpen_iInter_of_finite fun i => isOpen_ball_meets
            (continuous_ball_center.comp (hev _)) (continuous_ball_radius.comp (hev _))
            (continuous_ball_center.comp (hev _)) (continuous_ball_radius.comp (hev _))
        exact (hmem 0 (continuous_fst.comp continuous_fst)).inter
          ((hmem (Fin.last k) (continuous_snd.comp continuous_fst)).inter hchain)
      have hp : Measurable (fun q : (Ω × PDE.Vec d) × LBall d => (q.1.2, q.2.center)) :=
        (measurable_snd.comp measurable_fst).prodMk
          (continuous_ball_center.measurable.comp measurable_snd)
      have hF : @Measurable ((Ω × PDE.Vec d) × LBall d) (Set (LBall d)) _
          (configSigma (LBall d)) (fun q => Bs q.1.1) :=
        hBs.comp (measurable_fst.comp measurable_fst)
      exact measurableSet_exists_configuration_tuple hp hF (k + 1) hO
    have he : {q : (Ω × PDE.Vec d) × LBall d |
          q.2.center ∈ connectedComponentIn (ballsUnion (Bs q.1.1)) q.1.2} =
        ⋃ k : ℕ, {q : (Ω × PDE.Vec d) × LBall d |
          ∃ t : Fin (k + 1) → LBall d, (∀ i, t i ∈ Bs q.1.1) ∧ q.1.2 ∈ (t 0).ball ∧
            q.2.center ∈ (t (Fin.last k)).ball ∧
            ∀ i : Fin k, ((t i.castSucc).ball ∩ (t i.succ).ball).Nonempty} := by
      ext q
      rw [mem_iUnion]
      exact mem_component_ballsUnion_iff_chain _ _ _
    rw [he]
    exact MeasurableSet.iUnion hk
  -- the balls which are not roots
  have h4 : MeasurableSet {q : Ω × LBall d | ¬ IsRootBall (Bs q.1) q.2} := by
    let O : Set (LBall d × (Fin 1 → LBall d)) :=
      {s | s.1.label.generation < (s.2 0).label.generation ∧
        (eBall s.1.center (2.4 * s.1.radius) ∩ (s.2 0).ball).Nonempty}
    have hev : Continuous (fun s : LBall d × (Fin 1 → LBall d) => s.2 0) :=
      (continuous_apply 0).comp continuous_snd
    have hgen : Continuous (fun B : LBall d => B.label.generation) :=
      continuous_label_generation.comp continuous_ball_label
    have hO : IsOpen O := by
      have hlt : IsOpen {s : LBall d × (Fin 1 → LBall d) |
          s.1.label.generation < (s.2 0).label.generation} :=
        (isOpen_discrete {t : ℕ × ℕ | t.1 < t.2}).preimage
          ((hgen.comp continuous_fst).prodMk (hgen.comp hev))
      exact hlt.inter (isOpen_ball_meets (continuous_ball_center.comp continuous_fst)
        (continuous_const.mul (continuous_ball_radius.comp continuous_fst))
        (continuous_ball_center.comp hev) (continuous_ball_radius.comp hev))
    have hF : @Measurable (Ω × LBall d) (Set (LBall d)) _ (configSigma (LBall d))
        (fun q => Bs q.1) := hBs.comp measurable_fst
    have h := measurableSet_exists_configuration_tuple
      (measurable_snd (α := Ω) (β := LBall d)) hF 1 hO
    convert h using 1
    ext q
    change ¬ (eBall q.2.center (2.4 * q.2.radius) ∩
      higherUnion (Bs q.1) q.2.label.generation = ∅) ↔ _
    rw [← ne_eq, ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨w, hw, hhigh⟩
      obtain ⟨B, hB, hwB⟩ := mem_ballsUnion_iff.mp hhigh
      exact ⟨fun _ => B, fun _ => hB.1, hB.2, w, hw, hwB⟩
    · rintro ⟨t, ht, hlt, w, hw, hwB⟩
      exact ⟨w, hw, mem_ballsUnion_iff.mpr ⟨t 0, ⟨ht 0, hlt⟩, hwB⟩⟩
  let G : Set ((Ω × PDE.Vec d) × LBall d) :=
    {q | IsRootBall (Bs q.1.1) q.2 ∧
      q.2.center ∈ connectedComponentIn (ballsUnion (Bs q.1.1)) q.1.2 ∧
      ∃ e ∈ Q q.1.1,
        (eBall q.2.center (1.85 * q.2.radius) ∩ eBall e.baseCenter e.baseRadius).Nonempty}
  have hG : MeasurableSet G := by
    have hroot : MeasurableSet {q : (Ω × PDE.Vec d) × LBall d |
        IsRootBall (Bs q.1.1) q.2} := by
      have hp : Measurable (fun q : (Ω × PDE.Vec d) × LBall d => (q.1.1, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have h := (hp h4).compl
      convert h using 1
      ext q
      exact not_not.symm
    exact hroot.inter (h3.inter h2)
  have h5 : MeasurableSet {a : Ω × PDE.Vec d | ∃ R ∈ Bs a.1, (a, R) ∈ G} :=
    measurableSet_exists_mem_finite (fun a : Ω × PDE.Vec d => hBsfin a.1)
      (fun E hE => (hBsm E hE).comp measurable_fst) hG
  have he : {q : Ω × PDE.Vec d | q.2 ∈ pendingMaterial (holeSet (H q.1)) (Q q.1)} =
      {q : Ω × PDE.Vec d | ∃ e ∈ Q q.1, q.2 ∈ eBall e.baseCenter e.baseRadius} ∪
        {a : Ω × PDE.Vec d | ∃ R ∈ Bs a.1, (a, R) ∈ G} := by
    ext ⟨ω, x⟩
    simp only [pendingMaterial, region, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hx | ⟨D, hD, hint, hx⟩⟩
      · exact Or.inl ⟨e, he, hx⟩
      · obtain ⟨hcomp, R, hR, hcen, hrad⟩ := hD
        have hC := component_eq_at hcomp hx
        refine Or.inr ⟨R, hR.1, hR.2.1, ?_, e, he, hcen ▸ hrad ▸ hint⟩
        change R.center ∈ connectedComponentIn (ballsUnion (Bs ω)) x
        rw [hC]
        exact hR.2.2 (eBall_center_mem (hpos ω R hR.1))
    · rintro (⟨e, he, hx⟩ | ⟨R, hR, hroot, hc, e, he, hint⟩)
      · exact ⟨e, he, Or.inl hx⟩
      · change R.center ∈ connectedComponentIn (ballsUnion (Bs ω)) x at hc
        have hxW : x ∈ ballsUnion (Bs ω) := by
          by_contra h
          rw [connectedComponentIn_eq_empty h] at hc
          exact hc
        have hsub : R.ball ⊆ connectedComponentIn (ballsUnion (Bs ω)) x := by
          rw [connectedComponentIn_eq hc]
          exact (eBall_preconnected _ _).subset_connectedComponentIn
            (eBall_center_mem (hpos ω R hR))
            fun _ hw => mem_ballsUnion_iff.mpr ⟨R, hR, hw⟩
        exact ⟨e, he, Or.inr ⟨⟨connectedComponentIn (ballsUnion (Bs ω)) x, R.center, R.radius⟩,
          ⟨⟨x, hxW, rfl⟩, R, ⟨hR, hroot, hsub⟩, rfl, rfl⟩, hint,
          mem_connectedComponentIn hxW⟩⟩
  rw [he]
  exact h1.union h5

end IsotropicDrift.Construction

end

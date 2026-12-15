/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.FiniteTests
import IsotropicDrift.Proofs.Enlargement.Trials
import IsotropicDrift.Foundations.GeomGram.LeastNorm
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Nat

/-!
# Borel move relations on finite trial data

For a fixed contact mask, membership in the convex hull is a compact
projection over the standard simplex. Minimality is a closed condition.
The minimizing vector and the next trial are each unique when they exist.
-/

public section

open Set MeasureTheory PDE IsotropicDrift.Foundations Convexity

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem measurableSet_forall_of_countable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  have he : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by ext x; exact mem_iInter.symm
  rw [he]
  exact MeasurableSet.iInter h

private theorem measurableSet_exists_of_countable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i, P i x} := by
  have he : {x | ∃ i, P i x} = ⋃ i, {x | P i x} := by ext x; exact mem_iUnion.symm
  rw [he]
  exact MeasurableSet.iUnion h

private theorem measurableSet_imp_of_measurable {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → Prop}
    (hp : MeasurableSet {x | P x}) (hq : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x
    exact imp_iff_not_or
  rw [he]
  exact hp.compl.union hq

private theorem simplex_range_convexHull {ι : Type*} [Fintype ι] (z : ι → Vec d) :
    convexHull ℝ (range z) = range (fun w : StdSimplex ℝ ι => ∑ i, w.weights i • z i) := by
  classical
  let W : Set (ι → ℝ) := (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1}
  let f : (ι → ℝ) →ₗ[ℝ] Vec d :=
    { toFun := fun w => ∑ i, w i • z i
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum,
        RingHom.id_apply] }
  have hW : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    have hx' := mem_iInter.mp hx.1
    have hy' := mem_iInter.mp hy.1
    have h₁ : ∑ i, x i = 1 := hx.2
    have h₂ : ∑ i, y i = 1 := hy.2
    refine ⟨mem_iInter.mpr (fun i => add_nonneg (mul_nonneg ha (hx' i)) (mul_nonneg hb (hy' i))), ?_⟩
    change ∑ i, (a * x i + b * y i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, h₂, mul_one, mul_one, hab]
  have hRange : f '' W = range (fun w : StdSimplex ℝ ι => ∑ i, w.weights i • z i) := by
    change f '' ((⋂ i, {w : ι → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1}) = _
    rw [← StdSimplex.range_toFun_comp_weights, ← range_comp]
    rfl
  rw [← hRange]
  refine subset_antisymm (convexHull_min ?_ (hW.linear_image f)) ?_
  · rintro _ ⟨i, rfl⟩
    let w : ι → ℝ := Pi.single i 1
    have hW' : w ∈ W := by
      refine ⟨mem_iInter.mpr (fun j => ?_), ?_⟩
      · change 0 ≤ w j
        simp [w, Pi.single_apply, ite_nonneg]
      · change ∑ j, w j = 1
        simp [w, Pi.single_apply]
    refine ⟨w, hW', ?_⟩
    change (∑ j, w j • z j) = z i
    simp [w, Pi.single_apply]
  · rintro _ ⟨w, hw, rfl⟩
    have hp : ∑ i, w i = 1 := hw.2
    have h := Finset.univ.centerMass_mem_convexHull (s := range z)
      (fun i _ => mem_iInter.mp hw.1 i) (by rw [hp]; exact zero_lt_one)
      (fun i _ => mem_range_self i)
    change (∑ i, w i • z i) ∈ _
    simpa only [Finset.centerMass, hp, inv_one, one_smul] using h

private theorem isClosed_least_norm_relation {ι : Type*} [Fintype ι] :
    IsClosed {q : (ι → Vec d) × Vec d | q.2 ∈ convexHull ℝ (range q.1) ∧
      ∀ v ∈ convexHull ℝ (range q.1), vecEuclideanNorm q.2 ≤ vecEuclideanNorm v} := by
  let E := (ι → Vec d) × Vec d
  let f (x : E × StdSimplex ℝ ι) := ∑ i, x.2.weights i • x.1.1 i
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i |>.comp continuous_snd).smul
      ((continuous_apply i).comp continuous_fst.fst)
  have hImage : IsClosed (Prod.fst '' {x : E × StdSimplex ℝ ι | x.1.2 = f x}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_fst.snd hf)
  have hDom : IsClosed (⋂ w : StdSimplex ℝ ι,
      {x : E | vecEuclideanNorm x.2 ≤ vecEuclideanNorm (f (x, w))}) :=
    isClosed_iInter fun w => isClosed_le (continuous_vecEuclideanNorm.comp continuous_snd)
      (continuous_vecEuclideanNorm.comp (hf.comp (continuous_id.prodMk continuous_const)))
  convert hImage.inter hDom using 1
  ext x
  simp only [mem_ofPred_eq, simplex_range_convexHull, mem_inter_iff, mem_iInter, mem_image,
    Prod.exists, mem_range, f]
  constructor
  · rintro ⟨⟨w, hw⟩, hmin⟩
    exact ⟨⟨x, w, hw.symm, rfl⟩, fun u => hmin _ ⟨u, rfl⟩⟩
  · rintro ⟨⟨x', w, hw, rfl⟩, hmin⟩
    exact ⟨⟨w, hw.symm⟩, fun v ⟨u, hu⟩ => hu ▸ hmin u⟩

private theorem measurableSet_project_unique {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : X → Y → Prop} (hP : MeasurableSet {q : X × Y | P q.1 q.2})
    (hUnique : ∀ x y y', P x y → P x y' → y = y') :
    MeasurableSet {x | ∃ y, P x y} := by
  have he : {x | ∃ y, P x y} = Prod.fst '' {q : X × Y | P q.1 q.2} := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨_, y⟩, h, rfl⟩
      exact ⟨y, h⟩
  rw [he]
  apply hP.image_of_measurable_injOn measurable_fst
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
  change x = x' at he
  subst x'
  exact Prod.ext rfl (hUnique x y y' h h')

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
  {L : Ω → Fin N → Label d} {A : Ω → Fin N → Vec d × ℝ} {q : Ω → Vec d × ℝ}

private theorem all_near_finiteTrial_iff {P : LBall d → Prop} (L : Fin N → Label d)
    (A : Fin N → Vec d × ℝ) (q : Vec d × ℝ) :
    (∀ B ∈ nearBalls (finiteTrialBalls L A) q, P B) ↔
      ∀ i, (⟨L i, (A i).1, (A i).2⟩ : LBall d) ∈ nearBalls (finiteTrialBalls L A) q →
        P (⟨L i, (A i).1, (A i).2⟩ : LBall d) := by
  constructor
  · exact fun h i => h _
  · intro h B hB
    obtain ⟨i, rfl⟩ := hB.1.1
    exact h i hB

private theorem measurableSet_all_depth_good (hA : Measurable A) (hq : Measurable q) :
    MeasurableSet {ω | ∀ B ∈ nearBalls (finiteTrialBalls (L ω) (A ω)) (q ω),
      -(varthetaD d * (q ω).2) ≤ B.radius - vecEuclideanNorm ((q ω).1 - B.center)} := by
  simp only [all_near_finiteTrial_iff]
  apply measurableSet_forall_of_countable
  intro i
  have hi := (measurable_pi_apply i).comp hA
  exact measurableSet_imp_of_measurable (measurableSet_trial_near hA hq i)
    (measurableSet_le ((measurable_const.mul hq.snd).neg)
      (hi.snd.sub (measurable_vecEuclideanNorm.comp (hq.fst.sub hi.fst))))

/-- The retained test is measurable on finite trial coordinates. -/
theorem measurableSet_trial_retained (hA : Measurable A) (hq : Measurable q) :
    MeasurableSet {ω | IsRetainedTrial (finiteTrialBalls (L ω) (A ω)) (q ω)} :=
  (measurableSet_trial_contained (L := L) hA hq).compl.inter
    (measurableSet_all_depth_good hA hq)

private theorem measurable_unitNormal_of_measurable {a y : Ω → Vec d}
    (ha : Measurable a) (hy : Measurable y) : Measurable fun ω => unitNormal (a ω) (y ω) :=
  ((measurable_vecEuclideanNorm.comp (hy.sub ha)).inv).smul (hy.sub ha)

private theorem measurableSet_all_contact_centers_ne (hA : Measurable A) (hq : Measurable q) :
    MeasurableSet {ω | ∀ B ∈ contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω), (q ω).1 ≠ B.center} := by
  have he : {ω | ∀ B ∈ contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω), (q ω).1 ≠ B.center} =
      {ω | ∀ i, (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
        contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω) → (q ω).1 ≠ (A ω i).1} := by
    ext ω
    constructor
    · exact fun h _ => h _
    · intro h B hB
      obtain ⟨i, rfl⟩ := hB.1
      exact h i hB
  rw [he]
  exact measurableSet_forall_of_countable fun i =>
    measurableSet_imp_of_measurable (measurableSet_trial_contact hA hq i)
      (measurableSet_eq_fun hq.fst ((measurable_pi_apply i).comp hA).fst).compl

private theorem measurableSet_least_contact_normal {v : Ω → Vec d}
    (hA : Measurable A) (hq : Measurable q) (hv : Measurable v) :
    MeasurableSet {ω | v ω ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center (q ω).1) ''
        contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)) ∧
      ∀ w ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center (q ω).1) ''
        contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)),
        vecEuclideanNorm (v ω) ≤ vecEuclideanNorm w} := by
  classical
  let c (i : Fin N) (ω : Ω) : Prop := (⟨L ω i, (A ω i).1, (A ω i).2⟩ : LBall d) ∈
    contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω)
  let a (ω : Ω) (i : Fin N) := unitNormal (A ω i).1 (q ω).1
  let good (T : Finset (Fin N)) (ω : Ω) : Prop :=
    v ω ∈ convexHull ℝ (range fun i : T => a ω i) ∧
      ∀ w ∈ convexHull ℝ (range fun i : T => a ω i), vecEuclideanNorm (v ω) ≤ vecEuclideanNorm w
  have hgood (T : Finset (Fin N)) : MeasurableSet {ω | good T ω} := by
    have h : Measurable (fun ω => (fun i : T => a ω i, v ω)) :=
      (measurable_pi_iff.mpr fun (i : T) => measurable_unitNormal_of_measurable
        ((measurable_pi_apply (i : Fin N)).comp hA).fst hq.fst).prodMk hv
    exact (isClosed_least_norm_relation (ι := T) (d := d)).measurableSet.preimage h
  have hc (T : Finset (Fin N)) : MeasurableSet {ω | ∀ i, c i ω ↔ i ∈ T} := by
    apply measurableSet_forall_of_countable
    intro i
    by_cases hi : i ∈ T
    · simpa only [hi, iff_true] using measurableSet_trial_contact (L := L) hA hq i
    · simp only [hi, iff_false]
      exact (measurableSet_trial_contact (L := L) hA hq i).compl
  have hEq (ω : Ω) (T : Finset (Fin N)) (hT : ∀ i, c i ω ↔ i ∈ T) :
      (fun B : LBall d => unitNormal B.center (q ω).1) ''
          contactBalls (finiteTrialBalls (L ω) (A ω)) (q ω) = range (fun i : T => a ω i) := by
    ext y
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨i, rfl⟩ := hB.1
      exact ⟨⟨i, (hT i).mp hB⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨_, (hT i).mpr hi, rfl⟩
  have h : MeasurableSet {ω | ∃ T : Finset (Fin N), (∀ i, c i ω ↔ i ∈ T) ∧ good T ω} :=
    measurableSet_exists_of_countable fun T => (hc T).inter (hgood T)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · intro hw
    let T := Finset.univ.filter fun i => c i ω
    have ht : ∀ i, c i ω ↔ i ∈ T := fun i => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨T, ht, ?_⟩
    rw [hEq ω T ht] at hw
    exact hw
  · rintro ⟨T, ht, hw⟩
    unfold good at hw
    rw [← hEq ω T ht] at hw
    exact hw

end Tests

/-- Label coordinates for the Euclidean product on which the finite move
relation is Borel. -/
abbrev EnlargementLabelCoordinates (d : ℕ) := Vec d × ℝ × ℕ

/-- The label represented by a coordinate triple. -/
@[expose] def enlargementLabelOfCoordinates (a : EnlargementLabelCoordinates d) : Label d :=
  ⟨a.1, a.2.1, a.2.2⟩

/-- The raw finite input (label coordinates, higher ball coordinates, trial). -/
abbrev FiniteMoveInput (d N : ℕ) :=
  (Fin N → EnlargementLabelCoordinates d) × (Fin N → Vec d × ℝ) × (Vec d × ℝ)

theorem standardBorel_finiteMoveInput (d N : ℕ) : StandardBorelSpace (FiniteMoveInput d N) := by
  let : StandardBorelSpace (Fin N → EnlargementLabelCoordinates d) := inferInstance
  let : StandardBorelSpace (Vec d × ℝ) := inferInstance
  let : StandardBorelSpace (Fin N → Vec d × ℝ) := inferInstance
  change StandardBorelSpace ((Fin N → EnlargementLabelCoordinates d) ×
    (Fin N → Vec d × ℝ) × (Vec d × ℝ))
  exact StandardBorelSpace.prod

/-- The graph of a move on finite input data is Borel. -/
theorem measurableSet_finite_move {N : ℕ} :
    MeasurableSet {x : FiniteMoveInput d N × (Vec d × ℝ) |
      MoveStep (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (x.1.1 i)) x.1.2.1) x.1.2.2 x.2} := by
  let X := FiniteMoveInput d N × (Vec d × ℝ)
  let L (x : X) (i : Fin N) := enlargementLabelOfCoordinates (x.1.1 i)
  let A (x : X) := x.1.2.1
  let q (x : X) := x.1.2.2
  let U (x : X) := finiteTrialBalls (L x) (A x)
  let least (x : X) (v : Vec d) : Prop :=
    v ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center (q x).1) '' contactBalls (U x) (q x)) ∧
    ∀ w ∈ convexHull ℝ ((fun B : LBall d => unitNormal B.center (q x).1) '' contactBalls (U x) (q x)),
      vecEuclideanNorm v ≤ vecEuclideanNorm w
  let good (x : X) (v : Vec d) : Prop :=
    least x v ∧ v ≠ 0 ∧ x.2.1 = (q x).1 - ((mAttach d - 2) * (q x).2) •
      ((vecEuclideanNorm v)⁻¹ • v) ∧ x.2.2 = mAttach d * (q x).2
  have hA : Measurable A := measurable_fst.snd.fst
  have hq : Measurable q := measurable_fst.snd.snd
  have hv : Measurable (Prod.snd : X × Vec d → Vec d) := measurable_snd
  have hQ := hq.comp (measurable_fst : Measurable (Prod.fst : X × Vec d → X))
  have hLeast := measurableSet_least_contact_normal (L := fun z : X × Vec d => L z.1)
    (hA.comp measurable_fst) hQ hv
  have hnon : MeasurableSet {z : X × Vec d | z.2 ≠ 0} :=
    (measurableSet_eq_fun hv measurable_const).compl
  have hnorm := measurable_vecEuclideanNorm.comp hv
  have hpVec : Measurable (fun z : X × Vec d =>
      (q z.1).1 - ((mAttach d - 2) * (q z.1).2) • ((vecEuclideanNorm z.2)⁻¹ • z.2)) :=
    hQ.fst.sub ((measurable_const.mul hQ.snd).smul (hnorm.inv.smul hv))
  have hGood : MeasurableSet {z : X × Vec d | good z.1 z.2} :=
    hLeast.inter (hnon.inter ((measurableSet_eq_fun measurable_fst.snd.fst hpVec).inter
      (measurableSet_eq_fun measurable_fst.snd.snd (measurable_const.mul hQ.snd))))
  let : StandardBorelSpace (FiniteMoveInput d N) := standardBorel_finiteMoveInput d N
  let : StandardBorelSpace (Vec d × ℝ) := inferInstance
  let : StandardBorelSpace X := StandardBorelSpace.prod
  have hExists := measurableSet_project_unique hGood (fun x v w (hv : good x v) (hw : good x w) =>
    eq_of_forall_vecEuclideanNorm_le (convex_convexHull ℝ _) hv.1.1 hw.1.1 hv.1.2 hw.1.2 |>.symm)
  have hAll := (measurableSet_all_depth_good (L := L) hA hq).compl
  have hNot := (measurableSet_trial_contained (L := L) hA hq).compl
  have hCenters := measurableSet_all_contact_centers_ne (L := L) hA hq
  convert hNot.inter (hAll.inter (hCenters.inter hExists)) using 1
  ext x
  constructor
  · rintro ⟨hn, hf, hc, v, hv, hv0, hm, hp, hr⟩
    exact ⟨hn, (fun h => by
      obtain ⟨B, hB, hlt⟩ := hf
      exact hlt.not_ge (h B hB)), hc, v, ⟨hv, hm⟩, hv0, hp, hr⟩
  · rintro ⟨hn, hf, hc, v, ⟨hv, hm⟩, hv0, hp, hr⟩
    have hfail : ∃ B ∈ nearBalls (U x) (q x),
        B.radius - vecEuclideanNorm ((q x).1 - B.center) < -(varthetaD d * (q x).2) := by
      by_contra! h
      exact hf h
    exact ⟨hn, hfail, hc, v, hv, hv0, hm, hp, hr⟩

end IsotropicDrift.Construction

end

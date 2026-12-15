/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Density
public import PDEFoundation.Geometry.EuclideanBall
public import PDEFoundation.Geometry.C1Boundary
import PDEFoundation.Analysis.Newtonian.Representation.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Common inward directions for intersecting smooth walls

Sections 2 and 4. Finite unions of finite intersections of strict
smooth inequalities admit local inward translations when their active walls
have a common inward direction. The annular case models round collars.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE Set Filter Topology Metric
open scoped ENNReal

private theorem exists_ball_wall_sign {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Vec d → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (x e : Vec d)
    (he : ∀ i, f i x = 0 → 0 < fderiv ℝ (f i) x e) :
    ∃ r : ℝ, 0 < r ∧ ∀ i,
      (∀ y ∈ ball x r, 0 < f i y) ∨ (∀ y ∈ ball x r, f i y < 0) ∨
        (∀ y ∈ ball x r, 0 < fderiv ℝ (f i) y e) := by
  classical
  let := Fintype.ofFinite ι
  let A (i : ι) : Set (Vec d) :=
    if 0 < f i x then {y | 0 < f i y}
    else if f i x < 0 then {y | f i y < 0}
    else {y | 0 < fderiv ℝ (f i) y e}
  have hA (i : ι) : A i ∈ 𝓝 x := by
    by_cases hp : 0 < f i x
    · simp only [A, ite_eq_left hp]
      exact continuousAt_const.eventually_lt (hf i).continuous.continuousAt hp
    by_cases hn : f i x < 0
    · simp only [A, ite_eq_right hp, ite_eq_left hn]
      exact (hf i).continuous.continuousAt.eventually_lt continuousAt_const hn
    have hd : 0 < fderiv ℝ (f i) x e := he i (le_antisymm (not_lt.mp hp) (not_lt.mp hn))
    have hc : Continuous (fun y => fderiv ℝ (f i) y e) :=
      ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    simp only [A, ite_eq_right hp, ite_eq_right hn]
    exact continuousAt_const.eventually_lt hc.continuousAt hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (iInter_mem.2 hA)
  refine ⟨r, hr, fun i => ?_⟩
  have hs : ball x r ⊆ A i := hball.trans (iInter_subset A i)
  by_cases hp : 0 < f i x
  · simp only [A, ite_eq_left hp] at hs
    exact Or.inl (fun _ hy => hs hy)
  by_cases hn : f i x < 0
  · simp only [A, ite_eq_right hp, ite_eq_left hn] at hs
    exact Or.inr (Or.inl (fun _ hy => hs hy))
  · simp only [A, ite_eq_right hp, ite_eq_right hn] at hs
    exact Or.inr (Or.inr (fun _ hy => hs hy))

private theorem shift_mem_ball {d : ℕ} {x y e : Vec d} {r t : ℝ}
    (hy : y ∈ ball x (r / 2)) (ht : 0 ≤ t) (ht' : t ≤ r / 2 / (‖e‖ + 1)) :
    y + t • e ∈ ball x r := by
  have hpos : 0 < ‖e‖ + 1 := by positivity
  have hprod := (le_div_iff₀ hpos).mp ht'
  rw [mem_ball] at hy ⊢
  calc
    dist (y + t • e) x ≤ dist (y + t • e) y + dist y x := dist_triangle _ _ _
    _ = t * ‖e‖ + dist y x := by
      rw [dist_eq_norm (y + t • e) y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
    _ < r := by linarith

/-- A finite union of domains defined by finitely many strict smooth inequalities
has local inward directions if every wall through a frontier point has positive
directional derivative in a common direction there. -/
theorem hasLocalInwardDirections_iUnion_constraints {d : ℕ} {ι κ : Type*}
    [Finite ι] [Finite κ] (f : ι → Vec d → ℝ) (s : κ → Finset ι)
    (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hnormal : ∀ x ∈ frontier (⋃ j, {y | ∀ i ∈ s j, 0 < f i y}),
      ∃ e : Vec d, ∀ i, f i x = 0 → 0 < fderiv ℝ (f i) x e) :
    HasLocalInwardDirections (⋃ j, {y | ∀ i ∈ s j, 0 < f i y}) := by
  classical
  let V : Set (Vec d) := ⋃ j, {y | ∀ i ∈ s j, 0 < f i y}
  intro x hx
  obtain ⟨e, he⟩ := hnormal x hx
  obtain ⟨r, hr, hball⟩ := exists_ball_wall_sign f hf x e he
  let δ := r / 2 / (‖e‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨ball x (r / 2), e, δ, isOpen_ball, mem_ball_self (by positivity), hδ, ?_⟩
  intro y hy t ht htδ
  have hycl : y ∈ closure V := hy.1
  rw [show V = ⋃ j, {y | ∀ i ∈ s j, 0 < f i y} from rfl, closure_iUnion_of_finite] at hycl
  obtain ⟨j, hj⟩ := mem_iUnion.1 hycl
  refine mem_iUnion.2 ⟨j, ?_⟩
  intro i hi
  have hyi : 0 ≤ f i y :=
    closure_minimal (fun z hz => (hz i hi).le)
      (isClosed_le continuous_const (hf i).continuous) hj
  have hy' : ∀ a ∈ Icc (0 : ℝ) t, y + a • e ∈ ball x r :=
    fun a ha => shift_mem_ball hy.2 ha.1 (ha.2.trans htδ.le)
  rcases hball i with hp | hn | hd
  · exact hp _ (hy' t ⟨ht.le, le_rfl⟩)
  · have h := hn (y + (0 : ℝ) • e) (hy' 0 ⟨le_rfl, ht.le⟩)
    simp only [zero_smul, add_zero] at h
    exact (h.not_ge hyi).elim
  · let F : ℝ → ℝ := fun a => f i (y + a • e)
    have hF : Continuous F := (hf i).continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))
    have hmono : StrictMonoOn F (Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuousOn fun a ha => ?_
      have ha' : a ∈ Icc (0 : ℝ) t := interior_subset ha
      have hline : HasDerivAt (fun b : ℝ => y + b • e) e a := by
        simpa only [id, one_smul] using ((hasDerivAt_id a).smul_const e).const_add y
      have hf' := ((hf i).differentiable one_ne_zero (y + a • e)).hasFDerivAt
      change 0 < deriv (f i ∘ fun b : ℝ => y + b • e) a
      rw [(hf'.comp_hasDerivAt a hline).deriv]
      exact hd _ (hy' a ha')
    have hlt := hmono (show (0 : ℝ) ∈ Icc (0 : ℝ) t from ⟨le_rfl, ht.le⟩)
      (show t ∈ Icc (0 : ℝ) t from ⟨ht.le, le_rfl⟩) ht
    have hzero : F 0 = f i y := by simp only [F, zero_smul, add_zero]
    exact (hzero ▸ hyi : 0 ≤ F 0).trans_lt hlt

/-- The open concentric annulus between squared radii a² and b². -/
@[expose] def roundAnnulus {d : ℕ} (c : Vec d) (a b : ℝ) : Set (Vec d) :=
  {x | a ^ 2 < euclideanSqDist x c ∧ euclideanSqDist x c < b ^ 2}

/-- The derivative of squared Euclidean distance in a given direction. -/
theorem fderiv_euclideanSqDist_apply {d : ℕ} (c x e : Vec d) :
    fderiv ℝ (fun y => euclideanSqDist y c) x e = 2 * vecDot (x - c) e := by
  have hsub : HasFDerivAt (fun y : Vec d => y - c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const c
  have hs := (NewtonRepresentation.hasFDerivAt_vecNormSq (x - c)).comp x hsub
  change fderiv ℝ (vecNormSq ∘ fun y => y - c) x e = _
  rw [hs.fderiv]
  change (∑ i : Fin d, (2 * (x - c) i) •
    (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) e = _
  rw [← (NewtonRepresentation.hasFDerivAt_vecNormSq (x - c)).fderiv]
  exact NewtonRepresentation.fderiv_vecNormSq_apply (x - c) e

/-- The two walls of a round collar admit inward translations for arbitrary center
and strictly ordered positive radii. -/
theorem hasLocalInwardDirections_roundAnnulus {d : ℕ} (c : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : HasLocalInwardDirections (roundAnnulus c a b) := by
  let f : Bool → Vec d → ℝ := fun
    | false => fun x => euclideanSqDist x c - a ^ 2
    | true => fun x => b ^ 2 - euclideanSqDist x c
  have hV : roundAnnulus c a b = ⋃ _ : Unit, {x | ∀ i ∈ (Finset.univ : Finset Bool), 0 < f i x} := by
    ext x
    simp only [roundAnnulus, mem_ofPred_eq, mem_iUnion, Finset.mem_univ, true_implies,
      exists_const, Bool.forall_bool, f, sub_pos]
  have hs : ContDiff ℝ 1 (fun y => euclideanSqDist y c) :=
    (contDiff_euclideanSqDist_left c).of_le (by simp)
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hfin : ∀ i, ContDiff ℝ 1 (f i) := by
    intro i
    cases i
    · exact hs.sub contDiff_const
    · exact contDiff_const.sub hs
  rw [hV]
  apply hasLocalInwardDirections_iUnion_constraints f (fun _ : Unit => Finset.univ) hfin
  intro x _
  have hlow (e : Vec d) : fderiv ℝ (f false) x e = 2 * vecDot (x - c) e := by
    change fderiv ℝ (fun y => euclideanSqDist y c - a ^ 2) x e = _
    rw [fderiv_sub_const, fderiv_euclideanSqDist_apply]
  have hhigh (e : Vec d) : fderiv ℝ (f true) x e = -(2 * vecDot (x - c) e) := by
    change fderiv ℝ (fun y => b ^ 2 - euclideanSqDist y c) x e = _
    rw [fderiv_const_sub, neg_apply, fderiv_euclideanSqDist_apply]
  by_cases h : euclideanSqDist x c = a ^ 2
  · refine ⟨x - c, fun i hi => ?_⟩
    cases i
    · rw [hlow]
      change 0 < 2 * euclideanSqDist x c
      rw [h]
      positivity
    · change b ^ 2 - euclideanSqDist x c = 0 at hi
      linarith
  · refine ⟨-(x - c), fun i hi => ?_⟩
    cases i
    · exact (h (sub_eq_zero.mp hi)).elim
    · change b ^ 2 - euclideanSqDist x c = 0 at hi
      rw [hhigh]
      rw [show vecDot (x - c) (-(x - c)) = -vecDot (x - c) (x - c) by
        simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]]
      change 0 < -(2 * -euclideanSqDist x c)
      have hb : 0 < b := ha.trans hab
      rw [show euclideanSqDist x c = b ^ 2 by linarith]
      nlinarith

/-- Ambient compactly supported smooth approximation on round collars,
in the Euclidean Sobolev norm. -/
theorem exists_compact_smooth_approx_roundAnnulus {n : ℕ} (c : Vec (n + 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (roundAnnulus c a b) (ENNReal.ofReal p)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : Vec (n + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w1pPairNorm (roundAnnulus c a b) p (φ - u.toFun) (classicalGradient φ - u.grad) < ε := by
  apply exists_compact_smooth_approx_of_local_inward_directions _ _
    (hasLocalInwardDirections_roundAnnulus c ha hab) hp u hε
  · exact (isOpen_lt continuous_const (continuous_euclideanSqDist_left c)).inter
      (isOpen_euclideanBall c b)
  · have hb : Bornology.IsBounded (Metric.ball c b) := Metric.isBounded_ball
    exact hb.subset (fun x hx => euclideanBall_subset_supBall (ha.trans hab) hx.2)

/-- A round collar is open. -/
theorem isOpen_roundAnnulus {d : ℕ} (c : Vec d) (a b : ℝ) :
    IsOpen (roundAnnulus c a b) :=
  (isOpen_lt continuous_const (continuous_euclideanSqDist_left c)).inter
    (isOpen_euclideanBall c b)

/-- A round collar with positive outer radius is bounded. -/
theorem isBounded_roundAnnulus {d : ℕ} (c : Vec d) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Bornology.IsBounded (roundAnnulus c a b) :=
  Metric.isBounded_ball.subset (fun _ hx => euclideanBall_subset_supBall hb hx.2)

private theorem fderiv_euclideanSqDist_ne_zero {d : ℕ} {c x : Vec d} (hx : x ≠ c) :
    fderiv ℝ (fun y => euclideanSqDist y c) x ≠ 0 := by
  intro he
  have h := fderiv_euclideanSqDist_apply c x (x - c)
  rw [he, zero_apply] at h
  have hn : 0 < euclideanSqDist x c := by
    refine lt_of_le_of_ne (euclideanSqDist_nonneg x c) ?_
    intro hzero
    exact hx (sub_eq_zero.mp (vecNormSq_eq_zero hzero.symm))
  change 0 = 2 * euclideanSqDist x c at h
  linarith

/-- An annulus with a positive inner radius and a larger outer radius has two
smooth boundary components. -/
theorem hasC1Boundary_roundAnnulus {d : ℕ} (c : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : HasC1Boundary (roundAnnulus c a b) := by
  let V := roundAnnulus c a b
  let g : Vec d → ℝ := fun y => euclideanSqDist y c
  have hg := continuous_euclideanSqDist_left c
  have hd : ContDiff ℝ 1 g := (contDiff_euclideanSqDist_left c).of_le (by simp)
  have habsq : a ^ 2 < b ^ 2 := by nlinarith
  intro x hx
  rw [(isOpen_roundAnnulus c a b).frontier_eq] at hx
  have hclosed : IsClosed {y | a ^ 2 ≤ g y ∧ g y ≤ b ^ 2} :=
    (isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const)
  have hsub : V ⊆ {y | a ^ 2 ≤ g y ∧ g y ≤ b ^ 2} := by
    intro y hy
    exact ⟨hy.1.le, hy.2.le⟩
  have hmem : a ^ 2 ≤ g x ∧ g x ≤ b ^ 2 := closure_minimal hsub hclosed hx.1
  by_cases hxa : g x = a ^ 2
  · let W := euclideanBall c b ∩ {y | y ≠ c}
    have hxne : x ≠ c := by
      intro he
      change euclideanSqDist x c = a ^ 2 at hxa
      rw [he, euclideanSqDist_self] at hxa
      nlinarith
    refine ⟨W, (isOpen_euclideanBall c b).inter isOpen_ne, ⟨show g x < b ^ 2 by rwa [hxa], hxne⟩,
      fun y => a ^ 2 - g y, contDiff_const.sub hd, ?_, ?_⟩
    · intro y hy
      change fderiv ℝ (fun z => a ^ 2 - euclideanSqDist z c) y ≠ 0
      rw [fderiv_const_sub, neg_ne_zero]
      exact fderiv_euclideanSqDist_ne_zero hy.2
    · ext y
      change ((a ^ 2 < g y ∧ g y < b ^ 2) ∧ y ∈ W) ↔ y ∈ W ∧ a ^ 2 - g y < 0
      rw [sub_neg]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1⟩⟩
  · have hxgt : a ^ 2 < g x := lt_of_le_of_ne hmem.1 (Ne.symm hxa)
    let W := {y | a ^ 2 < g y}
    refine ⟨W, isOpen_lt continuous_const hg, hxgt, fun y => g y - b ^ 2,
      hd.sub contDiff_const, ?_, ?_⟩
    · intro y hy
      change fderiv ℝ (fun z => euclideanSqDist z c - b ^ 2) y ≠ 0
      rw [fderiv_sub_const]
      apply fderiv_euclideanSqDist_ne_zero
      intro he
      change a ^ 2 < euclideanSqDist y c at hy
      rw [he, euclideanSqDist_self] at hy
      exact (not_lt_of_ge (sq_nonneg a)) hy
    · ext y
      change ((a ^ 2 < g y ∧ g y < b ^ 2) ∧ a ^ 2 < g y) ↔
        a ^ 2 < g y ∧ g y - b ^ 2 < 0
      rw [sub_neg]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

end IsotropicDrift.Foundations.Extension

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Dirichlet
public import IsotropicDrift.Foundations.MeasFields.Transform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The linear Dirichlet solution on fixed domains, balls with holes, and as a measurable field

Forms of `hasMeasVersion_dirichlet_randomDomain` for the domains of the constructions:

* a fixed bounded open set (a ball or a cube);
* the conclusion as `MeasField` / `MeasVecField` of the zero extensions;
* a ball (or any measurable family of open sets) minus a random closed set `K ω`;
* the measurability of the event on which a coefficient field is bounded and coercive with given
  constants (the sets `X_j` of Section 13).
-/

public section

open PDE MeasureTheory Set Filter
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

open RoughDrift Construction

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- **The linear Dirichlet solution on a fixed bounded open set** (a ball, a cube, a bounded
Lipschitz domain).  Ellipticity constants may depend on the parameter. -/
theorem hasMeasVersion_dirichlet (hd : 0 < d) {B : Set (PDE.Vec d)} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B)
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : HasMeasVersion (volume.restrict B) A) (hF : HasMeasVersion (volume.restrict B) F)
    (hs : HasMeasVersion (volume.restrict B) s) (hg : HasMeasVersion (volume.restrict B) g)
    (hDg : HasMeasVersion (volume.restrict B) Dg)
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) B (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 B (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict B))
    (hu : ∀ ω, IsDirichletSolution B (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    HasMeasVersion (volume.restrict B) u ∧ HasMeasVersion (volume.restrict B) Du := by
  have hBm := hB.measurableSet
  obtain ⟨h1, h2⟩ := hasMeasVersion_dirichlet_randomDomain (Ω := Ω) hd (U := fun _ => B)
    (MeasOpenSet.const hB) (fun _ => hBb)
    ((HasMeasVersion.restrict_iff_indicator hBm).1 hA)
    ((HasMeasVersion.restrict_iff_indicator hBm).1 hF)
    ((HasMeasVersion.restrict_iff_indicator hBm).1 hs)
    ((HasMeasVersion.restrict_iff_indicator hBm).1 hg)
    ((HasMeasVersion.restrict_iff_indicator hBm).1 hDg) hκ hAc hF2 hs2 hu
  exact ⟨(HasMeasVersion.restrict_iff_indicator hBm).2 h1,
    (HasMeasVersion.restrict_iff_indicator hBm).2 h2⟩

/-- A field which is `L²` on a bounded open set, extended by zero, is locally integrable. -/
private theorem locallyIntegrable_indicator_of_memLp {U : Set (PDE.Vec d)}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) {f : PDE.Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : LocallyIntegrable (U.indicator f) volume := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have h : IntegrableOn f U volume := hf.integrable (by norm_num)
  exact (h.integrable_indicator hU).locallyIntegrable

/-- The zero extensions of the solution and of its gradient are measurable random fields. -/
theorem measField_dirichlet_randomDomain (hd : 0 < d) {U : Ω → Set (PDE.Vec d)}
    (hU : MeasOpenSet U) (hUb : ∀ ω, Bornology.IsBounded (U ω))
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : HasMeasVersion volume (fun ω => (U ω).indicator (A ω)))
    (hF : HasMeasVersion volume (fun ω => (U ω).indicator (F ω)))
    (hs : HasMeasVersion volume (fun ω => (U ω).indicator (s ω)))
    (hg : HasMeasVersion volume (fun ω => (U ω).indicator (g ω)))
    (hDg : HasMeasVersion volume (fun ω => (U ω).indicator (Dg ω)))
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) (U ω) (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 (U ω) (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict (U ω)))
    (hu : ∀ ω, IsDirichletSolution (U ω) (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    MeasField (fun ω => (U ω).indicator (u ω)) ∧
      MeasVecField (fun ω => (U ω).indicator (Du ω)) := by
  obtain ⟨h1, h2⟩ := hasMeasVersion_dirichlet_randomDomain hd hU hUb hA hF hs hg hDg hκ hAc
    hF2 hs2 hu
  have hUm : ∀ ω, MeasurableSet (U ω) := fun ω => (hU.isOpen ω).measurableSet
  refine ⟨MeasField.of_hasMeasVersion h1 fun ω =>
    locallyIntegrable_indicator_of_memLp (hUm ω) (hUb ω) (hu ω).2.2.2.1, ?_⟩
  refine MeasVecField.of_hasMeasVersion h2 fun ω i => ?_
  have heq : (fun x => (U ω).indicator (Du ω) x i) = (U ω).indicator fun x => Du ω x i := by
    funext x
    by_cases hx : x ∈ U ω
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]
  rw [heq]
  exact locallyIntegrable_indicator_of_memLp (hUm ω) (hUb ω) ((hu ω).2.2.2.2.1 i)

/-- Measurable random fields as data on a fixed bounded open set: the zero extensions of the
solution and of its gradient are measurable random fields. -/
theorem measField_dirichlet (hd : 0 < d) {B : Set (PDE.Vec d)} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B)
    {A : Ω → PDE.Vec d → PDE.Mat d} {F Dg Du : Ω → PDE.Vec d → PDE.Vec d}
    {s g u : Ω → PDE.Vec d → ℝ}
    (hA : MeasMatField A) (hF : MeasVecField F) (hs : MeasField s) (hg : MeasField g)
    (hDg : MeasVecField Dg)
    {κ M : Ω → ℝ} (hκ : ∀ ω, 0 < κ ω)
    (hAc : ∀ ω, IsBoundedCoercive (A ω) B (κ ω) (M ω))
    (hF2 : ∀ ω, VecMemLp 2 B (F ω)) (hs2 : ∀ ω, MemLp (s ω) 2 (volume.restrict B))
    (hu : ∀ ω, IsDirichletSolution B (A ω) (F ω) (s ω) (g ω) (Dg ω) (u ω) (Du ω)) :
    MeasField (fun ω => B.indicator (u ω)) ∧
      MeasVecField (fun ω => B.indicator (Du ω)) := by
  have hBm := hB.measurableSet
  have hind : ∀ {E : Type} [Zero E] [MeasurableSpace E] (f : Ω → PDE.Vec d → E),
      HasMeasVersion volume f → HasMeasVersion volume (fun ω => B.indicator (f ω)) :=
    fun f hf => (HasMeasVersion.restrict_iff_indicator hBm).1 (hf.restrict B)
  exact measField_dirichlet_randomDomain hd (U := fun _ => B) (MeasOpenSet.const hB)
    (fun _ => hBb) (hind A hA.hasMeasVersion) (hind F hF.hasMeasVersion)
    (hind s hs.hasMeasVersion) (hind g hg.hasMeasVersion) (hind Dg hDg.hasMeasVersion) hκ
    hAc hF2 hs2 hu

/-! ### Domains with random holes -/

/-- A Euclidean ball is bounded. -/
theorem isBounded_eBall (x : PDE.Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) := by
  refine (Metric.isBounded_ball (x := x) (r := max r 0 + 1)).subset fun y hy => ?_
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_left r 0) (lt_add_one _))
  refine le_of_lt (lt_of_le_of_lt ?_ (show PDE.vecEuclideanNorm (y - x) < r from hy))
  refine (pi_norm_le_iff_of_nonneg (PDE.vecEuclideanNorm_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have h : (y - x) i * (y - x) i ≤ ∑ j, (y - x) j * (y - x) j :=
    Finset.single_le_sum (f := fun j => (y - x) j * (y - x) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [pow_two]
  exact h

/-- The punctured domains `B_R(z) \ K ω` form a measurable family of open sets as soon as the
closed sets `K ω` have measurably decidable disjointness from rational boxes. -/
theorem measOpenSet_eBall_diff {z : Ω → PDE.Vec d} (hz : Measurable z) {R : Ω → ℝ}
    (hR : Measurable R) {K : Ω → Set (PDE.Vec d)} (hK : ∀ ω, IsClosed (K ω))
    (hdisj : ∀ a b : Fin d → ℚ, MeasurableSet {ω | Disjoint (ratBox a b) (K ω)}) :
    MeasOpenSet (fun ω => eBall (z ω) (R ω) \ K ω) :=
  (measOpenSet_eBall hz hR).diff hK hdisj

/-- **Balls with random holes.** `K ω` closed with measurable graph, every point of which has
neighbourhoods of positive measure in `K ω`. -/
theorem measOpenSet_eBall_diff_of_graph {z : Ω → PDE.Vec d} (hz : Measurable z) {R : Ω → ℝ}
    (hR : Measurable R) {K : Ω → Set (PDE.Vec d)} (hK : ∀ ω, IsClosed (K ω))
    (hg : MeasurableSet {p : Ω × PDE.Vec d | p.2 ∈ K p.1})
    (hpos : ∀ ω, ∀ x ∈ K ω, ∀ ε > 0, volume (K ω ∩ Metric.ball x ε) ≠ 0) :
    MeasOpenSet (fun ω => eBall (z ω) (R ω) \ K ω) :=
  measOpenSet_eBall_diff hz hR hK fun a b =>
    measurableSet_disjoint_of_graph hK hg hpos (isCompact_ratBox a b)

/-! ### The event of bounded coercivity -/

/-- For fixed constants, the set of parameters at which a field with a measurable version is
bounded and coercive is measurable. -/
theorem measurableSet_isBoundedCoercive {U : Set (PDE.Vec d)}
    {A : Ω → PDE.Vec d → PDE.Mat d} (hA : HasMeasVersion (volume.restrict U) A) (κ M : ℝ) :
    MeasurableSet {ω | IsBoundedCoercive (A ω) U κ M} := by
  by_cases hM : 0 ≤ M
  swap
  · have : {ω | IsBoundedCoercive (A ω) U κ M} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω h => hM h.bound_nonneg
    rw [this]
    exact MeasurableSet.empty
  set C1 : Set (PDE.Mat d) := {a | ∀ ξ : PDE.Vec d,
    vecEuclideanNorm (matVecMul a ξ) ≤ M * vecEuclideanNorm ξ} with hC1
  set C2 : Set (PDE.Mat d) := {a | ∀ ξ : PDE.Vec d,
    κ * vecNormSq ξ ≤ vecDot ξ (matVecMul a ξ)} with hC2
  have hmv : ∀ ξ : PDE.Vec d, Continuous fun a : PDE.Mat d => matVecMul a ξ := fun ξ =>
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      (continuous_id.matrix_elem i j).mul continuous_const
  have hnorm : Continuous fun v : PDE.Vec d => vecEuclideanNorm v := by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop
  have h1 : IsClosed C1 := by
    rw [hC1, show {a : PDE.Mat d | ∀ ξ : PDE.Vec d,
        vecEuclideanNorm (matVecMul a ξ) ≤ M * vecEuclideanNorm ξ} =
        ⋂ ξ : PDE.Vec d, {a | vecEuclideanNorm (matVecMul a ξ) ≤ M * vecEuclideanNorm ξ} by
      ext a
      simp only [mem_ofPred_eq, mem_iInter]]
    exact isClosed_iInter fun ξ => isClosed_le (hnorm.comp (hmv ξ)) continuous_const
  have h2 : IsClosed C2 := by
    rw [hC2, show {a : PDE.Mat d | ∀ ξ : PDE.Vec d,
        κ * vecNormSq ξ ≤ vecDot ξ (matVecMul a ξ)} =
        ⋂ ξ : PDE.Vec d, {a | κ * vecNormSq ξ ≤ vecDot ξ (matVecMul a ξ)} by
      ext a
      simp only [mem_ofPred_eq, mem_iInter]]
    refine isClosed_iInter fun ξ => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (hmv ξ))
  have hmeas : ∀ C : Set (PDE.Mat d), IsClosed C →
      MeasurableSet {ω | ∀ᵐ x ∂volume.restrict U, A ω x ∈ C} := by
    intro C hC
    have hCm : MeasurableSet C := by
      have : BorelSpace (PDE.Mat d) := inferInstance
      exact hC.measurableSet
    exact hA.measurableSet_ae (S := Prod.snd ⁻¹' C) (measurable_snd hCm)
  have heq : {ω | IsBoundedCoercive (A ω) U κ M} =
      {ω | ∀ᵐ x ∂volume.restrict U, A ω x ∈ C1} ∩
        {ω | ∀ᵐ x ∂volume.restrict U, A ω x ∈ C2} := by
    ext ω
    refine ⟨fun h => ⟨h.bound, h.coercive⟩, fun h => ⟨fun i j => ?_, hM, h.1, h.2⟩⟩
    exact ((HasMeasVersion.matrix_iff.1 hA) i j).aestronglyMeasurable ω
  rw [heq]
  exact (hmeas C1 h1).inter (hmeas C2 h2)

end IsotropicDrift.Foundations.MeasFields

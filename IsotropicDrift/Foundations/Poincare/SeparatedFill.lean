/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.PerforationGeometry
public import IsotropicDrift.Foundations.Poincare.ScaledHoleFill
import IsotropicDrift.Foundations.Gluing.ContinuousTrace
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Filling a family of separated round holes

Disjoint collars let the individual fill costs sum without a factor counting
the holes. This is the energy extension for the separated case.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal Topology Function

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The open ball lies in its corresponding closed ball. -/
theorem euclideanBall_subset_euclideanClosedBall_self (z : Vec d) (r : ℝ) :
    euclideanBall z r ⊆ euclideanClosedBall z r := fun _ hx =>
  show euclideanSqDist _ _ ≤ _ from hx.le

private theorem closedBall_mono_pos (z : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    euclideanClosedBall z a ⊆ euclideanClosedBall z b := by
  intro x hx
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (ha.trans hab)).mpr
    (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le ha).mp hx).trans hab)

private theorem sphere_of_mem_frontier_ball {z x : Vec d} {r : ℝ}
    (hx : x ∈ frontier (euclideanBall z r)) : x ∈ euclideanSphere z r := by
  rw [(isOpen_euclideanBall _ _).frontier_eq] at hx
  have hc := closure_minimal (euclideanBall_subset_euclideanClosedBall_self z r)
    (isClosed_euclideanClosedBall z r) hx.1
  exact le_antisymm hc (le_of_not_gt hx.2)

/-- For smooth input the fill gives an H¹ extension across all the round holes.
The multiplier is fixed by dimension and relative collar width before choosing
the domain, hole family, or datum. -/
theorem exists_smooth_energy_extension_perforated (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] {U : Set (Vec d)},
      IsOpen U → Bornology.IsBounded U → ∀ (z : ι → Vec d) (r : ι → ℝ),
      (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ U) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : Vec d → ℝ, ContDiff ℝ 1 u →
        ∃ v : H1Function U, EqOn v.toFun u (perforated U z r) ∧
          (∫ x in U, vecNormSq (v.grad x)) ≤
            C * ∫ x in perforated U z r, vecNormSq (classicalGradient u x) := by
  obtain ⟨C, hC, hFill⟩ := exists_smooth_roundHole_fill (d := d) hd hq
  refine ⟨1 + C, by positivity, fun {ι} _ {U} hU hUb z r hr hsub hdj u hu => ?_⟩
  classical
  let W := perforated U z r
  let B (i : ι) := euclideanBall (z i) (r i)
  let A (i : ι) := roundAnnulus (z i) (r i) (q * r i)
  let R (i : ι) := euclideanClosedBall (z i) (q * r i)
  have hqR (i : ι) : r i < q * r i := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq (hr i)
  have hH (i : ι) : euclideanClosedBall (z i) (r i) ⊆ R i :=
    closedBall_mono_pos (z i) (hr i).le (hqR i).le
  have hB (i : ι) : B i ⊆ R i :=
    (euclideanBall_subset_euclideanClosedBall_self _ _).trans (hH i)
  have hA (i : ι) : A i ⊆ R i :=
    sdiff_subset.trans (euclideanBall_subset_euclideanClosedBall_self _ _)
  have hAW (i : ι) : A i ⊆ W := by
    intro x hx
    refine ⟨hsub i (hA i hx), ?_⟩
    rintro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact hx.2 (hji ▸ hj)
    · exact Set.disjoint_left.mp (hdj hji) (hH j hj) (hA i hx)
  have hWU : W ⊆ U := sdiff_subset
  let V : Option ι → Set (Vec d)
    | none => W
    | some i => B i
  have hVo : ∀ i, IsOpen (V i)
    | none => isOpen_perforated hU _ _
    | some i => isOpen_euclideanBall _ _
  have hVU : ∀ i, V i ⊆ U
    | none => hWU
    | some i => (hB i).trans (hsub i)
  have hWB (i : ι) : Disjoint W (B i) :=
    Set.disjoint_left.mpr fun x hw hb =>
      hw.2 (mem_iUnion.mpr ⟨i, euclideanBall_subset_euclideanClosedBall_self _ _ hb⟩)
  have hVB : Pairwise (Disjoint on V) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hWB j
    | some i =>
      cases j with
      | none => exact (hWB i).symm
      | some j =>
        exact (hdj (fun h => hij (congrArg some h))).mono (hB i) (hB j)
  choose v hv hvEq hvE using fun i => hFill (z i) (r i) (hr i) u hu
  let f : Option ι → Vec d → ℝ
    | none => u
    | some i => v i
  have hf : ∀ i, ContDiff ℝ 1 (f i)
    | none => hu
    | some i => hv i
  let smoothOn {D : Set (Vec d)} (hD : IsOpen D) (hDU : D ⊆ U)
      {w : Vec d → ℝ} (hw : ContDiff ℝ 1 w) : H1Function D :=
    H1Function.ofContDiffOnIsSobolevRegularDomain
      ⟨hD.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain (hUb.subset hDU)⟩ hw
  let g (i : Option ι) := (smoothOn (hVo i) (hVU i) (hf i)).toW1pFunction
  let l := (smoothOn hU Subset.rfl hu).toW1pFunction
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have ht (i : Option ι) (x : Vec d) (_ : x ∈ U) (hx : x ∈ frontier (V i)) :
      Tendsto (fun y => (g i).toFun y - l.toFun y) (𝓝[V i] x) (𝓝 0) := by
    have hxeq : f i x = u x := by
      cases i with
      | none => rfl
      | some i => exact hvEq i (sphere_of_mem_frontier_ball hx)
    change Tendsto (fun y => f i y - u y) (𝓝[V i] x) (𝓝 0)
    have ht' : Tendsto (fun y => f i y - u y) (𝓝 x) (𝓝 (f i x - u x)) :=
      ((hf i).continuous.sub hu.continuous).continuousAt.tendsto
    simp only [hxeq, sub_self] at ht'
    exact ht'.mono_left nhdsWithin_le_nhds
  obtain ⟨G, hG⟩ := Gluing.exists_w1p_glued_of_frontier_tendsto
    ENNReal.ofNat_ne_top hU V hVo hVU hVB g l (fun i x hx => ht i x hx.1 hx.2)
  let w := G.toH1Function
  have hGw (i : Option ι) : EqOn w.grad (classicalGradient (f i)) (V i) := (hG i).2
  refine ⟨w, (hG none).1, ?_⟩
  let e := fun x => vecNormSq (w.grad x)
  let e₀ := fun x => vecNormSq (classicalGradient u x)
  have he : IntegrableOn e U := integrableOn_vecNormSq_of_memVectorL2On w.gradMemL2
  have he₀ : IntegrableOn e₀ U :=
    integrableOn_vecNormSq_of_memVectorL2On (smoothOn hU Subset.rfl hu).gradMemL2
  have hua : U =ᵐ[volume] W ∪ ⋃ i, B i :=
    ae_eq_perforated_union_balls z r hr (fun i => (hH i).trans (hsub i))
  have hCover : U =ᵐ[volume] ⋃ i, V i := by
    have heq : (⋃ i, V i) = W ∪ ⋃ i, B i := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases i with
        | none => exact Or.inl hi
        | some i => exact Or.inr ⟨i, hi⟩
      · rintro (h | ⟨i, h⟩)
        · exact ⟨none, h⟩
        · exact ⟨some i, h⟩
    rwa [heq]
  have hEnergy :
      (∫ x in U, e x) = (∫ x in W, e₀ x) +
        ∑ i : ι, ∫ x in B i, vecNormSq (classicalGradient (v i) x) := by
    rw [Measure.restrict_congr_set hCover, integral_iUnion_fintype
      (fun i => (hVo i).measurableSet) hVB (fun i => he.mono_set (hVU i)),
      Fintype.sum_option]
    congr 1
    · exact setIntegral_congr_fun (hVo none).measurableSet fun x hx =>
        congrArg vecNormSq (hGw none hx)
    · apply Finset.sum_congr rfl
      intro i _
      exact setIntegral_congr_fun (hVo (some i)).measurableSet fun x hx =>
        congrArg vecNormSq (hGw (some i) hx)
  have hsum : (∑ i : ι, ∫ x in A i, e₀ x) ≤ ∫ x in W, e₀ x := by
    rw [← integral_iUnion_fintype
      (fun i => (isOpen_roundAnnulus _ _ _).measurableSet)
      (fun _ _ hij => (hdj hij).mono (hA _) (hA _))
      (fun i => he₀.mono_set ((hAW i).trans hWU))]
    exact setIntegral_mono_set (he₀.mono_set hWU)
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
      (Filter.Eventually.of_forall (iUnion_subset hAW))
  change (∫ x in U, e x) ≤ (1 + C) * ∫ x in W, e₀ x
  rw [hEnergy, add_mul, one_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i : ι, C * ∫ x in A i, e₀ x :=
      Finset.sum_le_sum fun i _ => hvE i
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hC

end IsotropicDrift.Foundations.Poincare

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.CoarseGrained.L2Spaces
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.Poincare.ConnectedCover
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.Mean

/-!
# Poincaré–Wirtinger on bounded Lipschitz domains

Support for the proof steps `l.cg#a` and `l.cg#euler-lagrange` (Section 6), which use
that `∇H¹(U)` is closed in `L²(U)^d` on a bounded Lipschitz domain `U`.

* `graphNode_lipschitz_segment_patch`: near every point of the closure of a domain with Lipschitz
  boundary there is a patch with straight segment access to an open set inside the domain;
* `graphNode_lipschitz_poincare`: the `L²` Poincaré–Wirtinger inequality on a bounded connected
  open set with Lipschitz boundary;
* `graphNode_isClosed_gradientRange`: `∇H¹(U)` is closed in `L²(U)^d`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction IsotropicDrift.Foundations

variable {d : ℕ}

private theorem graphNode_vecDot_add_left (x y z : Vec d) :
    vecDot (x + y) z = vecDot x z + vecDot y z :=
  add_dotProduct x y z

private theorem graphNode_vecDot_smul_left (c : ℝ) (x y : Vec d) :
    vecDot (c • x) y = c * vecDot x y :=
  smul_dotProduct c x y

private theorem graphNode_vecDot_sub_left (x y z : Vec d) :
    vecDot (x - y) z = vecDot x z - vecDot y z :=
  sub_dotProduct x y z

private theorem graphNode_isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem graphNode_mem_eBall_self (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

/-- A point of the segment from `x` to `b`, both within `r` of `q`, is within `r` of `q`. -/
private theorem graphNode_segment_mem_eBall {q x b : Vec d} {r s : ℝ} (hx : x ∈ eBall q r)
    (hb : b ∈ eBall q r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (1 - s) • x + s • b ∈ eBall q r := by
  have hx' : vecEuclideanNorm (x - q) < r := hx
  have hb' : vecEuclideanNorm (b - q) < r := hb
  change vecEuclideanNorm ((1 - s) • x + s • b - q) < r
  have he : (1 - s) • x + s • b - q = (1 - s) • (x - q) + s • (b - q) := by module
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hs1),
    abs_of_nonneg hs0]
  rcases hs0.eq_or_lt with h | h
  · subst h
    simpa using hx'
  have h1 := mul_le_mul_of_nonneg_left hx'.le (sub_nonneg.mpr hs1)
  have h2 := mul_lt_mul_of_pos_left hb' h
  linarith only [h1, h2]

/-- The projection `v ↦ v - (v · e) e` onto the orthogonal complement of a unit vector. -/
private def graphNodeProj (e v : Vec d) : Vec d := v - vecDot v e • e

private theorem graphNodeProj_add (e v w : Vec d) :
    graphNodeProj e (v + w) = graphNodeProj e v + graphNodeProj e w := by
  unfold graphNodeProj
  rw [graphNode_vecDot_add_left]
  module

private theorem graphNodeProj_smul (e v : Vec d) (c : ℝ) :
    graphNodeProj e (c • v) = c • graphNodeProj e v := by
  unfold graphNodeProj
  rw [graphNode_vecDot_smul_left]
  module

private theorem graphNodeProj_sub (e v w : Vec d) :
    graphNodeProj e (v - w) = graphNodeProj e v - graphNodeProj e w := by
  rw [sub_eq_add_neg, graphNodeProj_add, ← neg_one_smul ℝ w, graphNodeProj_smul, neg_one_smul,
    ← sub_eq_add_neg]

private theorem graphNode_vecDot_self_of_unit {e : Vec d} (he : vecEuclideanNorm e = 1) :
    vecDot e e = 1 := by
  have h := vecEuclideanNorm_sq e
  rw [he, one_pow] at h
  exact h.symm

private theorem graphNodeProj_self {e : Vec d} (he : vecEuclideanNorm e = 1) :
    graphNodeProj e e = 0 := by
  unfold graphNodeProj
  rw [graphNode_vecDot_self_of_unit he, one_smul, sub_self]

private theorem graphNodeProj_norm_le {e : Vec d} (he : vecEuclideanNorm e = 1) (v : Vec d) :
    vecEuclideanNorm (graphNodeProj e v) ≤ vecEuclideanNorm v := by
  have hee := graphNode_vecDot_self_of_unit he
  have hsq : vecEuclideanNorm (graphNodeProj e v) ^ 2 =
      vecEuclideanNorm v ^ 2 - vecDot v e ^ 2 := by
    rw [vecEuclideanNorm_sq, vecEuclideanNorm_sq]
    unfold graphNodeProj
    set t := vecDot v e with ht
    change (v - t • e) ⬝ᵥ (v - t • e) = v ⬝ᵥ v - t ^ 2
    have h1 : v ⬝ᵥ e = t := rfl
    have h2 : e ⬝ᵥ v = t := by rw [dotProduct_comm]; rfl
    have h3 : e ⬝ᵥ e = 1 := hee
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h1, h2, h3]
    ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (vecEuclideanNorm_nonneg v) ?_
  rw [hsq]
  exact sub_le_self _ (sq_nonneg _)

private theorem graphNode_abs_vecDot_unit_le {e : Vec d} (he : vecEuclideanNorm e = 1)
    (v : Vec d) : |vecDot v e| ≤ vecEuclideanNorm v := by
  have h := abs_vecDot_le_vecEuclideanNorm_mul v e
  rwa [he, mul_one] at h

/-- Near every point `y` of the closure of an open set `D` with Lipschitz boundary there are a
radius `ρ` and a nonempty open set `B ⊆ D` such that every segment from a point of
`D ∩ B_ρ(y)` to a point of `B` lies in `D`. -/
theorem graphNode_lipschitz_segment_patch {D : Set (Vec d)} (hD : IsOpen D)
    (hL : HasLipschitzBoundary D) {y : Vec d} (hy : y ∈ closure D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : Set (Vec d), IsOpen B ∧ B.Nonempty ∧ B ⊆ D ∧
      ∀ x ∈ D ∩ eBall y ρ, ∀ b ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x + s • b ∈ D := by
  by_cases hyD : y ∈ D
  · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hD y hyD
    have hball : eBall y δ ⊆ D := fun z hz => hsub (by
      have hz' : vecEuclideanNorm (z - y) < δ := hz
      exact Metric.mem_ball.mpr (by
        rw [dist_eq_norm]
        exact (norm_le_vecEuclideanNorm _).trans_lt hz'))
    refine ⟨δ, hδ, eBall y δ, graphNode_isOpen_eBall _ _,
      ⟨y, graphNode_mem_eBall_self y hδ⟩, hball, fun x hx b hb s hs => ?_⟩
    exact hball (graphNode_segment_mem_eBall hx.2 hb hs.1 hs.2)
  have hfront : y ∈ frontier D := by
    rw [frontier, hD.interior_eq]
    exact ⟨hy, hyD⟩
  obtain ⟨e, he, r, hr, M₀, φ, hφ, hchart⟩ := hL y hfront
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hLip : ∀ a b, |φ a - φ b| ≤ M * vecEuclideanNorm (a - b) := fun a b =>
    (hφ a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))
  have hchart' : ∀ x ∈ eBall y r, (x ∈ D ↔ vecDot x e < φ (graphNodeProj e x)) := hchart
  -- the boundary point lies on the graph from above
  have hyφ : vecDot y e ≤ φ (graphNodeProj e y) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hM1 : 0 < M + 1 := by linarith only [hM0]
    obtain ⟨x, hxD, hxy⟩ := Metric.mem_closure_iff.mp hy
      (min (r / (d + 1)) (ε / ((M + 1) * (d + 1)))) (lt_min (by positivity) (by positivity))
    -- compare the Euclidean norm with the sup norm
    have hsup : vecEuclideanNorm (x - y) ≤ (d + 1) * dist y x := by
      have h1 : vecEuclideanNorm (x - y) ≤ ∑ i, |(x - y) i| := by
        refine le_of_pow_le_pow_left₀ two_ne_zero
          (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
        rw [vecEuclideanNorm_sq]
        have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i => |(x - y) i|) fun i _ => abs_nonneg _
        have he' : vecNormSq (x - y) = ∑ i, |(x - y) i| ^ 2 := by
          change ∑ i, (x - y) i * (x - y) i = _
          exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
        rw [he']
        exact h
      have h2 : ∑ i, |(x - y) i| ≤ ∑ _i : Fin d, dist y x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (x - y) i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact (h1.trans h2).trans
        (mul_le_mul_of_nonneg_right (by linarith only) dist_nonneg)
    have hdpos : (0 : ℝ) < d + 1 := by positivity
    have hr' : vecEuclideanNorm (x - y) < r := by
      refine hsup.trans_lt ?_
      have h := mul_lt_mul_of_pos_left (hxy.trans_le (min_le_left _ _)) hdpos
      rwa [mul_div_cancel₀ _ hdpos.ne'] at h
    have hε' : (M + 1) * vecEuclideanNorm (x - y) ≤ ε := by
      have h := mul_lt_mul_of_pos_left (hxy.trans_le (min_le_right _ _)) hdpos
      have h' : (d + 1 : ℝ) * (ε / ((M + 1) * (d + 1))) = ε / (M + 1) := by
        field_simp
      rw [h'] at h
      have h2 := (hsup.trans h.le)
      rw [le_div_iff₀ hM1] at h2
      rwa [mul_comm]
    have hxe := (hchart' x hr').mp hxD
    have h1 := (le_abs_self _).trans (hLip (graphNodeProj e x) (graphNodeProj e y))
    rw [← graphNodeProj_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left (graphNodeProj_norm_le he (x - y)) hM0
    have h3 := (neg_le_abs _).trans (graphNode_abs_vecDot_unit_le he (x - y))
    have h4 : vecDot (x - y) e = vecDot x e - vecDot y e := graphNode_vecDot_sub_left x y e
    linarith only [hxe, h1, h2, h3, h4, hε']
  -- the patch and the target ball
  have h3M : 0 < 3 * M + 1 := by linarith only [hM0]
  set t : ℝ := r / 4 with ht
  set δ : ℝ := t / (3 * M + 1) with hδdef
  have ht0 : 0 < t := by positivity
  have hδ : 0 < δ := div_pos ht0 h3M
  have hδt : δ * (3 * M + 1) = t := div_mul_cancel₀ _ h3M.ne'
  have hδle : δ ≤ t := by
    rw [hδdef]
    exact div_le_self ht0.le (by linarith only [hM0])
  set z₀ : Vec d := y - t • e with hz₀
  have hBr : eBall z₀ δ ⊆ eBall y r := by
    intro b hb
    have hb' : vecEuclideanNorm (b - z₀) < δ := hb
    change vecEuclideanNorm (b - y) < r
    have he' : b - y = (b - z₀) + (-t) • e := by rw [hz₀]; module
    rw [he']
    refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
    rw [vecEuclideanNorm_smul, abs_neg, abs_of_pos ht0, he, mul_one]
    linarith only [hb', hδle, ht, hr]
  have hxr : eBall y δ ⊆ eBall y r := fun x hx => by
    have hx' : vecEuclideanNorm (x - y) < δ := hx
    change vecEuclideanNorm (x - y) < r
    linarith only [hx', hδle, ht, hr]
  -- the key inequality: the target ball lies below the cone under every patch point
  have hbelow : ∀ x ∈ eBall y δ, ∀ b ∈ eBall z₀ δ,
      vecDot b e < φ (graphNodeProj e x) -
        M * vecEuclideanNorm (graphNodeProj e b - graphNodeProj e x) := by
    intro x hx b hb
    have hx' : vecEuclideanNorm (x - y) < δ := hx
    have hb' : vecEuclideanNorm (b - z₀) < δ := hb
    have hbe : vecDot b e < vecDot y e - t + δ := by
      have h1 := (le_abs_self _).trans (graphNode_abs_vecDot_unit_le he (b - z₀))
      have h2 : vecDot (b - z₀) e = vecDot b e - (vecDot y e - t) := by
        rw [graphNode_vecDot_sub_left, hz₀, graphNode_vecDot_sub_left,
          graphNode_vecDot_smul_left, graphNode_vecDot_self_of_unit he, mul_one]
      linarith only [h1, h2, hb']
    have hφx : φ (graphNodeProj e y) - M * δ ≤ φ (graphNodeProj e x) := by
      have h1 := (le_abs_self _).trans (hLip (graphNodeProj e y) (graphNodeProj e x))
      rw [← graphNodeProj_sub] at h1
      have h3 : vecEuclideanNorm (graphNodeProj e (y - x)) ≤ δ := by
        refine (graphNodeProj_norm_le he (y - x)).trans ?_
        rw [vecEuclideanNorm_sub_comm]
        exact hx'.le
      have h2 := mul_le_mul_of_nonneg_left h3 hM0
      linarith only [h1, h2]
    have hPb : vecEuclideanNorm (graphNodeProj e b - graphNodeProj e x) ≤ 2 * δ := by
      have heq : graphNodeProj e b - graphNodeProj e x =
          graphNodeProj e (b - z₀) - graphNodeProj e (x - y) := by
        rw [graphNodeProj_sub e b z₀, graphNodeProj_sub e x y, hz₀,
          graphNodeProj_sub e y (t • e), graphNodeProj_smul, graphNodeProj_self he, smul_zero,
          sub_zero]
        module
      rw [heq, sub_eq_add_neg]
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      rw [vecEuclideanNorm_neg]
      have h1 := (graphNodeProj_norm_le he (b - z₀)).trans hb'.le
      have h2 := (graphNodeProj_norm_le he (x - y)).trans hx'.le
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_left hPb hM0
    linarith only [hbe, hyφ, hφx, h1, hδt]
  have hBD : eBall z₀ δ ⊆ D := by
    intro b hb
    refine (hchart' b (hBr hb)).mpr ?_
    have h := hbelow y (graphNode_mem_eBall_self y hδ) b hb
    have h1 := (le_abs_self _).trans (hLip (graphNodeProj e y) (graphNodeProj e b))
    rw [vecEuclideanNorm_sub_comm] at h1
    linarith only [h, h1]
  refine ⟨δ, hδ, eBall z₀ δ, graphNode_isOpen_eBall _ _,
    ⟨z₀, graphNode_mem_eBall_self z₀ hδ⟩, hBD, fun x hx b hb s hs => ?_⟩
  have hzr := graphNode_segment_mem_eBall (hxr hx.2) (hBr hb) hs.1 hs.2
  refine (hchart' _ hzr).mpr ?_
  rcases hs.2.eq_or_lt with h1 | h1
  · subst h1
    rw [sub_self, zero_smul, zero_add, one_smul]
    exact (hchart' b (hBr hb)).mp (hBD hb)
  have hxe := (hchart' x (hxr hx.2)).mp hx.1
  have hbe := hbelow x hx.2 b hb
  have hPz : graphNodeProj e ((1 - s) • x + s • b) - graphNodeProj e x =
      s • (graphNodeProj e b - graphNodeProj e x) := by
    rw [graphNodeProj_add, graphNodeProj_smul, graphNodeProj_smul]
    module
  have hφz := (le_abs_self _).trans
    (hLip (graphNodeProj e x) (graphNodeProj e ((1 - s) • x + s • b)))
  rw [vecEuclideanNorm_sub_comm, hPz, vecEuclideanNorm_smul, abs_of_nonneg hs.1] at hφz
  have hze : vecDot ((1 - s) • x + s • b) e = (1 - s) * vecDot x e + s * vecDot b e := by
    rw [graphNode_vecDot_add_left, graphNode_vecDot_smul_left, graphNode_vecDot_smul_left]
  have h2 := mul_lt_mul_of_pos_left hxe (sub_pos.mpr h1)
  have h3 := mul_le_mul_of_nonneg_left hbe.le hs.1
  nlinarith only [hze, h2, h3, hφz]

/-- **Poincaré–Wirtinger** on a bounded connected open set with Lipschitz boundary. -/
theorem graphNode_lipschitz_poincare {D : Set (Vec d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hconn : IsPreconnected D) (hne : D.Nonempty)
    (hL : HasLipschitzBoundary D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function D,
      (∫ x in D, (u x - integralAverage D u) ^ 2) ≤ C * ∫ x in D, vecNormSq (u.grad x) := by
  classical
  have hK : IsCompact (closure D) := hDb.isCompact_closure
  have hpatch : ∀ y ∈ closure D, ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : Set (Vec d), IsOpen B ∧ B.Nonempty ∧
      B ⊆ D ∧ ∀ x ∈ D ∩ eBall y ρ, ∀ b ∈ B, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • x + s • b ∈ D := fun y hy => graphNode_lipschitz_segment_patch hD hL hy
  choose! ρ hρ B hBopen hBne hBD hseg using hpatch
  obtain ⟨T, hT, hcover⟩ := hK.elim_nhds_subcover (fun y => eBall y (ρ y)) fun y hy =>
    (graphNode_isOpen_eBall _ _).mem_nhds (graphNode_mem_eBall_self y (hρ y hy))
  have hnorm : BddAbove ((fun p : Vec d × Vec d => vecEuclideanNorm (p.2 - p.1)) ''
      closure D ×ˢ closure D) :=
    (hK.prod hK).bddAbove_image
      (continuous_vecEuclideanNorm.comp (continuous_snd.sub continuous_fst)).continuousOn
  obtain ⟨Dm, hDm⟩ := hnorm
  obtain ⟨C, hC, h⟩ := Foundations.Poincare.exists_poincare_sq_of_segment_cover hD hconn
    (hD.measure_pos volume hne) hDb.measure_lt_top (ι := ↥T)
    (fun y => D ∩ eBall y.1 (ρ y.1)) (fun y => B y.1)
    (by
      refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (subset_closure hx))
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hx, hxy⟩)
    (fun y => hD.inter (graphNode_isOpen_eBall _ _))
    (fun y => by
      have hy := hT y.1 y.2
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.mp hy _ (graphNode_isOpen_eBall y.1 (ρ y.1))
        (graphNode_mem_eBall_self _ (hρ _ hy))
      exact ⟨x, hx2, hx1⟩)
    (fun y => (hBopen _ (hT y.1 y.2)).measurableSet)
    (fun y => (hBopen _ (hT y.1 y.2)).measure_pos volume (hBne _ (hT y.1 y.2)))
    (fun y => hBD _ (hT y.1 y.2))
    (fun y x hx b hb s hs => hseg _ (hT y.1 y.2) x hx b hb s hs)
    (D := Dm) (fun x hx y hy => hDm ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩)
  exact ⟨C, hC, h⟩

/-- The fields in `L²(U)^d` which are gradients of `H¹(U)` functions. -/
def graphNodeGradientRange (U : Set (Vec d)) : Submodule ℝ (Fin d → ScalarL2 U) where
  carrier := {G | ∃ w : H1Function U,
    ∀ i, (G i : Vec d → ℝ) =ᵐ[volume.restrict U] fun x => w.grad x i}
  zero_mem' := by
    refine ⟨(0 : ℝ) • (⟨0, 0, MemLp.zero, fun _ => MemLp.zero, fun i φ _ _ _ => by simp⟩ :
      H1Function U), fun i => ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx
    rw [H1Function.smul_grad]
    simp only [Pi.zero_apply, zero_smul]
    exact hx
  add_mem' := by
    rintro G H ⟨w, hw⟩ ⟨v, hv⟩
    refine ⟨w + v, fun i => ?_⟩
    filter_upwards [Lp.coeFn_add (G i) (H i), hw i, hv i] with x h1 h2 h3
    rw [H1Function.add_grad]
    simp only [Pi.add_apply, h1, h2, h3]
  smul_mem' := by
    rintro a G ⟨w, hw⟩
    refine ⟨a • w, fun i => ?_⟩
    filter_upwards [Lp.coeFn_smul a (G i), hw i] with x h1 h2
    rw [H1Function.smul_grad]
    simp only [Pi.smul_apply, h1, h2]

theorem graphNode_mem_gradientRange {U : Set (Vec d)} {G : Fin d → ScalarL2 U} :
    G ∈ graphNodeGradientRange U ↔ ∃ w : H1Function U,
      ∀ i, (G i : Vec d → ℝ) =ᵐ[volume.restrict U] fun x => w.grad x i :=
  Iff.rfl

private theorem graphNode_integral_mul_eq_inner {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **`∇H¹(U)` is closed in `L²(U)^d`** for a bounded connected Lipschitz domain `U`. -/
theorem graphNode_isClosed_gradientRange {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hL : HasLipschitzBoundary U) :
    IsClosed (graphNodeGradientRange U : Set (Fin d → ScalarL2 U)) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volumeOn U) := this
  obtain ⟨C, hC, hP⟩ := graphNode_lipschitz_poincare hU hUb hconn hne hL
  have hUpos : 0 < volume U := hU.measure_pos volume hne
  refine isSeqClosed_iff_isClosed.mp fun G Glim hG hlim => ?_
  choose w hw using fun n => graphNode_mem_gradientRange.mp (hG n)
  let v (n : ℕ) : H1Function U := (w n).subAverage
  have hvgrad (n : ℕ) : (v n).grad = (w n).grad := funext (H1Function.grad_subAverage (w n))
  have hvint (n : ℕ) : Integrable (v n).toFun (volume.restrict U) :=
    (v n).memL2.integrable one_le_two
  have hvmean (n : ℕ) : ∫ x in U, (v n) x = 0 :=
    (w n).meanZeroOn_subAverage hUpos hUb.measure_lt_top
  have hvLp (n : ℕ) : MemLp (v n).toFun 2 (volume.restrict U) := (v n).memL2
  let F (n : ℕ) : ScalarL2 U := (hvLp n).toLp _
  have hdist (n m : ℕ) : ‖F n - F m‖ ^ 2 ≤ C * ∑ i, ‖G n i - G m i‖ ^ 2 := by
    let z : H1Function U := v n - v m
    have hz : MemLp (fun x => (v n) x - (v m) x) 2 (volume.restrict U) :=
      (hvLp n).sub (hvLp m)
    have hzfun : z.toFun = fun x => (v n) x - (v m) x := by
      funext x
      rw [show z.toFun = (v n - v m).toFun from rfl, H1Function.sub_toFun]
    have hzmean : integralAverage U z = 0 := by
      unfold integralAverage
      rw [show (∫ x in U, z x) = 0 by
        rw [show (fun x => z x) = fun x => (v n) x - (v m) x from hzfun,
          integral_sub (hvint n) (hvint m), hvmean, hvmean, sub_zero], mul_zero]
    have h := hP z
    simp only [hzmean, sub_zero] at h
    have hF : F n - F m = hz.toLp _ := ((hvLp n).toLp_sub (hvLp m)).symm
    have hL2 : ‖F n - F m‖ ^ 2 = ∫ x in U, z x ^ 2 := by
      rw [hF, norm_toLp_sq]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        change ((v n) x - (v m) x) ^ 2 = z.toFun x ^ 2
        rw [hzfun])
    have hgrad : (∫ x in U, vecNormSq (z.grad x)) = ∑ i, ‖G n i - G m i‖ ^ 2 := by
      have hzi (i : Fin d) : MemLp (fun x => z.grad x i) 2 (volume.restrict U) :=
        z.gradMemL2 i
      have hsum : (fun x => vecNormSq (z.grad x)) = fun x => ∑ i, z.grad x i ^ 2 := by
        funext x
        change ∑ i, z.grad x i * z.grad x i = _
        exact Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [hsum, integral_finsetSum _ fun i _ => (hzi i).integrable_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← norm_toLp_sq (hzi i)]
      congr 2
      refine Lp.ext ?_
      filter_upwards [(hzi i).coeFn_toLp, Lp.coeFn_sub (G n i) (G m i), hw n i, hw m i]
        with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]
      change (v n - v m).grad x i = _
      rw [H1Function.sub_grad]
      dsimp only
      rw [Pi.sub_apply, hvgrad, hvgrad]
    rw [hL2, ← hgrad]
    exact h
  have hGi (i : Fin d) : Tendsto (fun n => G n i) atTop (𝓝 (Glim i)) :=
    (tendsto_pi_nhds.mp hlim) i
  have hcauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hpos : 0 < ε ^ 2 / ((C + 1) * (d + 1)) := by positivity
    have hGc : ∀ i : Fin d, ∀ᶠ N in atTop, ∀ n ≥ N, ∀ m ≥ N,
        ‖G n i - G m i‖ ^ 2 < ε ^ 2 / ((C + 1) * (d + 1)) := by
      intro i
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hGi i).cauchySeq
        (Real.sqrt (ε ^ 2 / ((C + 1) * (d + 1)))) (Real.sqrt_pos.mpr hpos)
      filter_upwards [eventually_ge_atTop N] with M hM n hn m hm
      have h := hN n (hM.trans hn) m (hM.trans hm)
      rw [dist_eq_norm] at h
      exact (Real.lt_sqrt (norm_nonneg _)).mp h
    obtain ⟨N, hN⟩ := (eventually_all.mpr hGc).exists
    refine ⟨N, fun n hn m hm => ?_⟩
    have hsum : ∑ i, ‖G n i - G m i‖ ^ 2 ≤ d * (ε ^ 2 / ((C + 1) * (d + 1))) := by
      refine (Finset.sum_le_sum fun i _ => (hN i n hn m hm).le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : C * (d * (ε ^ 2 / ((C + 1) * (d + 1)))) < ε ^ 2 := by
      have he : C * (d * (ε ^ 2 / ((C + 1) * (d + 1)))) =
          (C / (C + 1)) * ((d : ℝ) / (d + 1)) * ε ^ 2 := by
        field_simp
      have h1 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
      have h2 : (d : ℝ) / (d + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith only)
      have h3 : (C / (C + 1)) * ((d : ℝ) / (d + 1)) < 1 :=
        (mul_le_of_le_one_left (by positivity) h1).trans_lt h2
      rw [he]
      exact mul_lt_of_lt_one_left (pow_pos hε 2) h3
    have h := ((hdist n m).trans (mul_le_mul_of_nonneg_left hsum hC)).trans_lt hlt
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfLp : MemLp (f : Vec d → ℝ) 2 (volume.restrict U) := Lp.memLp f
  have hGLp (i : Fin d) : MemLp (Glim i : Vec d → ℝ) 2 (volume.restrict U) := Lp.memLp (Glim i)
  have hweak : HasWeakGradientOn U (f : Vec d → ℝ)
      (fun x i => (Glim i : Vec d → ℝ) x) := by
    intro i
    refine hasWeakPartialDerivOn_iff_forall_testFunction.mpr fun φ => ?_
    have hφ : MemLp φ.toFun 2 (volume.restrict U) :=
      (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict U
    have hφ' : MemLp (φ.partialDeriv i) 2 (volume.restrict U) :=
      (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
          (φ.hasCompactSupport.fderiv_apply ℝ _)).restrict U
    have hn (n : ℕ) : inner ℝ (F n) (hφ'.toLp _) = -inner ℝ (G n i) (hφ.toLp _) := by
      have h := hasWeakPartialDerivOn_iff_forall_testFunction.mp ((v n).hasWeakGradient i) φ
      have hvi : MemLp (fun x => (v n).grad x i) 2 (volume.restrict U) := (v n).gradMemL2 i
      rw [graphNode_integral_mul_eq_inner (hvLp n) hφ',
        graphNode_integral_mul_eq_inner hvi hφ] at h
      have he : hvi.toLp _ = G n i := by
        refine Lp.ext ?_
        filter_upwards [hvi.coeFn_toLp, hw n i] with x h1 h2
        rw [h1, h2, hvgrad]
      rwa [he] at h
    have h1 : Tendsto (fun n => inner ℝ (F n) (hφ'.toLp _)) atTop
        (𝓝 (inner ℝ f (hφ'.toLp _))) := hf.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => -inner ℝ (G n i) (hφ.toLp _)) atTop
        (𝓝 (-inner ℝ (Glim i) (hφ.toLp _))) := ((hGi i).inner tendsto_const_nhds).neg
    have h := tendsto_nhds_unique (h1.congr hn) h2
    rw [graphNode_integral_mul_eq_inner hfLp hφ', graphNode_integral_mul_eq_inner (hGLp i) hφ,
      Lp.toLp_coeFn, Lp.toLp_coeFn]
    exact h
  exact graphNode_mem_gradientRange.mpr
    ⟨⟨f, fun x i => (Glim i : Vec d → ℝ) x, hfLp, hGLp, hweak⟩,
      fun _ => Filter.EventuallyEq.rfl⟩

end IsotropicDrift.GraphNodes

end

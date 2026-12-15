/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Cover
public import IsotropicDrift.Foundations.Neumann.StableCap

/-!
# Quantitative Poincaré stability for crescent templates

For the normalized domains in Section 4 of an earlier version, local star
cores and the overlap graph can be chosen on the reference shell and kept
fixed when the quadratic defining functions are perturbed.
-/

public section

open MeasureTheory PDE Set Metric Filter Topology Relation

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {ι α : Type*} [Finite ι] [TopologicalSpace α]

omit [Finite ι] in
private theorem eventually_subset_open_of_closed_faces
    {g : α → ι → Vec d → ℝ} {a₀ : α} {L W : Set (Vec d)}
    (hg : ∀ i, Continuous fun z : α × Vec d => g z.1 i z.2)
    (hL : IsCompact L) (hW : IsOpen W)
    (hcover : ∀ y ∈ L, (∀ i, 0 ≤ g a₀ i y) → y ∈ W) :
    ∀ᶠ a in 𝓝 a₀, ∀ y ∈ L, (∀ i, 0 ≤ g a i y) → y ∈ W := by
  apply hL.eventually_forall_of_forall_eventually
  intro x hx
  by_cases hxW : x ∈ W
  · exact (continuous_snd.continuousAt.eventually (hW.eventually_mem hxW)).mono
      fun _ hz _ => hz
  · obtain ⟨i, hi⟩ : ∃ i, g a₀ i x < 0 := by
      by_contra! h
      exact hxW (hcover x hx h)
    exact ((hg i).continuousAt.eventually (eventually_lt_nhds hi)).mono
      fun _ hz hn => (hz.not_ge (hn i)).elim

private theorem exists_stable_overlap {g : α → ι → Vec d → ℝ} {a₀ : α} {V W : Set (Vec d)}
    (hg : ∀ i, Continuous fun z : α × Vec d => g z.1 i z.2)
    (hV : IsOpen V) (hW : IsOpen W)
    (h : ({x | ∀ i, 0 < g a₀ i x} ∩ V ∩ W).Nonempty) :
    ∃ O : Set (Vec d), IsOpen O ∧ O.Nonempty ∧ O ⊆ V ∩ W ∧
      ∀ᶠ a in 𝓝 a₀, ∀ x ∈ O, ∀ i, 0 < g a i x := by
  obtain ⟨x, ⟨hx, hxV⟩, hxW⟩ := h
  have he : ∀ᶠ z : α × Vec d in 𝓝 (a₀, x), ∀ i, 0 < g z.1 i z.2 :=
    eventually_all.2 fun i => (hg i).continuousAt.eventually (eventually_gt_nhds (hx i))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at he
  obtain ⟨A, hA, B, hB, hab⟩ := he
  obtain ⟨O, hOB, hOo, hxO⟩ := _root_.mem_nhds_iff.mp (show {y | B y} ∈ 𝓝 x from hB)
  refine ⟨O ∩ (V ∩ W), hOo.inter (hV.inter hW), ⟨x, hxO, hxV, hxW⟩,
    inter_subset_right, ?_⟩
  exact hA.mono fun a ha y hy i => hab ha (hOB hy.1) i

/-- The smooth energy estimates for a transverse reference domain are uniform
under small perturbations of its defining functions with a common quadratic
segment-defect bound. -/
theorem exists_eventually_smooth_poincare_of_quadratic_faces
    (g : α → ι → Vec d → ℝ) (a₀ : α) {L : Set (Vec d)} (hL : IsCompact L)
    {D K : ℝ} (hD : HasEuclideanDiameterLE L D) (hK : 0 ≤ K)
    (hg : ∀ i, Continuous fun z : α × Vec d => g z.1 i z.2)
    (hg' : ∀ i, Differentiable ℝ (g a₀ i))
    (hsub : ∀ᶠ a in 𝓝 a₀, {x | ∀ i, 0 < g a i x} ⊆ L)
    (hdefect : ∀ᶠ a in 𝓝 a₀, ∀ i v w, ∀ t ∈ Icc (0 : ℝ) 1,
      t * g a i v + (1 - t) * g a i w - K * t * (1 - t) * dist v w ^ 2 ≤
        g a i (segmentBlend v t w))
    (hclosed : {x | ∀ i, 0 ≤ g a₀ i x} = closure {x | ∀ i, 0 < g a₀ i x})
    (hne : {x | ∀ i, 0 < g a₀ i x}.Nonempty)
    (hconn : IsPreconnected {x | ∀ i, 0 < g a₀ i x})
    (hdir : ∀ x, (∀ i, 0 ≤ g a₀ i x) → ∃ e : Vec d,
      ∀ i, g a₀ i x = 0 → 0 < fderiv ℝ (g a₀ i) x e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀,
      ∀ u : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
        ∫ x in {y | ∀ i, 0 < g a i y}, (u x - integralAverage {y | ∀ i, 0 < g a i y} u) ^ 2 ≤
          C * ∫ x in {y | ∀ i, 0 < g a i y}, vecNormSq (classicalGradient u x) := by
  classical
  let U (a : α) : Set (Vec d) := {x | ∀ i, 0 < g a i x}
  have hUo (a : α) : IsOpen (U a) := by
    rw [show U a = ⋂ i, {x | 0 < g a i x} by ext x; simp only [U, mem_iInter, mem_ofPred_eq]]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((hg i).comp (continuous_const.prodMk continuous_id))
  have hUc : IsCompact (closure (U a₀)) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal hsub.self_of_nhds hL.isClosed)
  let S := closure (U a₀)
  have hcore (x : S) : ∃ r : ℝ, 0 < r ∧ ∃ B : Set (Vec d), IsOpen B ∧ B.Nonempty ∧
      B ⊆ ball x.1 r ∧ ∀ᶠ a in 𝓝 a₀, ∀ y ∈ B, ∀ i, K * (2 * r) ^ 2 < g a i y := by
    have hx : ∀ i, 0 ≤ g a₀ i x.1 := show x.1 ∈ {y | ∀ i, 0 ≤ g a₀ i y} from hclosed ▸ x.2
    obtain ⟨e, he⟩ := hdir x.1 hx
    exact exists_stable_cap_core (a₀ := a₀) (x := x.1) (K := K) hg
      (fun i => hg' i x.1) hx he
  choose r hr B hBo hBn hBV hBmargin using hcore
  obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun x : S => ball x.1 (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  let W (j : s) := ball j.1.1 (r j.1)
  let V (a : α) (j : s) := U a ∩ W j
  have hW (j : s) : IsOpen (W j) := isOpen_ball
  have hVo (a : α) (j : s) : IsOpen (V a j) := (hUo a).inter (hW j)
  have hcov₀ : closure (U a₀) ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨j, hjs, hj⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨j, hjs⟩, hj⟩
  have hcov := eventually_subset_open_of_closed_faces hg hL (isOpen_iUnion hW)
    (fun x _ hx => hcov₀ (hclosed ▸ (show x ∈ {y | ∀ i, 0 ≤ g a₀ i y} from hx)))
  have hUnion : ∀ᶠ a in 𝓝 a₀, (⋃ j, V a j) = U a := by
    filter_upwards [hsub, hcov] with a ha hac
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hj.1
    · intro hx
      have hw := hac x (ha hx) (fun i => (hx i).le)
      obtain ⟨j, hj⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨j, hx, hj⟩
  have hmargin : ∀ᶠ a in 𝓝 a₀, ∀ (j : s) y, y ∈ B j.1 →
      ∀ i, K * (2 * r j.1) ^ 2 < g a i y :=
    eventually_all.2 fun j => hBmargin j.1
  have hBV' {a : α} (ha : ∀ (j : s) y, y ∈ B j.1 → ∀ i, K * (2 * r j.1) ^ 2 < g a i y)
      (j : s) : B j.1 ⊆ V a j :=
    fun y hy => ⟨fun i => (mul_nonneg hK (sq_nonneg _)).trans_lt (ha j y hy i), hBV j.1 hy⟩
  have hnon (j : s) : (V a₀ j).Nonempty :=
    (hBn j.1).mono (hBV' hmargin.self_of_nhds j)
  obtain ⟨x, hx⟩ := hne
  have hxU : x ∈ U a₀ := hx
  have hxV : x ∈ ⋃ j, V a₀ j := hUnion.self_of_nhds.symm ▸ hxU
  obtain ⟨root, _⟩ := mem_iUnion.1 hxV
  let edge (i j : s) := (V a₀ i ∩ V a₀ j).Nonempty
  have hpath (j : s) : TransGen edge j root := by
    have hc : IsPreconnected (⋃ j, V a₀ j) := hUnion.self_of_nhds.symm ▸ hconn
    exact hc.transGen_of_iUnion (hVo a₀) j root (hnon j) (hnon root)
  have hO (i j : s) (hij : edge i j) :
      ∃ O : Set (Vec d), IsOpen O ∧ O.Nonempty ∧ O ⊆ W i ∩ W j ∧
        ∀ᶠ a in 𝓝 a₀, ∀ x ∈ O, ∀ k, 0 < g a k x := by
    refine exists_stable_overlap hg (hW i) (hW j) ?_
    obtain ⟨y, hy, hz⟩ := hij
    exact ⟨y, ⟨hy.1, hy.2⟩, hz.2⟩
  choose O hOo hOn hOW hOmargin using hO
  let O' (i j : s) := if hij : edge i j then O i j hij else ∅
  have hover : ∀ᶠ a in 𝓝 a₀, ∀ i j, edge i j → O' i j ⊆ V a i ∩ V a j := by
    apply eventually_all.2
    intro i
    apply eventually_all.2
    intro j
    by_cases hij : edge i j
    · filter_upwards [hOmargin i j hij] with a ha h y hy
      rw [show O' i j = O i j hij by simp [O', hij]] at hy
      exact ⟨⟨ha y hy, (hOW i j hij hy).1⟩, ha y hy, (hOW i j hij hy).2⟩
    · exact Eventually.of_forall fun _ h => (hij h).elim
  let Good := {a | U a ⊆ L ∧ (⋃ j, V a j) = U a ∧
    (∀ i j, edge i j → O' i j ⊆ V a i ∩ V a j) ∧
    (∀ (j : s) y, y ∈ B j.1 → ∀ i, K * (2 * r j.1) ^ 2 < g a i y) ∧
    ∀ i v w, ∀ t ∈ Icc (0 : ℝ) 1,
      t * g a i v + (1 - t) * g a i w - K * t * (1 - t) * dist v w ^ 2 ≤
        g a i (segmentBlend v t w)}
  have hgood : Good ∈ 𝓝 a₀ := hsub.and (hUnion.and (hover.and (hmargin.and hdefect)))
  obtain ⟨C, hC, hP⟩ := exists_smooth_poincare_of_uniform_finite_star_covers
    (α := Good) hL.isBounded hD (fun j : s => B j.1) (fun j => hBo j.1) (fun j => hBn j.1)
    root hpath O'
    (fun i j hij => by simpa [O', hij] using hOo i j hij)
    (fun i j hij => by simpa [O', hij] using hOn i j hij)
    (fun a => U a.1) (fun a => V a.1) (fun a => a.2.1) (fun a => a.2.2.1)
    (fun a => hVo a.1) (fun a => hBV' a.2.2.2.2.1) (fun a => a.2.2.2.1)
    (fun a j x hx y hy t ht => segmentBlend_mem_cap_of_quadratic_defect hK
      a.2.2.2.2.2 hx (hBV j.1 hy) (a.2.2.2.2.1 j y hy) ht)
  exact ⟨C, hC, (eventually_mem_set.mpr hgood).mono fun a ha => hP ⟨a, ha⟩⟩

end IsotropicDrift.Foundations.Neumann

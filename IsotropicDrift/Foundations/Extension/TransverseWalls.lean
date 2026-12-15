/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Domains
import PDEFoundation.Sobolev.Trace.Chart.AtlasLocal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Lipschitz
import PDEFoundation.Ambient.HilbertVec
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lipschitz charts for transverse smooth walls

Section 4 of an earlier version, in particular the graph construction at incident walls.
With a common inward axis in a local frame, the implicit profiles of the
active walls combine by maximum, yielding a Lipschitz chart at the corner.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE PDE.TraceLane MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

private theorem exists_local_increasing_profile {n : ℕ} {f : Vec n × ℝ → ℝ}
    {x : Vec n} {a : ℝ} (hf : ContDiff ℝ 1 f) (hzero : f (x, a) = 0)
    (hderiv : 0 < fderiv ℝ f (x, a) (0, 1)) :
    ∃ (g : Vec n → ℝ) (L : ℝ≥0), LipschitzWith L g ∧ g x = a ∧
      ∀ᶠ z in 𝓝 (x, a), 0 < f z ↔ g z.1 < z.2 := by
  let D := fderiv ℝ f (x, a) ∘L ContinuousLinearMap.inr ℝ (Vec n) ℝ
  let c := fderiv ℝ f (x, a) (0, 1)
  have hc : c ≠ 0 := hderiv.ne'
  have hD : D 1 = c := rfl
  have hinv : D.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      simp [hD, hc]
    · refine ContinuousLinearMap.ext_ring ?_
      simp [hD, hc]
  let hcd : ContDiffAt ℝ 1 f (x, a) := hf.contDiffAt
  let g₀ := hcd.implicitFunction one_ne_zero hinv
  have hga : g₀ x = a := hcd.implicitFunction_apply_self one_ne_zero hinv
  have hgc : ContDiffAt ℝ 1 g₀ x := hcd.contDiffAt_implicitFunction one_ne_zero hinv
  have hz : ∀ᶠ z in 𝓝 x, f (z, g₀ z) = 0 := by
    simpa only [hzero] using hcd.eventually_apply_implicitFunction one_ne_zero hinv
  obtain ⟨L, Q, hQ, hLip⟩ := hgc.exists_lipschitzOnWith
  obtain ⟨g, hgL, hg⟩ := hLip.extend_real
  have hgx : g x = a := (hg (mem_of_mem_nhds hQ)).symm.trans hga
  have hder : Continuous (fun z => fderiv ℝ f z (0, 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpos : {z : Vec n × ℝ | 0 < fderiv ℝ f z (0, 1)} ∈ 𝓝 (x, a) :=
    continuousAt_const.eventually_lt hder.continuousAt hderiv
  obtain ⟨U, hU, J, hJ, hUJ⟩ := mem_nhds_prod_iff.1 hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hJ
  have hU' : ∀ᶠ z : Vec n in 𝓝 x, z ∈ U ∧ z ∈ Q ∧ f (z, g₀ z) = 0 ∧
      g₀ z ∈ ball a r := by
    refine (show ∀ᶠ z in 𝓝 x, z ∈ U from hU).and
      ((show ∀ᶠ z in 𝓝 x, z ∈ Q from hQ).and (hz.and ?_))
    exact hgc.continuousAt (by rw [hga]; exact isOpen_ball.mem_nhds (mem_ball_self hr))
  refine ⟨g, L, hgL, hgx, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hU',
    continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with z hz₁ hz₂
  rcases hz₁ with ⟨hzU, hzQ, heq, hga'⟩
  have hmono : StrictMonoOn (fun t : ℝ => f (z.1, t)) (ball a r) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _) (hf.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn ?_
    intro t ht
    have hline : HasDerivAt (fun k : ℝ => (z.1, k)) (0, 1) t := by
      simpa only [id] using (hasDerivAt_const t z.1).prodMk (hasDerivAt_id t)
    change 0 < deriv (f ∘ Prod.mk z.1) t
    rw [(((hf.differentiable one_ne_zero (z.1, t)).hasFDerivAt).comp_hasDerivAt t hline).deriv]
    exact hUJ ⟨hzU, hball (interior_subset ht)⟩
  rw [← hg hzQ, ← heq]
  exact hmono.lt_iff_lt hga' hz₂

private theorem exists_max_profile {n : ℕ} {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (g : ι → Vec n → ℝ) (L : ι → ℝ≥0) (hL : ∀ i ∈ S, LipschitzWith (L i) (g i)) :
    ∃ (G : Vec n → ℝ) (K : ℝ≥0), LipschitzWith K G ∧
      ∀ z, (∀ i ∈ S, g i z ≤ G z) ∧ ∃ i ∈ S, G z = g i z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert i S hi ih =>
      by_cases hS' : S.Nonempty
      · obtain ⟨G, K, hK, hM⟩ := ih hS' (fun j hj => hL j (Finset.mem_insert_of_mem hj))
        refine ⟨fun z => max (g i z) (G z), L i ⊔ K,
          (hL i (Finset.mem_insert_self i S)).max hK, ?_⟩
        intro z
        constructor
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_max_left _ _
          · exact ((hM z).1 j hj).trans (le_max_right _ _)
        · by_cases hz : g i z ≤ G z
          · obtain ⟨j, hj, he⟩ := (hM z).2
            exact ⟨j, Finset.mem_insert_of_mem hj, (max_eq_right hz).trans he⟩
          · exact ⟨i, Finset.mem_insert_self i S, max_eq_left (le_of_not_ge hz)⟩
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS'] at hL ⊢
        refine ⟨g i, L i, hL i (Finset.mem_insert_self _ _), ?_⟩
        intro z
        exact ⟨fun j hj => by rw [Finset.mem_singleton.1 hj],
          ⟨i, Finset.mem_insert_self _ _, rfl⟩⟩

/-- A finite union of finite intersections of strict smooth inequalities has
Lipschitz charts wherever one axis points strictly inward through all active
walls in a local volume-preserving frame. -/
theorem hasLipschitzGraphBoundary_iUnion_constraints {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (f : ι → Vec (n + 1) → ℝ) (s : κ → Finset ι)
    (hf : ∀ k, ContDiff ℝ 1 (f k))
    (htrans : ∀ x ∈ frontier (⋃ j, {y | ∀ k ∈ s j, 0 < f k y}),
      ∃ (T : Vec (n + 1) ≃L[ℝ] Vec (n + 1)) (i : Fin (n + 1)),
        MeasurePreserving T volume volume ∧
          ∀ k, f k x = 0 → 0 < fderiv ℝ (f k) x (T (basisVec i))) :
    HasLipschitzGraphBoundary (⋃ j, {y | ∀ k ∈ s j, 0 < f k y}) := by
  classical
  let V : Set (Vec (n + 1)) := ⋃ j, {y | ∀ k ∈ s j, 0 < f k y}
  have hV : IsOpen V := by
    apply isOpen_iUnion
    intro j
    rw [show {y | ∀ k ∈ s j, 0 < f k y} = ⋂ k : s j, {y | 0 < f k.1 y} from by
      ext y
      simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hf k.1).continuous
  intro x hx
  obtain ⟨T, i, hT, hTi⟩ := htrans x hx
  let J : Finset κ := Finset.univ.filter fun j => ∀ k ∈ s j, 0 ≤ f k x
  have hJ : J.Nonempty := by
    have hxC : x ∈ closure V := frontier_subset_closure hx
    rw [show V = ⋃ j, {y | ∀ k ∈ s j, 0 < f k y} from rfl, closure_iUnion_of_finite] at hxC
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxC
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k hk => ?_⟩⟩
    exact closure_minimal (show {y | ∀ l ∈ s j, 0 < f l y} ⊆ {y | 0 ≤ f k y} from
      fun _ hy => (hy k hk).le) (isClosed_le continuous_const (hf k).continuous) hj
  let S (j : κ) : Finset ι := (s j).filter fun k => f k x = 0
  have hS (j : κ) (hj : j ∈ J) : (S j).Nonempty := by
    by_contra h
    have hxV : x ∈ V := by
      refine mem_iUnion.2 ⟨j, fun k hk => ?_⟩
      refine lt_of_le_of_ne ((Finset.mem_filter.mp hj).2 k hk) fun he => h ⟨k, ?_⟩
      exact Finset.mem_filter.2 ⟨hk, he.symm⟩
    exact (hV.frontier_eq ▸ hx).2 hxV
  let x' : Vec n := fun j => T.symm x (i.succAbove j)
  let a := T.symm x i
  let F k : Vec n × ℝ → ℝ := fun z => f k (T (atlasInsertCLM i z))
  have hbase : T (atlasInsertCLM i (x', a)) = x := by
    rw [atlasInsertCLM_base, ContinuousLinearEquiv.apply_symm_apply]
  have hF (k : ι) : ContDiff ℝ 1 (F k) :=
    (hf k).comp (T.toContinuousLinearMap.contDiff.comp (atlasInsertCLM i).contDiff)
  have hF0 (k : ι) : F k (x', a) = f k x := congrArg (f k) hbase
  have hFder (k : ι) :
      fderiv ℝ (F k) (x', a) (0, 1) = fderiv ℝ (f k) x (T (basisVec i)) := by
    let M := T.toContinuousLinearMap.comp (atlasInsertCLM i)
    have hd := ((hf k).differentiable one_ne_zero (T (atlasInsertCLM i (x', a)))).hasFDerivAt
      |>.comp (x', a) M.hasFDerivAt
    rw [hbase] at hd
    have he := congrArg (fun H : (Vec n × ℝ) →L[ℝ] ℝ => H (0, 1)) hd.fderiv
    change fderiv ℝ (F k) (x', a) (0, 1) =
      fderiv ℝ (f k) x (T (atlasInsertCLM i (0, 1))) at he
    rwa [atlasInsertCLM_one] at he
  have hprofile (k : ι) : ∃ (g : Vec n → ℝ) (L : ℝ≥0),
      LipschitzWith L g ∧ g x' = a ∧
        ∀ᶠ z in 𝓝 (x', a), 0 < F k z ↔
          (if f k x = 0 then g z.1 < z.2 else 0 < f k x) := by
    by_cases hk : f k x = 0
    · obtain ⟨g, L, hg, hga, hloc⟩ := exists_local_increasing_profile (hF k)
        ((hF0 k).trans hk) ((hFder k).symm ▸ hTi k hk)
      refine ⟨g, L, hg, hga, ?_⟩
      simpa only [hk, ite_true] using hloc
    · refine ⟨fun _ => a, 0, LipschitzWith.const _, rfl, ?_⟩
      by_cases hp : 0 < f k x
      · have hpos : 0 < F k (x', a) := (hF0 k).symm ▸ hp
        exact (continuousAt_const.eventually_lt (hF k).continuous.continuousAt hpos).mono
          fun z hz => by simp only [ite_eq_right hk, hp, iff_true]; exact hz
      · have hneg : F k (x', a) < 0 := (hF0 k).symm ▸ lt_of_le_of_ne (not_lt.mp hp) hk
        exact ((hF k).continuous.continuousAt.eventually_lt continuousAt_const hneg).mono
          fun z hz => by simp only [ite_eq_right hk, hp, iff_false]; exact not_lt_of_ge hz.le
  choose g L hg hga hloc using hprofile
  have hmax (j : J) := exists_max_profile (S j.1) (hS j.1 j.2) g L (fun k _ => hg k)
  choose P K hK hP using hmax
  obtain ⟨negG, K', hK', hmin⟩ := exists_max_profile (Finset.univ : Finset J)
    (by obtain ⟨j, hj⟩ := hJ; exact ⟨⟨j, hj⟩, Finset.mem_univ _⟩)
    (fun j z => -P j z) K (fun j _ => (hK j).neg)
  let G : Vec n → ℝ := fun z => -negG z
  have hGL : LipschitzWith K' G := hK'.neg
  have hG_le (z : Vec n) (j : J) : G z ≤ P j z := by
    exact (neg_le.mp ((hmin z).1 j (Finset.mem_univ _)))
  have hG_eq (z : Vec n) : ∃ j : J, G z = P j z := by
    obtain ⟨j, _, h⟩ := (hmin z).2
    exact ⟨j, by simp only [G, h, neg_neg]⟩
  have hGa : G x' = a := by
    obtain ⟨j, hj⟩ := hG_eq x'
    obtain ⟨k, _, hk⟩ := (hP j x').2
    exact hj.trans (hk.trans (hga k))
  have hside' : ∀ᶠ z in 𝓝 (x', a), (∃ j, ∀ k ∈ s j, 0 < F k z) ↔ G z.1 < z.2 := by
    filter_upwards [eventually_all.2 hloc] with z hz
    constructor
    · rintro ⟨j, hj⟩
      have hjJ : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k hk => by
        have he := (hz k).1 (hj k hk)
        by_cases h0 : f k x = 0
        · rw [h0]
        · rw [ite_eq_right h0] at he
          exact he.le⟩
      let j' : J := ⟨j, hjJ⟩
      obtain ⟨k, hk, he⟩ := (hP j' z.1).2
      obtain ⟨hks, hk0⟩ := Finset.mem_filter.mp hk
      have hglt := (hz k).1 (hj k hks)
      rw [ite_eq_left hk0] at hglt
      exact (hG_le z.1 j').trans_lt (he.symm ▸ hglt)
    · intro hpos
      obtain ⟨j, hj⟩ := hG_eq z.1
      refine ⟨j.1, fun k hk => (hz k).2 ?_⟩
      by_cases h0 : f k x = 0
      · rw [ite_eq_left h0]
        rw [hj] at hpos
        exact ((hP j z.1).1 k (Finset.mem_filter.2 ⟨hk, h0⟩)).trans_lt hpos
      · rw [ite_eq_right h0]
        exact lt_of_le_of_ne ((Finset.mem_filter.mp j.2).2 k hk) (Ne.symm h0)
  have hcont : Continuous (fun z : Vec n × ℝ => (z.1, G z.1 + z.2)) :=
    continuous_fst.prodMk ((hGL.continuous.comp continuous_fst).add continuous_snd)
  have hlocal : ∀ᶠ z in 𝓝 (x', (0 : ℝ)),
      (∃ j, ∀ k ∈ s j, 0 < F k (z.1, G z.1 + z.2)) ↔ 0 < z.2 := by
    have hcent : (x', G x' + 0) = (x', a) := by rw [add_zero, hGa]
    have ht : ∀ᶠ z : Vec n × ℝ in 𝓝 (x', (0 : ℝ)),
        (∃ j, ∀ k ∈ s j, 0 < F k (z.1, G z.1 + z.2)) ↔ G z.1 < G z.1 + z.2 := by
      have he := hcont.continuousAt (x := (x', (0 : ℝ)))
      have h' : ∀ᶠ z in 𝓝 ((fun w : Vec n × ℝ => (w.1, G w.1 + w.2)) (x', 0)),
          (∃ j, ∀ k ∈ s j, 0 < F k z) ↔ G z.1 < z.2 := by
        change ∀ᶠ z in 𝓝 (x', G x' + 0), (∃ j, ∀ k ∈ s j, 0 < F k z) ↔ G z.1 < z.2
        rwa [hcent]
      exact he.eventually h'
    exact ht.mono fun z hz => hz.trans (lt_add_iff_pos_right _)
  obtain ⟨U, hU, J, hJ, hUJ⟩ := mem_nhds_prod_iff.1 hlocal
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨b, hb, hbJ⟩ := Metric.mem_nhds_iff.1 hJ
  let Q := ball x' r
  have htest (z : Vec n) (hz : z ∈ Q) (t : ℝ) (ht : t ∈ Ioo (-b) b) :
      T (graphMap i G 1 (z, t)) ∈ V ↔ 0 < t := by
    have ht' : t ∈ ball (0 : ℝ) b := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have h := hUJ ((show (z, t) ∈ U ×ˢ J from ⟨hrU hz, hbJ ht'⟩))
    simpa only [V, mem_iUnion, mem_ofPred_eq, F, graphMap, atlasInsertCLM_apply, one_mul] using h
  let A : LipschitzGraphChart V :=
    { frame := T
      frame_measurePreserving := hT
      axis := i
      sign := 1
      sign_sq := by norm_num
      profile := G
      lip := K'
      profile_lipschitz := hGL
      base := Q
      base_open := isOpen_ball
      height := b
      height_pos := hb
      upper_side := by
        ext y
        constructor
        · rintro ⟨hy, ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩⟩
          exact ⟨(z, t), ⟨hz, (htest z hz t ht).mp hy, ht.2⟩, rfl⟩
        · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          have ht' : t ∈ Ioo (-b) b := ⟨by linarith [ht.1], ht.2⟩
          exact ⟨(htest z hz t ht').mpr ht.1, ⟨(z, t), ⟨hz, ht'⟩, rfl⟩⟩ }
  refine ⟨A, ⟨(x', 0), ⟨mem_ball_self hr, ⟨neg_lt_zero.mpr hb, hb⟩⟩, ?_⟩⟩
  change T (Fin.insertNth i (G x' + 1 * 0) x') = x
  rw [mul_zero, add_zero, hGa]
  exact hbase

private theorem exists_frame_along {d : ℕ} (i : Fin d) {e : Vec d} (he : e ≠ 0) :
    ∃ (T : Vec d ≃L[ℝ] Vec d) (c : ℝ), MeasurePreserving T volume volume ∧
      0 < c ∧ T (basisVec i) = c • e := by
  let A : HilbertVec d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let v : HilbertVec d := (basisVec i).toHilbertVec
  let c : ℝ := ‖e.toHilbertVec‖⁻¹
  let w : HilbertVec d := c • e.toHilbertVec
  have he' : e.toHilbertVec ≠ 0 := by
    intro hz
    apply he
    exact congrArg HilbertVec.toVec hz
  have hnorm : 0 < ‖e.toHilbertVec‖ := norm_pos_iff.2 he'
  have hc : 0 < c := inv_pos.mpr hnorm
  have hv : ‖v‖ = 1 := by
    rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec, vecEuclideanNorm_basisVec]
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ hnorm.ne'
  let R : HilbertVec d ≃ₗᵢ[ℝ] HilbertVec d := (ℝ ∙ (v - w))ᗮ.reflection
  have hR : R v = w := Submodule.reflection_sub (hv.trans hw.symm)
  let T := (A.symm.trans R.toContinuousLinearEquiv).trans A
  have hA : MeasurePreserving A volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hAi : MeasurePreserving A.symm volume volume := PiLp.volume_preserving_toLp (Fin d)
  refine ⟨T, c, hA.comp (R.measurePreserving.comp hAi), hc, ?_⟩
  change A (R v) = c • e
  rw [hR, show w = c • e.toHilbertVec from rfl, map_smul]
  rfl

/-- A finite union of finite intersections of strict smooth inequalities is
a Lipschitz graph domain when the active walls at each frontier point admit
a common strict inward direction. -/
theorem hasLipschitzGraphBoundary_iUnion_of_active_inward_directions {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (f : ι → Vec (n + 1) → ℝ) (s : κ → Finset ι)
    (hf : ∀ k, ContDiff ℝ 1 (f k))
    (htrans : ∀ x ∈ frontier (⋃ j, {y | ∀ k ∈ s j, 0 < f k y}),
      ∃ e : Vec (n + 1), e ≠ 0 ∧ ∀ k, f k x = 0 → 0 < fderiv ℝ (f k) x e) :
    HasLipschitzGraphBoundary (⋃ j, {y | ∀ k ∈ s j, 0 < f k y}) := by
  apply hasLipschitzGraphBoundary_iUnion_constraints f s hf
  intro x hx
  obtain ⟨e, he, hd⟩ := htrans x hx
  obtain ⟨T, c, hT, hc, hTe⟩ := exists_frame_along (0 : Fin (n + 1)) he
  refine ⟨T, 0, hT, fun k hk => ?_⟩
  rw [hTe, map_smul, smul_eq_mul]
  exact mul_pos hc (hd k hk)

/-- A finite intersection of smooth strict inequalities is a Lipschitz graph
domain if its active walls admit a common strict inward direction. -/
theorem hasLipschitzGraphBoundary_of_active_inward_directions {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Vec (n + 1) → ℝ) (hf : ∀ k, ContDiff ℝ 1 (f k))
    (htrans : ∀ x ∈ frontier {y | ∀ k, 0 < f k y},
      ∃ e : Vec (n + 1), e ≠ 0 ∧ ∀ k, f k x = 0 → 0 < fderiv ℝ (f k) x e) :
    HasLipschitzGraphBoundary {y | ∀ k, 0 < f k y} := by
  have hV : (⋃ j : Unit, {y | ∀ k ∈ (fun _ : Unit => Finset.univ) j, 0 < f k y}) =
      {y | ∀ k, 0 < f k y} := by
    ext y
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_univ, true_implies, exists_const]
  rw [← hV]
  refine hasLipschitzGraphBoundary_iUnion_of_active_inward_directions f
    (fun _ : Unit => Finset.univ) hf ?_
  rw [hV]
  exact htrans

end IsotropicDrift.Foundations.Extension

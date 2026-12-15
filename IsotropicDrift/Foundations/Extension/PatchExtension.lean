/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.GraphReflection
import PDEFoundation.Sobolev.W1p.Product

/-!
# Gluing local Sobolev extensions

Sections 2 and 4. A compactly supported smooth multiplier in a
reflection cylinder permits extension by zero. A finite smooth partition
combines these pieces and gives a bounded extension to the whole space.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE PDE.TraceLane MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Manifold Topology

variable {n : ℕ} {W : Set (Vec (n + 1))} {p : ℝ}

private theorem classicalGradient_eq_zero_of_notMem_tsupport {ζ : Vec (n + 1) → ℝ}
    {x : Vec (n + 1)} (hx : x ∉ tsupport ζ) : classicalGradient ζ x = 0 := by
  funext i
  exact fderiv_eq_zero_of_notMem_tsupport hx i

private theorem indicator_gradient_apply (W : Set (Vec (n + 1))) (G : Vec (n + 1) → Vec (n + 1))
    (i : Fin (n + 1)) :
    (fun x => W.indicator G x i) = W.indicator (fun x => G x i) := by
  funext x
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

private noncomputable def zeroExtendCutoff (hW : IsOpen W)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1pFunction W (ENNReal.ofReal p))
    {ζ : Vec (n + 1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) (hζW : tsupport ζ ⊆ W) :
    W1pFunction (Set.univ : Set (Vec (n + 1))) (ENNReal.ofReal p) := by
  let w := u.mulContDiffHasCompactSupport hζ hζc
  have hweak := hasWeakGradientOn_indicator_union_compl hW (isClosed_tsupport ζ)
    w.hasWeakGradient (fun x _ hx => by simp [w, image_eq_zero_of_notMem_tsupport hx])
    (fun x _ hx => by
      simp [w, image_eq_zero_of_notMem_tsupport hx,
        classicalGradient_eq_zero_of_notMem_tsupport hx])
  have hu : W ∪ (tsupport ζ)ᶜ = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ x
    · intro _
      by_cases hx : x ∈ tsupport ζ
      · exact Or.inl (hζW hx)
      · exact Or.inr hx
  rw [hu] at hweak
  refine ⟨W.indicator w.toFun, W.indicator w.grad, ?_, ?_, hweak⟩
  · simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using
      (memLp_indicator_iff_restrict hW.measurableSet).2 w.memLp
  · intro i
    rw [indicator_gradient_apply]
    change MemLp _ _ ((volume : Measure (Vec (n + 1))).restrict univ)
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hW.measurableSet).2 (w.gradMemLp i)

private theorem zeroExtendCutoff_apply (hW : IsOpen W)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1pFunction W (ENNReal.ofReal p))
    {ζ : Vec (n + 1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζW : tsupport ζ ⊆ W) (x : Vec (n + 1)) :
    (zeroExtendCutoff hW u hζ hζc hζW).toFun x = ζ x * u.toFun x ∧
      (zeroExtendCutoff hW u hζ hζc hζW).grad x =
        ζ x • u.grad x + u.toFun x • classicalGradient ζ x := by
  unfold zeroExtendCutoff
  by_cases hx : x ∈ W
  · simp only [indicator_of_mem hx, W1pFunction.mulContDiffHasCompactSupport_toFun,
      W1pFunction.mulContDiffHasCompactSupport_grad, and_self]
  · have hxζ : x ∉ tsupport ζ := fun h => hx (hζW h)
    simp only [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxζ,
      classicalGradient_eq_zero_of_notMem_tsupport hxζ, zero_mul, zero_smul, smul_zero,
      add_zero, and_self]

private theorem coord_le_gradENorm (u : W1pFunction W (ENNReal.ofReal p)) (i : Fin (n + 1)) :
    eLpNorm (fun x => u.grad x i) (ENNReal.ofReal p) (volumeOn W) ≤
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn W) :=
  eLpNorm_mono (u.gradMemLp i).aestronglyMeasurable fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm _ _

private theorem exists_cutoff_extension_bound (hW : IsOpen W)
    (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {ζ : Vec (n + 1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζW : tsupport ζ ⊆ W) :
    ∃ C : ℝ≥0, ∀ u : W1pFunction W (ENNReal.ofReal p),
      w1pNorm univ p (zeroExtendCutoff hW u hζ hζc hζW) ≤ (C : ℝ≥0∞) * w1pNorm W p u := by
  let q := ENNReal.ofReal p
  have htop : MemLpOn W ⊤ ζ := (hζ.continuous.memLp_of_hasCompactSupport hζc).restrict _
  have hdtop (i : Fin (n + 1)) : MemLpOn W ⊤ (fun x => classicalGradient ζ x i) :=
    ((continuous_classicalGradient_apply hζ i).memLp_of_hasCompactSupport
      (hζc.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict _
  let A := eLpNorm ζ ⊤ (volumeOn W)
  let B (i : Fin (n + 1)) := eLpNorm (fun x => classicalGradient ζ x i) ⊤ (volumeOn W)
  let C := A + ∑ i, (A + B i)
  have hC : C ≠ ⊤ := by
    apply ne_of_lt (ENNReal.add_lt_top.2 ⟨htop.eLpNorm_lt_top, ?_⟩)
    exact ENNReal.sum_lt_top.2 (fun i _ =>
      ENNReal.add_lt_top.2 ⟨htop.eLpNorm_lt_top, (hdtop i).eLpNorm_lt_top⟩)
  refine ⟨C.toNNReal, fun u => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  let w := zeroExtendCutoff hW u hζ hζc hζW
  let v := u.mulContDiffMemLpTop hζ htop hdtop
  have hN₁ : eLpNorm w.toFun q (volumeOn univ) = eLpNorm v.toFun q (volumeOn W) := by
    change eLpNorm (W.indicator v.toFun) q (volumeOn univ) = _
    rw [volumeOn, Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet]
  have hN₂ (i : Fin (n + 1)) :
      eLpNorm (fun x => w.grad x i) q (volumeOn univ) =
        eLpNorm (fun x => v.grad x i) q (volumeOn W) := by
    change eLpNorm (fun x => W.indicator v.grad x i) q (volumeOn univ) = _
    rw [indicator_gradient_apply, volumeOn, Measure.restrict_univ,
      eLpNorm_indicator_eq_eLpNorm_restrict hW.measurableSet]
  have hV : eLpNorm v.toFun q (volumeOn W) ≤ A * w1pNorm W p u :=
    (u.eLpNormOn_mulContDiffMemLpTop_toFun_le hζ htop hdtop).trans
      (mul_le_mul_right le_self_add _)
  have hG (i : Fin (n + 1)) :
      eLpNorm (fun x => v.grad x i) q (volumeOn W) ≤ (A + B i) * w1pNorm W p u := by
    refine (u.eLpNormOn_mulContDiffMemLpTop_grad_coord_le hζ htop hdtop i).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_right ((coord_le_gradENorm u i).trans le_add_self) _)
      (mul_le_mul_right le_self_add _)
  refine (w1pPairNorm_le_pairSeminorm hp w.toFun
    (aestronglyMeasurable_of_coords fun i => (w.gradMemLp i).aestronglyMeasurable)).trans ?_
  change eLpNorm w.toFun q (volumeOn univ) +
    ∑ i, eLpNorm (fun x => w.grad x i) q (volumeOn univ) ≤ C * w1pNorm W p u
  rw [hN₁]
  simp_rw [hN₂]
  rw [show C = A + ∑ i, (A + B i) from rfl, add_mul, Finset.sum_mul]
  exact add_le_add hV (Finset.sum_le_sum fun i _ => hG i)

section Assembly

private theorem exists_chart_extension_bound {n : ℕ} {V : Set (Vec (n + 1))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (hin : HasLocalInwardDirections V)
    (A : LipschitzGraphChart V) {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (C : ℝ≥0)
      (E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] W1pFunction A.cylinder (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun (V ∩ A.cylinder) ∧
        EqOn (E u).grad u.grad (V ∩ A.cylinder) ∧
          w1pNorm A.cylinder p (E u) ≤ (C : ℝ≥0∞) * w1pNorm V p u := by
  let D := (2 : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal
  let B := ENNReal.ofReal (Real.sqrt ((n + 1 : ℕ) : ℝ) * (‖A.frame.toContinuousLinearMap‖₊ * ((A.lip + 1) * (1 + A.lip)) * ‖A.frame.symm.toContinuousLinearMap‖₊)) * D
  let C := D + ∑ _ : Fin (n + 1), B
  have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by simp)
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have hC : C ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨hD, ENNReal.sum_lt_top.2 (fun _ _ => hB)⟩).ne
  choose E hE hDE hfix hgfix hval hgrad using fun u : W1pFunction V (ENNReal.ofReal p) =>
    exists_w1p_extension_graph_chart hV hb hin A.frame A.frame_measurePreserving A.isOpen_cylinder
      A.profile_lipschitz A.sign_sq rfl A.upper_side hp u
  let Eₗ : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] W1pFunction A.cylinder (ENNReal.ofReal p) :=
    { toFun := E
      map_add' := by
        intro u v
        apply W1pFunction.ext
        · funext x
          simp only [hE, W1pFunction.add_toFun, Function.comp_apply]
        · funext x i
          simp only [W1pFunction.add_grad, Pi.add_apply, hDE, vecDot, add_mul,
            Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        apply W1pFunction.ext
        · funext x
          simp only [hE, W1pFunction.smul_toFun, Function.comp_apply, RingHom.id_apply]
        · funext x i
          simp only [RingHom.id_apply, W1pFunction.smul_grad, Pi.smul_apply, hDE, vecDot,
            smul_eq_mul, mul_assoc, Finset.mul_sum] }
  refine ⟨C.toNNReal, Eₗ, fun u => ⟨hfix u, hgfix u, ?_⟩⟩
  change w1pNorm A.cylinder p (E u) ≤ _
  let v := E u
  rw [ENNReal.coe_toNNReal hC]
  refine (w1pPairNorm_le_pairSeminorm hp v.toFun
    (aestronglyMeasurable_of_coords fun i => (v.gradMemLp i).aestronglyMeasurable)).trans ?_
  unfold pairSeminorm
  rw [show C = D + ∑ _ : Fin (n + 1), B from rfl, add_mul, Finset.sum_mul]
  exact add_le_add ((hval u).trans (mul_le_mul_right le_self_add D))
    (Finset.sum_le_sum fun i _ => (hgrad u i).trans (mul_le_mul_right le_add_self B))

private theorem w1pNorm_sum_le {n : ℕ} {V : Set (Vec (n + 1))} {p : ℝ}
    (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {ι : Type*} (s : Finset ι)
    (w : ι → W1pFunction V (ENNReal.ofReal p)) :
    w1pNorm V p (∑ j ∈ s, w j) ≤ ∑ j ∈ s, w1pNorm V p (w j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, w1pNorm, w1pPairNorm, W1pFunction.zero_toFun,
        W1pFunction.zero_grad, Pi.zero_apply, vecEuclideanNorm_eq_zero_iff.2 rfl,
        eLpNorm_zero]
      change 0 + eLpNorm (0 : Vec (n + 1) → ℝ) (ENNReal.ofReal p) (volumeOn V) ≤ 0
      rw [eLpNorm_zero, add_zero]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine (w1pPairNorm_add_le hp _ _ ?_ ?_).trans (add_le_add_right ih _)
      · exact aestronglyMeasurable_of_coords fun i => ((w j).gradMemLp i).aestronglyMeasurable
      · exact aestronglyMeasurable_of_coords fun i =>
          ((∑ k ∈ s, w k).gradMemLp i).aestronglyMeasurable

/-- Bounded open domains with Lipschitz graph charts admit whole-space
linear Sobolev extensions for all finite exponents. The bound is uniform over the
input functions and depends on the chosen finite chart cover. -/
theorem exists_w1p_extension_of_lipschitz_graph_boundary {n : ℕ}
    {V : Set (Vec (n + 1))} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    (hcharts : HasLipschitzGraphBoundary V) {p : ℝ} (hp : 1 ≤ p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (C : ℝ≥0)
      (E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ]
        W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun V ∧ EqOn (E u).grad u.grad V ∧
        w1pNorm univ p (E u) ≤ (C : ℝ≥0∞) * w1pNorm V p u := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hlocal (x : closure V) : ∃ W : Set (Vec (n + 1)), IsOpen W ∧ x.1 ∈ W ∧
      (W = V ∨ ∃ A : LipschitzGraphChart V, W = A.cylinder) := by
    by_cases hx : x.1 ∈ V
    · exact ⟨V, hV, hx, Or.inl rfl⟩
    · have hfrontier : x.1 ∈ frontier V := by
        rw [frontier, hV.interior_eq]
        exact ⟨x.2, hx⟩
      obtain ⟨A, hxA⟩ := hcharts x.1 hfrontier
      exact ⟨A.cylinder, A.isOpen_cylinder, hxA, Or.inr ⟨A, rfl⟩⟩
  choose W hW hxW hkind using hlocal
  obtain ⟨t, ht⟩ := hb.isCompact_closure.elim_finite_subcover W hW
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW _⟩)
  obtain ⟨M, hM⟩ := hb.closure.subset_ball (0 : Vec (n + 1))
  let U : t → Set (Vec (n + 1)) := fun j => W j.1 ∩ ball 0 M
  have hU (j : t) : IsOpen (U j) := (hW j.1).inter isOpen_ball
  have hcov : closure V ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj, hM hx⟩
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Vec (n + 1))) isClosed_closure U hU hcov
  have hsm (j : t) : ContDiff ℝ (⊤ : ℕ∞) (ζ j) :=
    contMDiff_iff_contDiff.1 (ζ j).contMDiff
  have hcmp (j : t) : HasCompactSupport (ζ j) :=
    (isCompact_closedBall (0 : Vec (n + 1)) M).of_isClosed_subset (isClosed_tsupport _)
      ((hζ j).trans (inter_subset_right.trans ball_subset_closedBall))
  have hsub (j : t) : tsupport (ζ j) ⊆ W j.1 := (hζ j).trans inter_subset_left
  have hcost (j : t) : ∃ (C : ℝ≥0)
      (E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] W1pFunction (W j.1) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun (V ∩ W j.1) ∧
        EqOn (E u).grad u.grad (V ∩ W j.1) ∧
          w1pNorm (W j.1) p (E u) ≤ (C : ℝ≥0∞) * w1pNorm V p u := by
    generalize hEq : W j.1 = Wj
    rcases hEq ▸ hkind j.1 with rfl | ⟨A, rfl⟩
    · exact ⟨1, LinearMap.id, fun u => ⟨fun _ _ => rfl, fun _ _ => rfl, by simp⟩⟩
    · exact exists_chart_extension_bound hV hb hcharts.hasLocalInwardDirections A hp
  choose C L hC using hcost
  choose D hD using fun j : t => exists_cutoff_extension_bound (hW j.1) hp
    (hsm j) (hcmp j) (hsub j)
  let M (j : t) : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ]
      W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p) :=
    { toFun := fun u => zeroExtendCutoff (hW j.1) (L j u) (hsm j) (hcmp j) (hsub j)
      map_add' := by
        intro u v
        apply W1pFunction.ext <;> funext x
        · simp only [map_add, W1pFunction.add_toFun,
            (zeroExtendCutoff_apply (hW j.1) _ (hsm j) (hcmp j) (hsub j) x).1]
          exact mul_add ..
        · simp only [map_add, W1pFunction.add_grad,
            (zeroExtendCutoff_apply (hW j.1) _ (hsm j) (hcmp j) (hsub j) x).2,
            W1pFunction.add_toFun, smul_add, add_smul]
          abel
      map_smul' := by
        intro c u
        apply W1pFunction.ext <;> funext x
        · simp only [map_smul, RingHom.id_apply, W1pFunction.smul_toFun,
            (zeroExtendCutoff_apply (hW j.1) _ (hsm j) (hcmp j) (hsub j) x).1]
          ring
        · simp only [map_smul, RingHom.id_apply, W1pFunction.smul_grad,
            (zeroExtendCutoff_apply (hW j.1) _ (hsm j) (hcmp j) (hsub j) x).2,
            W1pFunction.smul_toFun, smul_add, smul_smul]
          rw [mul_comm (ζ j x) c] }
  refine ⟨∑ j, D j * C j, ∑ j, M j, fun u => ?_⟩
  let v (j : t) := L j u
  have hv (j : t) := (hC j u).1
  have hg (j : t) := (hC j u).2.1
  have hnorm (j : t) := (hC j u).2.2
  let w (j : t) := M j u
  have hsum (x : Vec (n + 1)) (hx : x ∈ V) : ∑ j, ζ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ζ.sum_eq_one (subset_closure hx)
  have hsumD (x : Vec (n + 1)) (hx : x ∈ V) :
      ∑ j, classicalGradient (ζ j) x = 0 := by
    have he : (fun y => ∑ j, ζ j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy => hsum y hy
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (fun j _ => ((hsm j).differentiable (by simp)) x)] at hd
    funext i
    simpa only [Pi.zero_apply, classicalGradient, Finset.sum_apply, sum_apply,
      fderiv_fun_const, zero_apply] using congrArg (fun L => L (basisVec i)) hd
  have hw (j : t) (x : Vec (n + 1)) (hx : x ∈ V) :
      (w j).toFun x = ζ j x * u.toFun x ∧
        (w j).grad x = ζ j x • u.grad x + u.toFun x • classicalGradient (ζ j) x := by
    obtain ⟨h1, h2⟩ := zeroExtendCutoff_apply (hW j.1) (v j) (hsm j) (hcmp j) (hsub j) x
    change (w j).toFun x = _ at h1
    change (w j).grad x = _ at h2
    by_cases hxW' : x ∈ W j.1
    · exact ⟨h1.trans (congrArg (ζ j x * ·) (hv j ⟨hx, hxW'⟩)),
        by rw [h2, hv j ⟨hx, hxW'⟩, hg j ⟨hx, hxW'⟩]⟩
    · have hs' : x ∉ tsupport (ζ j) := fun h => hxW' (hsub j h)
      have hζ0 := image_eq_zero_of_notMem_tsupport hs'
      have hζD := classicalGradient_eq_zero_of_notMem_tsupport hs'
      exact ⟨by rw [h1, hζ0, zero_mul, zero_mul],
        by rw [h2, hζ0, hζD]; simp only [zero_smul, smul_zero, add_zero]⟩
  rw [LinearMap.sum_apply]
  change EqOn (∑ j, w j).toFun u.toFun V ∧ EqOn (∑ j, w j).grad u.grad V ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [w1pFunction_sum_toFun_apply]
    simp only [(hw _ x hx).1, ← Finset.sum_mul, hsum x hx, one_mul]
  · intro x hx
    rw [w1pFunction_sum_grad_apply]
    simp only [(hw _ x hx).2, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
      hsum x hx, hsumD x hx, one_smul, smul_zero, add_zero]
  · refine (w1pNorm_sum_le hp _ w).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (hD j (v j)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hnorm j) _

end Assembly

end IsotropicDrift.Foundations.Extension

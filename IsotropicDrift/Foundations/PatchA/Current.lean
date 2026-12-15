/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Datum
import IsotropicDrift.Foundations.PatchA.Lemmas
import IsotropicDrift.Foundations.PatchCore.AnnularLift
import IsotropicDrift.Foundations.PatchCore.CompletedCurrent
import IsotropicDrift.Foundations.PatchCore.CutoffCurrent
import IsotropicDrift.Foundations.PatchCore.SweepInput
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The completed current `J` of one hole

The lifts `a_j` and the current `J = Π_D χ Y - ∑_j a_j` (Section 11): `J ∈ L^{2d}`, `J` is
solenoidal on `ℝ^d`, vanishes off `B_{1.65}` and on the other holes, and is therefore an
admissible input of the outward sweep.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PDE.Ch4Infra PatchCore RoughDrift

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ DdF Dχ : Vec d → Vec d}
  {v dF : Vec d → ℝ} {Dω : Hole d → Vec d → Vec d} {j : Hole d}

/-- The properties of the lift `a_j` given by `p.clearing(i)`. -/
theorem PatchCtx.patcha_props (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    let a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j
    VecMemLp (4 * d : ℕ) univ a ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet (holeBalls p H) → a x = 0) ∧
      (∃ S : Set (Vec d), IsCompact S ∧ S ⊆ clearAplus j.rootCenter j.rootRadius ∧
        ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ S → a x = 0) := by
  have G := X.geom
  have h := (X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
    (holeGen p H j) (G.clear j (G.mem_of_mem_insert hj))).1 _ (X.clearDomain hdata W hj)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `∇·a_j = f_j` on `ℝ^d`. -/
theorem PatchCtx.patcha_weakDivergence (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    IsWeakDivergence (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j)
      (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j) := by
  have G := X.geom
  have h := annular_lift_isWeakDivergence κ p X.lift G.standing n (holeBalls p H) G.fixed
    j.rootCenter j.rootRadius (holeGen p H j) (G.clear j (G.mem_of_mem_insert hj)) _
    (X.clearDomain hdata W hj)
  refine isWeakDivergence_congr_ae h ?_
  filter_upwards [G.patchf_ae_zero W (patchY c D F Dv ξ DdF) hj] with x hx
  by_cases hxA : x ∈ clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H)
  · rw [indicator_of_mem hxA, Pi.neg_apply, neg_neg]
  · rw [indicator_of_notMem hxA, hx hxA]

/-- `a_j` vanishes almost everywhere off `B_{1.65}`. -/
theorem PatchCtx.patcha_ae_zero_off (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
      patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x = 0 := by
  obtain ⟨S, _, hS, h⟩ := (X.patcha_props hdata W hj).2.2
  filter_upwards [h] with x hx hxB
  exact hx fun hxS => hxB (X.geom.clearAplus_subset hj (hS hxS))

/-- `a_j ∈ L^q(ℝ^d)` for every `q ≤ 4d`. -/
theorem PatchCtx.patcha_memLp (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (hj : j ∈ insert D (patchI p H D)) {q : ℝ≥0∞} (hq : q ≤ ((4 * d : ℕ) : ℝ≥0∞))
    (i : Fin d) :
    MemLp (fun x => patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x i)
      q volume := by
  refine memLp_of_ae_eq_zero_off hq
    (eBall_isOpen D.rootCenter (1.65 * D.rootRadius)).measurableSet
    (isBounded_eBall _ _).measure_lt_top.ne ?_ ?_
  · exact ((X.patcha_props hdata W hj).1 i).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  · filter_upwards [X.patcha_ae_zero_off hdata W hj] with x hx hxB
    rw [hx hxB, Pi.zero_apply]

/-- `Π_D χ Y ∈ L^{2d}(ℝ^d)`. -/
theorem PatchCtx.memLp_mask_patchY (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (i : Fin d) :
    MemLp (fun x => (patchPi p H D x * holeCutoff p H D x) *
      patchY c D F Dv ξ DdF x i) (2 * d : ℕ) volume := by
  have G := X.geom
  have hreg := (X.regular F hdata.1 dF DdF W.1).1
  have hY := X.memLp_patchY hdata hreg
  let B := eBall D.rootCenter (1.65 * D.rootRadius)
  have hm : MemLp (fun x => patchPi p H D x * holeCutoff p H D x) ⊤ (volume.restrict B) :=
    memLp_top_of_bound
      ((G.continuous_pi.mul (G.continuous_cutoff G.mem)).aestronglyMeasurable) 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact G.abs_mask_le_one x)
  have h : MemLp (B.indicator fun x => (patchPi p H D x * holeCutoff p H D x) *
      patchY c D F Dv ξ DdF x i) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict (eBall_isOpen _ _).measurableSet).mpr (hm.fun_mul (hY i))
  have he : (fun x => (patchPi p H D x * holeCutoff p H D x) * patchY c D F Dv ξ DdF x i) =
      B.indicator fun x => (patchPi p H D x * holeCutoff p H D x) *
        patchY c D F Dv ξ DdF x i := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, G.mask_eq_zero_off hx, zero_mul]
  rw [he]
  exact h

/-- The finite set `I₀`. -/
theorem PatchGeom.finite_insert (G : PatchGeom κ p n H tr D) :
    (insert D (patchI p H D)).Finite := G.finite.insert D

/-- The sum over `I₀` as a finite sum. -/
theorem PatchGeom.patchJ_eq (G : PatchGeom κ p n H tr D) (Y : Vec d → Vec d)
    (a : Hole d → Vec d → Vec d) (x : Vec d) :
    patchJ p H D Y a x = (patchPi p H D x * holeCutoff p H D x) • Y x -
      ∑ j ∈ G.finite_insert.toFinset, a j x := by
  rw [patchJ, finsum_mem_eq_finite_toFinset_sum _ G.finite_insert]

/-- `J ∈ L^{2d}(ℝ^d)`. -/
theorem PatchCtx.memLp_patchJ (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    VecMemLp (2 * d : ℕ) univ (patchJ p H D (patchY c D F Dv ξ DdF)
      (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)))) := by
  intro i
  rw [Measure.restrict_univ]
  have hsum : MemLp (fun x => ∑ j ∈ X.geom.finite_insert.toFinset,
      patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x i)
      (2 * d : ℕ) volume := by
    refine memLp_finsetSum _ fun j hj => ?_
    refine X.patcha_memLp hdata W (X.geom.finite_insert.mem_toFinset.mp hj) ?_ i
    exact_mod_cast (show 2 * d ≤ 4 * d by omega)
  refine ((X.memLp_mask_patchY hdata W i).sub hsum).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, X.geom.patchJ_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- `J` vanishes almost everywhere off `B_{1.65}`. -/
theorem PatchCtx.patchJ_ae_zero_off (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
      patchJ p H D (patchY c D F Dv ξ DdF)
        (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) x = 0 := by
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ X.geom.finite_insert.toFinset,
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x = 0 :=
    (Finset.eventually_all _).mpr fun j hj =>
      X.patcha_ae_zero_off hdata W (X.geom.finite_insert.mem_toFinset.mp hj)
  filter_upwards [h] with x hx hxB
  rw [X.geom.patchJ_eq, X.geom.mask_eq_zero_off hxB, zero_smul,
    Finset.sum_eq_zero fun j hj => hx j hj hxB, sub_zero]

/-- `J` vanishes almost everywhere on every other hole. -/
theorem PatchCtx.patchJ_ae_zero_on (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω)
    {D' : Hole d} (hD' : D' ∈ holes p H) (hne : D' ≠ D) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D'.carrier →
      patchJ p H D (patchY c D F Dv ξ DdF)
        (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) x = 0 := by
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ X.geom.finite_insert.toFinset,
      x ∈ obstacleSet (holeBalls p H) →
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x = 0 :=
    (Finset.eventually_all _).mpr fun j hj =>
      (X.patcha_props hdata W (X.geom.finite_insert.mem_toFinset.mp hj)).2.1
  filter_upwards [h] with x hx hxD
  rw [X.geom.patchJ_eq, X.geom.mask_eq_zero_on hD' hne hxD, zero_smul,
    Finset.sum_eq_zero fun j hj => hx j hj (X.geom.hole_subset_obstacle hD' hxD), sub_zero]

/-- The weak divergence of `Π_D χ Y` is `∑_{j ∈ I₀} f_j` (Section 11). -/
theorem PatchCtx.mask_weakDivergence (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    IsWeakDivergence (fun x => (patchPi p H D x * holeCutoff p H D x) •
        patchY c D F Dv ξ DdF x)
      (fun x => ∑ j ∈ X.geom.finite_insert.toFinset,
        patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x) := by
  classical
  have G := X.geom
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let Y := patchY c D F Dv ξ DdF
  let I₀ := G.finite_insert.toFinset
  have hY : MemVectorL2On B Y := X.memL2_patchY hdata W.1.2.2.2.2.1
  have hcut : ∀ j ∈ I₀, IsWeakDivergence (B.indicator fun x => holeCutoff p H j x • Y x)
      (B.indicator fun x => vecDot (classicalGradient (holeCutoff p H j) x) (Y x)) := by
    intro j hj
    have hj0 := G.finite_insert.mem_toFinset.mp hj
    have hj' := G.mem_of_mem_insert hj0
    exact isWeakDivergence_cutoff_current (eBall_isOpen _ _) (G.eucLip hj')
      (G.lip_nonneg hj') (abs_holeCutoff_le_one j) (G.hasCompactSupport_cutoff hj')
      ((G.tsupport_subset hj0).trans G.ball165_subset) hY
      (X.integral_patchY_eq_zero hdata W.1)
  have hsum := isWeakDivergence_sum I₀ (patchKappa p H D) hcut
  have hI₀ : I₀ = insert D G.finite.toFinset := by
    ext j
    simp only [I₀, Finite.mem_toFinset, Finset.mem_insert, mem_insert_iff]
  have hD : D ∉ G.finite.toFinset := fun h =>
    notMem_patchI_self (G.finite.mem_toFinset.mp h)
  have hfield : (fun x => ∑ j ∈ I₀, patchKappa p H D j •
        (B.indicator (fun y => holeCutoff p H j y • Y y)) x) =
      fun x => (patchPi p H D x * holeCutoff p H D x) • Y x := by
    funext x
    by_cases hx : x ∈ B
    · have hk : ∑ j ∈ I₀, patchKappa p H D j * holeCutoff p H j x =
          patchPi p H D x * holeCutoff p H D x := by
        rw [G.pi_mul_eq, hI₀, Finset.sum_insert hD, patchKappa_self, one_mul,
          finsum_mem_eq_finite_toFinset_sum _ G.finite, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := G.finite.mem_toFinset.mp hi
        rw [patchKappa_of_mem hi', G.omega_eq hi']
        ring
      rw [← hk, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [indicator_of_mem hx, smul_smul]
    · have h165 : x ∉ eBall D.rootCenter (1.65 * D.rootRadius) :=
        fun h => hx (G.ball165_subset h)
      rw [G.mask_eq_zero_off h165, zero_smul]
      exact Finset.sum_eq_zero fun j _ => by rw [indicator_of_notMem hx, smul_zero]
  rw [hfield] at hsum
  refine isWeakDivergence_congr_ae hsum ?_
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ I₀,
      patchf p H D Dχ Dω Y j x =
        patchKappa p H D j * vecDot (classicalGradient (holeCutoff p H j) x) (Y x) :=
    (Finset.eventually_all _).mpr fun j hj =>
      G.patchf_ae W Y (G.finite_insert.mem_toFinset.mp hj)
  filter_upwards [h] with x hx
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hx j hj]
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB]
  · have hj0 := G.finite_insert.mem_toFinset.mp hj
    have h0 := G.gradient_off_clearA (G.mem_of_mem_insert hj0)
      (fun h => hxB (G.ball165_subset (G.clearA_subset hj0 h)))
    rw [indicator_of_notMem hxB, h0]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- `J` is solenoidal on `ℝ^d` (Section 11). -/
theorem PatchCtx.patchJ_divFree (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    IsDivFreeOn univ (patchJ p H D (patchY c D F Dv ξ DdF)
      (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)))) := by
  have G := X.geom
  have hd := G.standing.1
  have h2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have h4 : (2 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 4 * d by omega)
  have hm : MemLp (fun x => (patchPi p H D x * holeCutoff p H D x) •
      patchY c D F Dv ξ DdF x) 2 volume := by
    refine memLp_pi_iff.mpr fun i => ?_
    refine memLp_of_ae_eq_zero_off h2
      (eBall_isOpen D.rootCenter (1.65 * D.rootRadius)).measurableSet
      (isBounded_eBall _ _).measure_lt_top.ne
      ((X.memLp_mask_patchY hdata W i).mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun x hx => ?_)
    simp only [Pi.smul_apply, G.mask_eq_zero_off hx, zero_smul]
  have hsol := patch_completed_current_solenoidal G.finite_insert.toFinset
    (a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)))
    (f := patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) hm
    (fun j hj => memLp_pi_iff.mpr fun i =>
      X.patcha_memLp hdata W (G.finite_insert.mem_toFinset.mp hj) h4 i)
    (fun j hj => by
      have hj0 := G.finite_insert.mem_toFinset.mp hj
      refine memLp_of_ae_eq_zero_off h2
        (eBall_isOpen D.rootCenter (1.65 * D.rootRadius)).measurableSet
        (isBounded_eBall _ _).measure_lt_top.ne
        ((X.memLp_patchf hdata W hj0).mono_measure Measure.restrict_le_self) ?_
      filter_upwards [G.patchf_ae_zero W (patchY c D F Dv ξ DdF) hj0] with x hx hxB
      exact hx fun h => hxB (G.clearA_subset hj0 h.1))
    (X.mask_weakDivergence hdata W)
    (fun j hj => X.patcha_weakDivergence hdata W (G.finite_insert.mem_toFinset.mp hj))
  have he : (fun x => (patchPi p H D x * holeCutoff p H D x) • patchY c D F Dv ξ DdF x -
        ∑ j ∈ G.finite_insert.toFinset,
          patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x) =
      patchJ p H D (patchY c D F Dv ξ DdF)
        (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))) := by
    funext x
    rw [G.patchJ_eq]
  rwa [he] at hsol

/-- `J` is an admissible input of the outward sweep with the prescribed active family. -/
theorem PatchCtx.sweepInput (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    SweepInput (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
      (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩) D.rootCenter
      (1.65 * D.rootRadius) SweepDomain.outward (patchVA p n H tr D)
      (patchJ p H D (patchY c D F Dv ξ DdF)
        (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)))) := by
  have G := X.geom
  have hR := G.radius_pos D G.mem
  refine patch_outward_sweepInput (H := H) hR (G.subset_ball D G.mem) G.outer
    ⟨mul_pos (by norm_num) hR, X.memLp_patchJ hdata W, X.patchJ_divFree hdata W,
      X.patchJ_ae_zero_off hdata W⟩
    (fun D' hD' hne => X.patchJ_ae_zero_on hdata W hD' hne)

end IsotropicDrift.Foundations.PatchA

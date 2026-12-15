/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Foundations.PatchA.Cutoffs
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.PatchCore.DivergenceTest
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The current `Y` of one hole

Integrability of `Y = 𝐜ᵗ∇(d_F + v) + 1_D F + ξ` (Section 11) and the first sentence of the
paragraph *The identity* (Section 11): `Y` is solenoidal in `B_{1.8}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore RoughDrift

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ DdF : Vec d → Vec d}
  {v dF : Vec d → ℝ}

/-- The equation ball is bounded. -/
theorem isBounded_eBall (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  (Metric.isBounded_ball (x := x) (r := r)).subset fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt hy

/-- Restricted volume on a ball is finite. -/
theorem isFiniteMeasure_eBall (x : Vec d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (eBall x r)) :=
  isFiniteMeasure_restrict.mpr (isBounded_eBall x r).measure_lt_top.ne

/-- A compact set between `B_{1.65}` and `B_{1.8}`. -/
theorem PatchGeom.exists_compact_between (G : PatchGeom κ p n H tr D) :
    ∃ K : Set (Vec d), IsCompact K ∧ eBall D.rootCenter (1.65 * D.rootRadius) ⊆ K ∧
      K ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := by
  have hR := G.radius_pos D G.mem
  have hcl : IsClosed {x : Vec d | vecEuclideanNorm (x - D.rootCenter) ≤
      1.65 * D.rootRadius} :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  refine ⟨_, Metric.isCompact_of_isClosed_isBounded hcl ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine (Metric.isBounded_closedBall (x := D.rootCenter)
      (r := 1.65 * D.rootRadius)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hy
  · change vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius at hx
    exact hx.le
  · change vecEuclideanNorm (x - D.rootCenter) ≤ 1.65 * D.rootRadius at hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius
    linarith only [hx, hR]

/-- `𝐜ᵗG` is in `L^q` on every part of the equation ball where `G` is. -/
theorem PatchCtx.memLp_matTVec (X : PatchCtx κ p kit n H tr D c) {S : Set (Vec d)}
    (hS : S ⊆ eBall D.rootCenter (1.8 * D.rootRadius)) {q : ℝ≥0∞} {G : Vec d → Vec d}
    (hG : VecMemLp q S G) : VecMemLp q S (fun x => matTVec (c x) (G x)) := by
  obtain ⟨μ, M, _, hc⟩ := X.coeff
  intro i
  have hentry (j : Fin d) : MemLp (fun x => (c x).transpose i j) ⊤ (volume.restrict S) := by
    refine memLp_top_of_bound
      ((hc.meas i j).mono_measure (Measure.restrict_mono hS le_rfl)) (M * 1) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hc.bound] with x hx
    have h := hx (basisVec j)
    have he : matVecMul (c x).transpose (basisVec j) i = (c x).transpose i j := by
      simp [matVecMul, basisVec, Pi.single_apply]
    rw [← he, Real.norm_eq_abs]
    have hb : vecEuclideanNorm (basisVec j : Vec d) = 1 := vecEuclideanNorm_basisVec j
    rw [hb] at h
    exact (abs_apply_le_vecEuclideanNorm _ i).trans h
  have he : (fun x => matTVec (c x) (G x) i) =
      fun x => ∑ j, (c x).transpose i j * G x j := rfl
  rw [he]
  exact memLp_finsetSum _ fun j _ => (hentry j).fun_mul (hG j)

/-- `1_D F ∈ L^{2d}(ℝ^d)`. -/
theorem PatchGeom.memLp_vecIndicator (G : PatchGeom κ p n H tr D)
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) (i : Fin d) :
    MemLp (fun x => vecIndicator D.carrier F x i) (2 * d : ℕ) volume := by
  have h : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict (G.isOpen_hole D G.mem).measurableSet).mpr (hF i)
  have he : (fun x => vecIndicator D.carrier F x i) = D.carrier.indicator (fun x => F x i) := by
    funext x
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
  rw [he]
  exact h

private theorem one_le_two_mul (hd : 3 ≤ d) : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (show 2 ≤ 2 * d by omega)

/-- `Y ∈ L²(B_{1.8})`. -/
theorem PatchCtx.memL2_patchY (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ)
    (hdF : VecMemLp 2 (eBall D.rootCenter (1.8 * D.rootRadius)) DdF) :
    MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius)) (patchY c D F Dv ξ DdF) := by
  have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
  have hq := one_le_two_mul X.geom.standing.1
  have hres {G : Vec d → Vec d} (hG : VecMemLp (2 * d : ℕ) univ G) :
      VecMemLp 2 (eBall D.rootCenter (1.8 * D.rootRadius)) G := fun i => by
    have h : MemLp (fun x => G x i) (2 * d : ℕ) volume := by
      simpa only [Measure.restrict_univ] using hG i
    exact (h.mono_measure Measure.restrict_le_self).mono_exponent hq
  have hsum : VecMemLp 2 (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => DdF x + Dv x) := fun i => (hdF i).add (hres hdata.2.2.2.1 i)
  intro i
  have h1 := X.memLp_matTVec subset_rfl hsum i
  have h2 : MemLp (fun x => vecIndicator D.carrier F x i) 2
      (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) :=
    ((X.geom.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self).mono_exponent
      hq
  exact (h1.add h2).add (hres hdata.2.2.2.2.1 i)

/-- `Y ∈ L^{2d}(B_{1.65})`, from the interior regularity of `d_F`. -/
theorem PatchCtx.memLp_patchY (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ)
    (hreg : IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF) :
    VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
      (patchY c D F Dv ξ DdF) := by
  obtain ⟨K, hK, h1, h2⟩ := X.geom.exists_compact_between
  have hres {G : Vec d → Vec d} (hG : VecMemLp (2 * d : ℕ) univ G) :
      VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) G := fun i => by
    have h : MemLp (fun x => G x i) (2 * d : ℕ) volume := by
      simpa only [Measure.restrict_univ] using hG i
    exact h.mono_measure Measure.restrict_le_self
  have hsum : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
      (fun x => DdF x + Dv x) := fun i =>
    ((hreg.2.2 K hK h2 i).mono_measure (Measure.restrict_mono h1 le_rfl)).add
      (hres hdata.2.2.2.1 i)
  intro i
  have h3 := X.memLp_matTVec X.geom.ball165_subset hsum i
  have h4 : MemLp (fun x => vecIndicator D.carrier F x i) (2 * d : ℕ)
      (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))) :=
    (X.geom.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self
  exact (h3.add h4).add (hres hdata.2.2.2.2.1 i)

/-- `Y` pairs to zero against every zero-trace test on `B_{1.8}` (Section 11). -/
theorem PatchCtx.integral_patchY_eq_zero (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ)
    (hsol : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (c x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF)
    (φ : H10Function (eBall D.rootCenter (1.8 * D.rootRadius))) :
    ∫ x in eBall D.rootCenter (1.8 * D.rootRadius),
      vecDot (patchY c D F Dv ξ DdF x) (φ.grad x) = 0 := by
  have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
  obtain ⟨μ, M, _, hc⟩ := X.coeff
  have hd := X.geom.standing.1
  obtain ⟨w, hw1, hw2⟩ := patch_h10_of_dirichlet_solution hsol
  have hF : MemVectorL2On (eBall D.rootCenter (1.8 * D.rootRadius))
      (vecIndicator D.carrier F) := fun i =>
    ((X.geom.memLp_vecIndicator hdata.1 i).mono_measure Measure.restrict_le_self).mono_exponent
      (one_le_two_mul hd)
  have hsol' : IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
      (fun x => (c x).transpose) (vecIndicator D.carrier F)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) w w.grad := by
    obtain ⟨hg1, hg2, hg3, _, _, _, hz, htest⟩ := hsol
    refine ⟨hg1, hg2, hg3, w.memL2, w.gradMemL2,
      w.toH1Function.hasWeakGradient, ?_, fun ψ => ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := hz
      refine ⟨q, hq, h1.trans ?_, h2.trans ?_⟩
      · filter_upwards [hw1] with x hx
        rw [hx]
      · filter_upwards [hw2] with x hx
        rw [hx]
    · have he : (fun x => vecDot (matVecMul (c x).transpose (DdF x) +
            vecIndicator D.carrier F x) (ψ.grad x)) =ᵐ[volume.restrict
            (eBall D.rootCenter (1.8 * D.rootRadius))]
          fun x => vecDot (matVecMul (c x).transpose (w.grad x) +
            vecIndicator D.carrier F x) (ψ.grad x) := by
        filter_upwards [hw2] with x hx
        rw [hx]
      refine ⟨(htest ψ).1.congr he, (htest ψ).2.1, ?_⟩
      rw [← integral_congr_ae he]
      exact (htest ψ).2.2
  have h := patch_current_integral_eq_zero hc hd hdata w hF hsol' φ
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hw2] with x hx
  rw [patchY, hx]

end IsotropicDrift.Foundations.PatchA

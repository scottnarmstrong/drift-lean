/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Foundations.UnitCore.LocalRegularity
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Foundations.Neumann.RoundGradientLp
import PDEFoundation.Sobolev.Ch4.Local
import Mathlib.Algebra.Order.Round

/-!
# `W^{1,2d}_loc` and the weak equation from the local problems (Section 15)

A continuous function `g` which on every ball `B_z = B_{√d}(z)`, `z ∈ ℤ^d`, is an `H¹` weak
solution of `∇·(aᵗ∇g + g b) = 0`, with `a` close to the identity and `b ∈ L^{2d}_loc`, lies in
`W^{1,2d}_loc(ℝ^d)` (Lemma `l.rough`(ii)) and solves the equation on `ℝ^d`. The local gradients are
glued by uniqueness of weak gradients and the equation by a partition of unity.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

open Foundations Foundations.RoughDrift IsotropicDrift.LocalFactor

variable {d : ℕ}

/-- The lattice point nearest to `x`, coordinatewise. -/
private noncomputable def ivNearest (x : Vec d) : Fin d → ℤ := fun i => round (x i)

private theorem mem_ball_nearest (x : Vec d) :
    x ∈ Metric.ball (latticePoint (ivNearest x)) (3 / 4) := by
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)]
  intro i
  rw [Real.dist_eq]
  exact (abs_sub_round (x i)).trans_lt (by norm_num)

private theorem closedBall_subset_eBall (hd : 3 ≤ d) (c : Vec d) :
    Metric.closedBall c (3 / 4) ⊆ eBall c (Real.sqrt d) := by
  intro y hy
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcoord (i : Fin d) : (y i - c i) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    have h := (dist_le_pi_dist y c i).trans (Metric.mem_closedBall.mp hy)
    rw [Real.dist_eq] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hsum : vecNormSq (y - c) ≤ d * (3 / 4 : ℝ) ^ 2 := by
    have h : ∑ i, (y i - c i) ^ 2 ≤ ∑ _i : Fin d, (3 / 4 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => hcoord i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine le_of_eq_of_le ?_ h
    simp only [vecNormSq, vecDot, Pi.sub_apply, pow_two]
  refine localFactor_mem_eBall.mpr (Real.sqrt_lt_sqrt (vecNormSq_nonneg _) (hsum.trans_lt ?_))
  nlinarith only [hd']

/-- The flux `aᵗ∇g + g b` has vanishing integral against test functions supported in one ball
on which `g` solves the equation. -/
private theorem integral_flux_of_local (hd : 3 ≤ d) {a : Vec d → Mat d} {b : Vec d → Vec d}
    {z : Vec d} {g : Vec d → ℝ} {G : Vec d → Vec d}
    (v : H1Function (eBall z (Real.sqrt d))) (hv : v.toFun = g)
    (hsol : IsWeakAdjointSol a b (eBall z (Real.sqrt d)) v)
    (hG : G =ᵐ[volume.restrict (eBall z (Real.sqrt d))] v.grad)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ eBall z (Real.sqrt d)) :
    Integrable (fun x => vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => (fderiv ℝ ψ x) (basisVec i))) ∧
      ∫ x, vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => (fderiv ℝ ψ x) (basisVec i)) = 0 := by
  have hBo : IsOpen (eBall z (Real.sqrt d)) :=
    localFactor_isOpen_eBall z (localFactor_radius_pos hd)
  let Φ : H10Function (eBall z (Real.sqrt d)) := H10Function.ofContDiff hBo hψ hψc hψs
  have hΦ : Φ.toH1Function.grad = fun x i => (fderiv ℝ ψ x) (basisVec i) :=
    H10Function.ofContDiff_grad hBo hψ hψc hψs
  obtain ⟨h1, h2, h3⟩ := hsol Φ
  rw [hΦ] at h1 h2 h3
  have hae : (fun x => vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => (fderiv ℝ ψ x) (basisVec i)))
      =ᵐ[volume.restrict (eBall z (Real.sqrt d))] fun x =>
        vecDot (matVecMul (a x).transpose (v.grad x)) (fun i => (fderiv ℝ ψ x) (basisVec i)) +
          vecDot (b x) (fun i => (fderiv ℝ ψ x) (basisVec i)) * v.toFun x := by
    filter_upwards [hG] with x hx
    rw [hx, ← hv]
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    ring
  have hzero : ∀ x, x ∉ eBall z (Real.sqrt d) →
      vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => (fderiv ℝ ψ x) (basisVec i)) = 0 := by
    intro x hx
    have h0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hx (hψs h)
    simp only [vecDot, h0, _root_.zero_apply, mul_zero,
      Finset.sum_const_zero]
  have hint : IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (G x) + g x • b x)
      (fun i => (fderiv ℝ ψ x) (basisVec i))) (eBall z (Real.sqrt d)) :=
    (h1.add h2).congr hae.symm
  refine ⟨hint.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_congr_ae hae,
    integral_add h1 h2]
  exact h3

/-- Equation of `g` on `ℝ^d` from the equations on the balls `B_z`, for a flux agreeing a.e. with
the local ones. -/
private theorem global_equation (hd : 3 ≤ d) {a : Vec d → Mat d} {b : Vec d → Vec d}
    {g : Vec d → ℝ} {G : Vec d → Vec d}
    (v : ∀ z : Fin d → ℤ, H1Function (eBall (latticePoint z) (Real.sqrt d)))
    (hv : ∀ z, (v z).toFun = g)
    (hsol : ∀ z, IsWeakAdjointSol a b (eBall (latticePoint z) (Real.sqrt d)) (v z))
    (hG : ∀ z, G =ᵐ[volume.restrict (eBall (latticePoint z) (Real.sqrt d))] (v z).grad)
    (φ : WeakTestFunction (univ : Set (Vec d))) :
    Integrable (fun x => vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => φ.partialDeriv i x)) ∧
      ∫ x, vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => φ.partialDeriv i x) = 0 := by
  classical
  obtain ⟨t, f, hf⟩ := PDE.Ch4Infra.exists_finite_partition φ.hasCompactSupport
    (subset_univ (tsupport φ.toFun))
    (fun x => Metric.ball (latticePoint (ivNearest x)) (3 / 4))
    (fun _ _ => Metric.isOpen_ball) (fun x _ => mem_ball_nearest x)
  let ψ : t → Vec d → ℝ := fun j x => φ.toFun x * f j x
  have hfs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) := fun j =>
    contMDiff_iff_contDiff.mp (f j).contMDiff
  have hψs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := fun j => φ.contDiff.mul (hfs j)
  have hψc : ∀ j, HasCompactSupport (ψ j) := fun j => φ.hasCompactSupport.mul_right
  have hψB : ∀ j, tsupport (ψ j) ⊆
      eBall (latticePoint (ivNearest (j.1 : Vec d))) (Real.sqrt d) := fun j =>
    ((tsupport_mul_subset_right (f := φ.toFun) (g := f j)).trans (hf j)).trans
      (Metric.ball_subset_closedBall.trans (closedBall_subset_eBall hd _))
  have hsum : ∀ x, φ.toFun x = ∑ j, ψ j x := by
    intro x
    by_cases hx : x ∈ tsupport φ.toFun
    · have h1 := f.sum_eq_one (x := x) hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [ψ, ← Finset.mul_sum, h1, mul_one]
    · have : φ.toFun x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [ψ, this, zero_mul, Finset.sum_const_zero]
  have hflux : (fun x => vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => φ.partialDeriv i x)) =
      fun x => ∑ j, vecDot (matVecMul (a x).transpose (G x) + g x • b x)
        (fun i => (fderiv ℝ (ψ j) x) (basisVec i)) := by
    funext x
    have hder (i : Fin d) : φ.partialDeriv i x = ∑ j, (fderiv ℝ (ψ j) x) (basisVec i) := by
      have e : fderiv ℝ φ.toFun x = fderiv ℝ (fun y => ∑ j, ψ j y) x :=
        congrArg (fun F => fderiv ℝ F x) (funext hsum)
      change fderiv ℝ φ.toFun x (basisVec i) = _
      rw [e, fderiv_fun_sum (fun j _ => ((hψs j).differentiable (by simp)) x),
        _root_.sum_apply]
    simp only [vecDot, hder, Finset.mul_sum]
    exact Finset.sum_comm
  have hloc (j : t) := integral_flux_of_local hd (v (ivNearest (j.1 : Vec d))) (hv _) (hsol _)
    (hG _) (hψs j) (hψc j) (hψB j)
  rw [hflux]
  refine ⟨integrable_finsetSum _ fun j _ => (hloc j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (hloc j).1]
  exact Finset.sum_eq_zero fun j _ => (hloc j).2

/-- **`W^{1,2d}_loc` and the weak equation** (Section 15): there is a smallness
constant `c(d)` such that a continuous function solving `∇·(aᵗ∇g + g b) = 0` weakly in `H¹` on
every ball `B_{√d}(z)`, with `|a - Id| ≤ c` and `b ∈ L^{2d}_loc`, has a weak gradient
`Dg ∈ L^{2d}_loc(ℝ^d)` and solves the equation on `ℝ^d`. -/
theorem iv_regularity_of_local (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ (a : Vec d → Mat d) (b : Vec d → Vec d) (g : Vec d → ℝ),
        AEStronglyMeasurable a volume →
        (∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ) →
        (∀ s : Set (Vec d), Bornology.IsBounded s →
          ∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict s)) →
        Continuous g →
        (∀ z : Fin d → ℤ, ∃ v : H1Function (eBall (latticePoint z) (Real.sqrt d)),
          v.toFun = g ∧ IsWeakAdjointSol a b (eBall (latticePoint z) (Real.sqrt d)) v) →
        ∃ Dg : Vec d → Vec d, IsW1pLocWithGrad (2 * d : ℕ) g Dg ∧
          ∀ φ : WeakTestFunction (univ : Set (Vec d)),
            Integrable (fun x => vecDot (matVecMul (a x).transpose (Dg x) + g x • b x)
              (fun i => φ.partialDeriv i x)) ∧
            ∫ x, vecDot (matVecMul (a x).transpose (Dg x) + g x • b x)
              (fun i => φ.partialDeriv i x) = 0 := by
  obtain ⟨c, hc, hc', hregular⟩ :=
    UnitCore.exists_continuous_rep_of_small_local_perturbations d hd
  refine ⟨c, hc, hc', fun a b g ha hnear hb hg hlocal => ?_⟩
  choose v hv hsol using hlocal
  have hr := localFactor_radius_pos hd
  have hBo (z : Fin d → ℤ) : IsOpen (eBall (latticePoint z) (Real.sqrt d)) :=
    localFactor_isOpen_eBall _ hr
  have hBb (z : Fin d → ℤ) : Bornology.IsBounded (eBall (latticePoint z) (Real.sqrt d)) :=
    localFactor_isBounded_eBall _ hr
  -- the regularity on each ball
  have hreg (z : Fin d → ℤ) : ∀ K : Set (Vec d), IsCompact K →
      K ⊆ eBall (latticePoint z) (Real.sqrt d) → ∀ i : Fin d,
        MemLp (fun x => (v z).grad x i) (2 * d : ℕ) (volume.restrict K) := by
    have htop : MemLp (v z).toFun ∞ (volumeOn (eBall (latticePoint z) (Real.sqrt d))) := by
      obtain ⟨C, hC⟩ := (hBb z).isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
      rw [hv z]
      exact memLp_top_of_bound hg.aestronglyMeasurable C
        ((ae_restrict_mem (hBo z).measurableSet).mono fun x hx => hC x (subset_closure hx))
    obtain ⟨w, -, hwg, -, -, hwLp⟩ := hregular _ (hBo z) (hBb z) a b ha.restrict
      (hb _ (hBb z))
      (fun x hx => by
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hBo z) x hx
        have hsub' : euclideanBall x ε ⊆ eBall (latticePoint z) (Real.sqrt d) := fun y hy =>
          hsub <| by
            rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hε] at hy
            rw [Metric.mem_ball, dist_pi_lt_iff hε]
            intro i
            rw [Real.dist_eq]
            exact (abs_apply_le_vecEuclideanNorm (y - x) i).trans_lt hy
        refine ⟨ε, 1, hε, one_pos, hsub', 0, by rw [Matrix.transpose_zero, neg_zero], ?_⟩
        filter_upwards [ae_restrict_of_ae (s := euclideanBall x ε) hnear] with y hy ξ
        rw [one_smul, add_zero, mul_one]
        exact hy ξ)
      (v z) htop ((UnitCore.to_divergence_form (hsol z)).toIsWeakDivergenceFormSolutionOn (hBo z))
    intro K hK hKB i
    rw [← hwg]
    exact hwLp K hK hKB i
  -- the glued gradient
  let G : Vec d → Vec d := fun x => (v (ivNearest x)).grad x
  have hagree (z w : Fin d → ℤ) :
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∈ eBall (latticePoint z) (Real.sqrt d) ∩ eBall (latticePoint w) (Real.sqrt d) →
          (v z).grad x = (v w).grad x := by
    have hV := (hBo z).inter (hBo w)
    have hi (i : Fin d) : ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∈ eBall (latticePoint z) (Real.sqrt d) ∩ eBall (latticePoint w) (Real.sqrt d) →
          (v z).grad x i = (v w).grad x i := by
      have hl (y : Fin d → ℤ) (hsub : eBall (latticePoint z) (Real.sqrt d) ∩
            eBall (latticePoint w) (Real.sqrt d) ⊆ eBall (latticePoint y) (Real.sqrt d)) :
          LocallyIntegrableOn (fun x => (v y).grad x i)
            (eBall (latticePoint z) (Real.sqrt d) ∩ eBall (latticePoint w) (Real.sqrt d))
            volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict
          ((((v y).gradMemL2 i).mono_measure
            (Measure.restrict_mono_set volume hsub)).locallyIntegrable (by norm_num))
      have h1 := ((v z).hasWeakGradient.restrict hV inter_subset_left) i
      have h2 := ((v w).hasWeakGradient.restrict hV inter_subset_right) i
      rw [hv z] at h1
      rw [hv w] at h2
      have h := HasWeakPartialDerivOn.ae_eq hV (hl z inter_subset_left) (hl w inter_subset_right)
        h1 h2
      exact (ae_restrict_iff' hV.measurableSet).mp h
    filter_upwards [ae_all_iff.mpr hi] with x hx hxV
    exact funext fun i => hx i hxV
  have hG (w : Fin d → ℤ) :
      G =ᵐ[volume.restrict (eBall (latticePoint w) (Real.sqrt d))] (v w).grad := by
    refine (ae_restrict_iff' (hBo w).measurableSet).mpr ?_
    filter_upwards [ae_all_iff.mpr fun z => hagree z w] with x hx hxw
    exact hx (ivNearest x) ⟨closedBall_subset_eBall hd _
      (Metric.ball_subset_closedBall (mem_ball_nearest x)), hxw⟩
  -- integrability of the glued gradient
  have hGLp (K : Set (Vec d)) (hK : IsCompact K) (i : Fin d) :
      MemLp (fun x => G x i) (2 * d : ℕ) (volume.restrict K) := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
    have h : MemLpOn (Metric.ball (0 : Vec d) R) (2 * d : ℕ) (fun x => G x i) := by
      refine Neumann.memLpOn_of_local_on_closure Metric.isOpen_ball Metric.isBounded_ball
        fun x _ => ⟨Metric.ball (latticePoint (ivNearest x)) (3 / 4), Metric.isOpen_ball,
          mem_ball_nearest x, ?_⟩
      have hsub := closedBall_subset_eBall hd (latticePoint (ivNearest x))
      have h1 := hreg (ivNearest x) _ (isCompact_closedBall _ _) hsub i
      have h2 : MemLp (fun y => G y i) (2 * d : ℕ)
          (volume.restrict (Metric.closedBall (latticePoint (ivNearest x)) (3 / 4))) :=
        h1.ae_eq ((ae_restrict_of_ae_restrict_of_subset hsub (hG _)).mono fun y hy =>
          (congrFun hy i).symm)
      exact h2.mono_measure (Measure.restrict_mono_set volume
        (inter_subset_right.trans Metric.ball_subset_closedBall))
    exact h.mono_measure (Measure.restrict_mono_set volume hR)
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hgrad : HasWeakGradientOn univ g G := by
    refine PDE.Ch4Infra.hasWeakGradientOn_of_local isOpen_univ
      (hg.locallyIntegrable.locallyIntegrableOn _) (fun i => ?_) fun x _ => ?_
    · refine (locallyIntegrable_iff.mpr fun K hK => ?_).locallyIntegrableOn _
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact (hGLp K hK i).integrable hp
    · refine ⟨eBall (latticePoint (ivNearest x)) (Real.sqrt d), hBo _,
        closedBall_subset_eBall hd _ (Metric.ball_subset_closedBall (mem_ball_nearest x)),
        subset_univ _, fun i => ?_⟩
      have h := (v (ivNearest x)).hasWeakGradient i
      rw [hv] at h
      intro φ hφ hφc hφs
      rw [h φ hφ hφc hφs]
      refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [hG (ivNearest x)] with y hy
      rw [hy]
  refine ⟨G, ⟨?_, hgrad, hGLp⟩, global_equation hd v hv hsol hG⟩
  intro V hV hVc _
  have hVsub : V ⊆ closure V := subset_closure
  have : IsFiniteMeasure (volume.restrict (closure V)) :=
    isFiniteMeasure_restrict.mpr hVc.measure_lt_top.ne
  have hgLp : MemLp g (2 * d : ℕ) (volume.restrict (closure V)) := by
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem isClosed_closure.measurableSet).mono hC)
  exact ⟨⟨g, G, hgLp.mono_measure (Measure.restrict_mono_set volume hVsub),
    fun i => (hGLp _ hVc i).mono_measure (Measure.restrict_mono_set volume hVsub),
    hgrad.restrict hV (subset_univ _)⟩, Eventually.of_forall fun _ => rfl⟩

end IsotropicDrift.Construction.StructureIV

end

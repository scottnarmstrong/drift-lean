/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.WellPosed
import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import PDEFoundation.PDE.DirichletGradientConvergence
import Mathlib.Tactic.Linarith

/-!
# Convergence of the physical flux and drift pairings

Dominated convergence for bounded diffusion matrices and norm convergence
for the drift pairing.
-/

public section

open PDE MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift
open scoped RoughDrift

noncomputable section

variable {d : ℕ} {U : Set (Vec d)} {κ M : ℝ}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem nativeRepresentative_toLp (G : HilbertVectorLp U 2) :
    (nativeRepresentative_memVectorL2On G).toHilbertVectorLp = G := by
  apply Lp.ext
  filter_upwards [(nativeRepresentative_memVectorL2On G).coeFn_toHilbertVectorLp] with x hx
  simpa only [nativeRepresentative, toHilbertVecField, Vec.toHilbertVec_toVec] using hx

private theorem ae_isMatrixPerturbationLE_of_elliptic {a : CoeffField d}
    (ha : IsBoundedCoercive a U κ M) :
    ∀ᵐ x ∂volumeOn U, IsMatrixPerturbationLE (M + 1) (a x) (1 : Mat d) := by
  classical
  filter_upwards [ha.bound] with x hA ξ
  have he : matVecMul (a x - 1) ξ = matVecMul (a x) ξ - ξ := by
    change (a x - 1).mulVec ξ = (a x).mulVec ξ - ξ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he, sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg, add_mul, one_mul]
  exact add_le_add_left (hA ξ) _

private theorem matVecMul_sub_coeff (A B : Mat d) (x : Vec d) :
    matVecMul (A - B) x = matVecMul A x - matVecMul B x :=
  Matrix.sub_mulVec A B x

/-- Diffusion of a fixed energy gradient converges strongly in vector `L²`
by the common coefficient bound and entrywise almost-everywhere convergence -/
theorem tendsto_diffuseGradient_of_ae {a : CoeffField d} {aSeq : ℕ → CoeffField d}
    (ha : IsBoundedCoercive a U κ M)
    (haSeq : ∀ n, IsBoundedCoercive (aSeq n) U κ M)
    (hconv : ∀ i j, ∀ᵐ x ∂volumeOn U,
      Tendsto (fun n => aSeq n x i j) atTop (𝓝 (a x i j)))
    (G : HilbertVectorLp U 2) :
    Tendsto (fun n => diffuseGradient (haSeq n) G) atTop
      (𝓝 (diffuseGradient ha G)) := by
  let g := nativeRepresentative G
  let hg := nativeRepresentative_memVectorL2On G
  have hstrong := tendsto_eLpNorm_matrix_sub_mulVec_zero_of_ae hg
    (show 0 ≤ M + 1 by linarith only [ha.bound_nonneg]) (fun n i j => (haSeq n).meas i j |>.aemeasurable)
    (fun i j => (ha.meas i j).aemeasurable)
    (fun n => ae_isMatrixPerturbationLE_of_elliptic (haSeq n))
    (ae_isMatrixPerturbationLE_of_elliptic ha) hconv
  let q := fun x => matVecMul (a x) (g x)
  let qn := fun n x => matVecMul (aSeq n x) (g x)
  let hq : MemVectorL2On U q := ha.memVectorL2On_matVecMul hg
  let hqn (n : ℕ) : MemVectorL2On U (qn n) := (haSeq n).memVectorL2On_matVecMul hg
  let hdiff (n : ℕ) := vectorDifferenceMemL2 (qn n) q (hqn n) hq
  have he (n : ℕ) :
      diffuseGradient (haSeq n) G - diffuseGradient ha G =
        (hdiff n).toHilbertVectorLp := by
    rw [← nativeRepresentative_toLp G, diffuseGradient_toHilbertVectorLp,
      diffuseGradient_toHilbertVectorLp]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hqn n).toHilbertVectorLp hq.toHilbertVectorLp,
      (hqn n).coeFn_toHilbertVectorLp, hq.coeFn_toHilbertVectorLp,
      (hdiff n).coeFn_toHilbertVectorLp] with x hsub hn h0 hdiffx
    change ((hqn n).toHilbertVectorLp - hq.toHilbertVectorLp) x = _
    rw [hsub, Pi.sub_apply, hn, h0, hdiffx]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [he, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
  simp only [matVecMul_sub_coeff] at hstrong
  simpa only [q, qn, g, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong

private theorem norm_diffuseGradient_le {a : CoeffField d} (ha : IsBoundedCoercive a U κ M) :
    ‖diffuseGradient ha‖ ≤ M := by
  apply opNorm_le_bound _ ha.bound_nonneg
  intro G
  let hG := nativeRepresentative_memVectorL2On G
  have hGN : hG.toHilbertVectorLp = G := nativeRepresentative_toLp G
  rw [← hGN, diffuseGradient_toHilbertVectorLp, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
    GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
  let N : Vec d → ℝ := fun x => vecEuclideanNorm (nativeRepresentative G x)
  have hm := eLpNorm_mono_ae_real (p := 2)
    (ha.memVectorL2On_matVecMul hG).memLp_vecEuclideanNorm.aestronglyMeasurable
    (g := M • N) (ha.bound.mono fun x hx => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact hx _)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha.bound_nonneg] at hm
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.memLp_vecEuclideanNorm.eLpNorm_ne_top) hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.bound_nonneg] using ht

/-- The principal functional is uniformly bounded on the coefficient class. -/
theorem norm_principalIntoDual_le (hU : IsOpen U)
    {a : CoeffField d} (ha : IsBoundedCoercive a U κ M) :
    ‖principalIntoDual hU ha‖ ≤ ‖fluxIntoDual hU‖ * M :=
  (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (norm_diffuseGradient_le ha) (norm_nonneg _))

/-- Principal dual functionals converge on each fixed energy gradient -/
theorem tendsto_principalIntoDual_of_ae {a : CoeffField d} {aSeq : ℕ → CoeffField d}
    (hU : IsOpen U) (ha : IsBoundedCoercive a U κ M)
    (haSeq : ∀ n, IsBoundedCoercive (aSeq n) U κ M)
    (hconv : ∀ i j, ∀ᵐ x ∂volumeOn U,
      Tendsto (fun n => aSeq n x i j) atTop (𝓝 (a x i j)))
    (G : HilbertVectorLp U 2) :
    Tendsto (fun n => principalIntoDual hU (haSeq n) G) atTop
      (𝓝 (principalIntoDual hU ha G)) :=
  ((fluxIntoDual hU).continuous.tendsto _).comp
    (tendsto_diffuseGradient_of_ae ha haSeq hconv G)

private theorem memDriftLpOn_sub {b b' : Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hb' : MemDriftLpOn U b') :
    MemDriftLpOn U (b - b') := by
  have hsm := hb.1.sub hb'.1
  refine ⟨hsm, (hb.2.add hb'.2).mono ?_ ?_⟩
  · exact aestronglyMeasurable_vecEuclideanNorm_of_coord fun i =>
      (continuous_apply i).comp_aestronglyMeasurable hsm
  · filter_upwards with x
    have hle : vecEuclideanNorm (b x - b' x) ≤
        vecEuclideanNorm (b x) + vecEuclideanNorm (b' x) := by
      simpa only [sub_eq_add_neg, vecEuclideanNorm_neg] using
        vecEuclideanNorm_add_le (b x) (-b' x)
    simpa only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (vecEuclideanNorm_nonneg _),
      abs_of_nonneg (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
      using hle

private theorem vecDot_sub_left (u v g : Vec d) :
    vecDot (u - v) g = vecDot u g - vecDot v g := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dotDriftCLM_sub (hd : 3 ≤ d) {b b' : Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hb' : MemDriftLpOn U b') :
    let _ := fact_productExponent hd
    dotDriftCLM hd hb - dotDriftCLM hd hb' = dotDriftCLM hd (memDriftLpOn_sub hb hb') := by
  let := fact_productExponent hd
  let hab := memDriftLpOn_sub hb hb'
  ext G : 1
  apply Lp.ext
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (dotDriftCLM hd hb G) (dotDriftCLM hd hb' G),
    coeFn_dotDriftCLM hd hb G, coeFn_dotDriftCLM hd hb' G, coeFn_dotDriftCLM hd hab G]
    with x hs hx hy hz
  rw [hs, hz, Pi.sub_apply, hx, hy]
  exact (vecDot_sub_left (b x) (b' x) (nativeRepresentative G x)).symm

/-- The drift difference estimate is uniform on the energy gradient space -/
theorem norm_driftIntoDual_sub_le (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    {b b' : Vec d → Vec d} (hb : MemDriftLpOn U b) (hb' : MemDriftLpOn U b') :
    let _ := fact_productExponent hd
    ‖driftIntoDual hd hU hUB hb - driftIntoDual hd hU hUB hb'‖ ≤
      ‖driftTestPairing hd hU hUB‖ *
        (eLpNorm (fun x => vecEuclideanNorm (b x - b' x)) (driftExponent d) (volumeOn U)).toReal := by
  let := fact_productExponent hd
  let hab := memDriftLpOn_sub hb hb'
  have he := dotDriftCLM_sub hd hb hb'
  have he' : driftIntoDual hd hU hUB hb - driftIntoDual hd hU hUB hb' =
      (driftTestPairing hd hU hUB).comp (dotDriftCLM hd hab) := by
    ext G : 1
    simp only [driftIntoDual, sub_apply, comp_apply, ← he, map_sub]
  rw [he']
  apply (opNorm_comp_le _ _).trans
  exact mul_le_mul_of_nonneg_left (norm_dotDriftCLM_le hd hab) (norm_nonneg _)

/-- Strong `L^{2d}` convergence of the drift implies operator-norm
convergence of the drift form even on nonzero-trace lifts -/
theorem tendsto_driftIntoDual_of_eLpNorm (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    {b : Vec d → Vec d} {bSeq : ℕ → Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hbSeq : ∀ n, MemDriftLpOn U (bSeq n))
    (hconv : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => driftIntoDual hd hU hUB (hbSeq n)) atTop
      (𝓝 (driftIntoDual hd hU hUB hb)) := by
  let := fact_productExponent hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  apply tendsto_const_nhds.squeeze _ (fun _ => norm_nonneg _)
    (fun n => norm_driftIntoDual_sub_le hd hU hUB (hbSeq n) hb)
  simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
    hr.const_mul ‖driftTestPairing hd hU hUB‖

/-- Strong drift convergence on the zero-trace graph in operator norm -/
theorem tendsto_driftForm_of_eLpNorm (hd : 3 ≤ d) (hU : IsOpen U) (hUB : Bornology.IsBounded U)
    {b : Vec d → Vec d} {bSeq : ℕ → Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hbSeq : ∀ n, MemDriftLpOn U (bSeq n))
    (hconv : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => driftForm hd hU hUB (hbSeq n)) atTop (𝓝 (driftForm hd hU hUB hb)) := by
  let V := Rellich.H10HilbertGraph hU
  let pre := (compL ℝ V (HilbertVectorLp U 2) (V →L[ℝ] ℝ)).flip (h10Gradient hU)
  exact (pre.continuous.tendsto (driftIntoDual hd hU hUB hb)).comp
    (tendsto_driftIntoDual_of_eLpNorm hd hU hUB hb hbSeq hconv)

/-- A rough drift on a bounded set can be used as a vector (L^2) flux. -/
theorem memVectorL2On_of_memDriftLpOn (hd : 3 ≤ d) (hUb : Bornology.IsBounded U)
    {b : Vec d → Vec d} (hb : MemDriftLpOn U b) : MemVectorL2On U b := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have h1 : MemLp (fun _ : Vec d => (1 : ℝ)) (testExponent d) (volumeOn U) := memLp_const 1
  simpa only [one_smul] using memVectorL2On_smul_drift hd hb h1

/-- The drifts converge also as energy fluxes. -/
theorem tendsto_drift_toHilbertVectorLp (hd : 3 ≤ d) (hUb : Bornology.IsBounded U)
    {b : Vec d → Vec d} {bSeq : ℕ → Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hbSeq : ∀ n, MemDriftLpOn U (bSeq n))
    (hconv : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => (memVectorL2On_of_memDriftLpOn hd hUb (hbSeq n)).toHilbertVectorLp)
      atTop (𝓝 (memVectorL2On_of_memDriftLpOn hd hUb hb).toHilbertVectorLp) := by
  let μ := volumeOn U
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let h0 := memVectorL2On_of_memDriftLpOn hd hUb hb
  let hs := fun n => memVectorL2On_of_memDriftLpOn hd hUb (hbSeq n)
  let hdiff := fun n => vectorDifferenceMemL2 (bSeq n) b (hs n) h0
  have hnorm (n : ℕ) :
      (hs n).toHilbertVectorLp - h0.toHilbertVectorLp = (hdiff n).toHilbertVectorLp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hs n).toHilbertVectorLp h0.toHilbertVectorLp,
      (hs n).coeFn_toHilbertVectorLp, h0.coeFn_toHilbertVectorLp,
      (hdiff n).coeFn_toHilbertVectorLp] with x hsub hn h0' hdif
    rw [hsub, Pi.sub_apply, hn, h0', hdif]
    rfl
  have hp : (2 : ℝ≥0∞) ≤ driftExponent d := by
    rw [driftExponent, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd']
  let r := 1 / (2 : ℝ≥0∞).toReal - 1 / (driftExponent d).toReal
  have hC : μ Set.univ ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
      (ENNReal.toReal_mono (by rw [driftExponent]; exact ENNReal.ofReal_ne_top) hp))) (measure_ne_top μ Set.univ)
  have hlim : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x)) 2 μ)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze (h := fun n =>
      eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x)) (driftExponent d) μ *
        μ Set.univ ^ r) ?_ (fun _ => bot_le) (fun n => ?_)
    · simpa only [zero_mul] using ENNReal.Tendsto.mul_const hconv (Or.inr hC)
    · exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
        (memDriftLpOn_sub (hbSeq n) hb).2.aestronglyMeasurable
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [hnorm, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- The full physical operator converges on each fixed energy gradient,
in particular the gradient of the boundary lift -/
theorem tendsto_physicalIntoDual_of_coefficients (hd : 3 ≤ d) (hU : IsOpen U)
    (hUB : Bornology.IsBounded U)
    {a : CoeffField d} {aSeq : ℕ → CoeffField d}
    (ha : IsBoundedCoercive a U κ M) (haSeq : ∀ n, IsBoundedCoercive (aSeq n) U κ M)
    {b : Vec d → Vec d} {bSeq : ℕ → Vec d → Vec d}
    (hb : MemDriftLpOn U b) (hbSeq : ∀ n, MemDriftLpOn U (bSeq n))
    (haConv : ∀ i j, ∀ᵐ x ∂volumeOn U,
      Tendsto (fun n => aSeq n x i j) atTop (𝓝 (a x i j)))
    (hbConv : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (bSeq n x - b x))
      (driftExponent d) (volumeOn U)) atTop (𝓝 0))
    (G : HilbertVectorLp U 2) :
    Tendsto (fun n => physicalIntoDual hd hU hUB (haSeq n) (hbSeq n) G) atTop
      (𝓝 (physicalIntoDual hd hU hUB ha hb G)) := by
  let L := Rellich.H10HilbertGraph hU →L[ℝ] ℝ
  have hdG : Tendsto (fun n => driftIntoDual hd hU hUB (hbSeq n) G) atTop
      (𝓝 (driftIntoDual hd hU hUB hb G)) :=
    ((ContinuousLinearMap.apply ℝ L G).continuous.tendsto
      (driftIntoDual hd hU hUB hb)).comp
      (tendsto_driftIntoDual_of_eLpNorm hd hU hUB hb hbSeq hbConv)
  exact (tendsto_principalIntoDual_of_ae hU ha haSeq haConv G).add hdG

end

end IsotropicDrift.Foundations.SolutionOperators

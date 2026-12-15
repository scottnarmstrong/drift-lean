/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.LocalSecondOrder
public import IsotropicDrift.Foundations.Neumann.CollarPoisson
public import IsotropicDrift.Foundations.Neumann.FiniteSobolevCover
import PDEFoundation.Sobolev.H1.GradientLpUpgrade

/-!
# Scalar regularity in neighborhoods of the round shell

The interior estimate and its reflected counterpart both yield weak
second derivatives in (L^p) on open sets covering the shell.
-/

public section

open MeasureTheory PDE Set Filter Metric
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem exists_euclideanBall_inside {U : Set (Vec d)} (ho : IsOpen U)
    {x : Vec d} (hx : x ∈ U) : ∃ R : ℝ, 0 < R ∧ euclideanBall x R ⊆ U := by
  obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨R, hR, fun y hy => hB ?_⟩
  rw [mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm _).trans_lt ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy)

private theorem reflectedFlux_zero (r a : ℝ) (b : Bool) :
    reflectedFlux r a b (0 : Vec d → Vec d) = 0 := by
  have hz : (fun y : Vec d => (inversionFactor r y) ^ (d - 2) •
       pullbackGradient (sphereInversion r) (0 : Vec d → Vec d) y) = 0 := by
    funext y
    have h : pullbackGradient (sphereInversion r) (0 : Vec d → Vec d) y = 0 := by
      ext i
      simp [pullbackGradient, vecDot]
    rw [h, smul_zero, Pi.zero_apply]
  rw [reflectedFlux, hz, indicator_zero', indicator_zero', add_zero]

/-- A Sobolev patch carries the potential and all its first derivatives
on one round neighborhood. On the physical portion, each representative
agrees almost everywhere with the corresponding energy representative. -/
def HasScalarSobolevPatchAt {Ω : Set (Vec d)} (u : H1Function Ω) (p : ℝ≥0∞) (x : Vec d) : Prop :=
  ∃ R : ℝ, 0 < R ∧
    (∃ v : W1pFunction (euclideanBall x R) p, v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] u.toFun) ∧
    ∀ i : Fin d, ∃ v : W1pFunction (euclideanBall x R) p,
      v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] (fun y => u.grad y i)

/-- The patch contains a round neighborhood for its scalar value. -/
theorem HasScalarSobolevPatchAt.value {Ω : Set (Vec d)} {u : H1Function Ω} {p : ℝ≥0∞} {x : Vec d}
    (h : HasScalarSobolevPatchAt u p x) :
    ∃ R : ℝ, 0 < R ∧ ∃ v : W1pFunction (euclideanBall x R) p,
      v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] u.toFun := by
  obtain ⟨r, hr, hv, _⟩ := h
  exact ⟨r, hr, hv⟩

/-- The patch contains a round neighborhood for each gradient coordinate. -/
theorem HasScalarSobolevPatchAt.coordinate {Ω : Set (Vec d)} {u : H1Function Ω} {p : ℝ≥0∞} {x : Vec d}
    (h : HasScalarSobolevPatchAt u p x) (i : Fin d) :
    ∃ R : ℝ, 0 < R ∧ ∃ v : W1pFunction (euclideanBall x R) p,
      v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] (fun y => u.grad y i) := by
  obtain ⟨r, hr, _, hD⟩ := h
  exact ⟨r, hr, hD i⟩

/-- At interior points, every component of the scalar Neumann gradient
belongs locally to (W^{1,p}). -/
theorem IsWeakSolution.hasScalarSobolevPatchAt_of_mem
    (hd : 2 ≤ d) {Ω : Set (Vec d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H1Function Ω} {f : Vec d → ℝ} (hu : IsWeakSolution u f 0)
    {p : ℝ} (hp : 2 ≤ p) (hf : MemLp f (ENNReal.ofReal p) (volumeOn Ω)) {x : Vec d} (hx : x ∈ Ω)
    : HasScalarSobolevPatchAt u (ENNReal.ofReal p) x := by
  obtain ⟨R, hR, hsub⟩ := exists_euclideanBall_inside ho hx
  have hw := (hu.to_identity_divergence_form ho hb).restrict ho (isOpen_euclideanBall ..) hsub
  rw [neg_zero] at hw
  have hwp := isWeakPoissonOn_of_identity_divergenceForm hw
  have hW := hwp.exists_coordinate_w1p_on_halfBall hd hR hp (memLpOn_mono hsub hf)
  let B := euclideanBall x (R/2)
  have hR₀ : 0 < R/2 := by positivity
  have hB := isOpenBoundedConvexDomain_euclideanBall x hR₀
  let v := u.restrict hB.isOpen ((euclideanBall_mono hR₀.le (by linarith : R/2 ≤ R)).trans hsub)
  have hv : GradMemLpOn B (ENNReal.ofReal p) v.grad := by
    intro j
    obtain ⟨w, hwEq⟩ := hW j
    exact w.memLp.ae_eq hwEq
  let w := v.toW1pOfGradMemLp (by omega : 0 < d) hB (volume_euclideanBall_pos x hR₀) p hp hv
  refine ⟨R/2, hR₀, ⟨w, Filter.EventuallyEq.rfl⟩, fun i => ?_⟩
  obtain ⟨D, hD⟩ := hW i
  exact ⟨D, hD.filter_mono (ae_mono (Measure.restrict_mono_set _ inter_subset_right))⟩

/-- At either round wall, the same (W^{1,p}) membership of coordinate
derivatives follows by reflecting a scalar Neumann solution. -/
theorem IsWeakSolution.hasScalarSobolevPatchAt_of_sphere_wall
    (hd : 2 ≤ d) {Ω : Set (Vec d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H1Function Ω} {f : Vec d → ℝ} (hu : IsWeakSolution u f 0)
    {p : ℝ} (hp : 2 ≤ p) (hf : MemLp f (ENNReal.ofReal p) (volumeOn Ω))
    {r l R : ℝ} (hr : 0 < r) (hl : l < r) (hR : r < R)
    (b : Bool) (hside : ∀ a : ℝ, 0 < a → l < a → a < r → r ^ 2 / a < R →
      signedSphereSide b r a true = Ω ∩ sphereCollar r a)
    {x : Vec d} (hx : vecEuclideanNorm x = r) :
    HasScalarSobolevPatchAt u (ENNReal.ofReal p) x := by
  obtain ⟨a, ha, hal, har, har', _⟩ :=
    exists_sphereCollar_small_perturbation (d := d) hr hl hR zero_lt_one
  let U := sphereCollar (d := d) r a
  let V := signedSphereSide (d := d) b r a true
  have hV : V = Ω ∩ U := hside a ha hal har har'
  have hVsub : V ⊆ Ω := hV ▸ inter_subset_left
  have hU : IsOpen U := isOpen_roundAnnulus ..
  have htop : 0 < r ^ 2 / a := div_pos (sq_pos_of_pos hr) ha
  have hUb : Bornology.IsBounded U :=
    (isOpenBoundedConvexDomain_euclideanBall _ htop).isBoundedDomain.isBounded.subset
      (roundAnnulus_subset_ball 0 a htop)
  obtain ⟨w, hEqVal, hEq, hw⟩ := hu.exists_reflected_equation hd ha har b ho hb hV
  rw [reflectedFlux_zero, neg_zero] at hw
  let s := reflectedSource r a b f
  have hs : MemLp s (ENNReal.ofReal p) (volumeOn U) :=
    memLp_reflectedSource ha har (memLpOn_mono hVsub hf)
  have hs₂ : MemLp s 2 (volumeOn U) :=
    memLp_reflectedSource ha har (memLpOn_mono hVsub hu.1)
  let g := collarPoissonSource r a b s w.grad
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hg₂ : MemLp g 2 (volumeOn U) :=
    memLp_collarPoissonSource ha b hU.measurableSet Subset.rfl hUb hs₂ w.gradMemL2
  have hwP : IsWeakPoissonOn w g := isWeakPoissonOn_of_reflectedCoeff ha har b hUb hs₂ hw
  have hxU : x ∈ U := by
    change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < r ^ 2 / a
    rw [sub_zero, hx]
    exact ⟨har, (lt_div_iff₀ ha).2 (by
      nlinarith only [mul_lt_mul_of_pos_left har hr])⟩
  obtain ⟨R', hR', hsub⟩ := exists_euclideanBall_inside hU hxU
  have hWR := hwP.restrict hg₂ hU (isOpen_euclideanBall ..) hsub
  have hData (ρ t : ℝ) (_hρ : 0 < ρ) (hρR : ρ ≤ R') (ht : 2 ≤ t) (htp : t ≤ p)
      (hG : GradMemLpOn (euclideanBall x ρ) (ENNReal.ofReal t) w.grad) :
      MemLp g (ENNReal.ofReal t) (volumeOn (euclideanBall x ρ)) := by
    have hB := isOpenBoundedConvexDomain_euclideanBall x _hρ
    let : IsFiniteMeasure (volumeOn (euclideanBall x ρ)) := hB.isBoundedDomain.isFiniteMeasure_volumeOn
    let : Fact (1 ≤ ENNReal.ofReal t) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ t by linarith)⟩
    have hBU := (euclideanBall_mono _hρ.le hρR (x₀ := x)).trans hsub
    exact memLp_collarPoissonSource ha b hB.isOpen.measurableSet hBU hB.isBoundedDomain.isBounded
      ((memLpOn_mono hBU hs).mono_exponent (ENNReal.ofReal_le_ofReal htp)) hG
  obtain ⟨ρ, hρ, hρR, hW⟩ := hWR.exists_coordinate_w1p_on_smaller_ball hd hR' hp hData
  let B := euclideanBall x ρ
  have hBo : IsOpen B := isOpen_euclideanBall ..
  have hBU : B ⊆ U := (euclideanBall_mono hρ.le hρR (x₀ := x)).trans hsub
  have hB := isOpenBoundedConvexDomain_euclideanBall x hρ
  let wB := w.restrict hBo hBU
  have hG : GradMemLpOn B (ENNReal.ofReal p) wB.grad := by
    intro j
    obtain ⟨D, hD⟩ := hW j
    exact D.memLp.ae_eq hD
  let wₚ := wB.toW1pOfGradMemLp (by omega : 0 < d) hB (volume_euclideanBall_pos x hρ) p hp hG
  have hAE : ∀ᵐ y ∂volumeOn (Ω ∩ B), y ∈ V :=
    (ae_restrict_mem (ho.inter hBo).measurableSet).mono fun y hy => hV ▸ ⟨hy.1, hBU hy.2⟩
  refine ⟨ρ, hρ, ⟨wₚ, hAE.mono fun y hy => hEqVal hy⟩, fun i => ?_⟩
  obtain ⟨v, hv⟩ := hW i
  have he : v.toFun =ᵐ[volumeOn (Ω ∩ B)] (fun y => u.grad y i) := by
    filter_upwards [ae_restrict_mem (ho.inter hBo).measurableSet,
      hv.filter_mono (ae_mono (Measure.restrict_mono_set _ inter_subset_right))] with y hy hEqV
    have hyV : y ∈ V := hV ▸ ⟨hy.1, hBU hy.2⟩
    exact hEqV.trans (congrFun (hEq hyV) i)
  exact ⟨v, he⟩

/-- Restrict an interior or reflected Sobolev representative to the
physical part of its round neighborhood. -/
theorem exists_local_memW1p_of_coordinate_ball
    {Ω : Set (Vec d)} (ho : IsOpen Ω) {p : ℝ≥0∞} {x : Vec d} {g : Vec d → ℝ}
    (h : ∃ R : ℝ, 0 < R ∧ ∃ v : W1pFunction (euclideanBall x R) p,
      v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] g) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ MemW1p (Ω ∩ V) p g := by
  obtain ⟨R, hR, v, he⟩ := h
  let V := euclideanBall x R
  have hVo : IsOpen V := isOpen_euclideanBall ..
  let w := v.restrict (ho.inter hVo) inter_subset_right
  exact ⟨V, hVo, center_mem_euclideanBall x hR,
    ⟨w1pOfAeEq w he, w1pOfAeEq_toFun w he⟩⟩

/-- A ball carrying the interior or reflected derivative also gives the
subcritical Sobolev gain on its physical portion. -/
theorem exists_local_memLp_conjugate_of_coordinate_ball
    (hd : 2 ≤ d) {Ω : Set (Vec d)} {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {x : Vec d} {g : Vec d → ℝ}
    (h : ∃ R : ℝ, 0 < R ∧ ∃ v : W1pFunction (euclideanBall x R) (ENNReal.ofReal p),
      v.toFun =ᵐ[volumeOn (Ω ∩ euclideanBall x R)] g) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      MemLp g (ENNReal.ofReal (sobolevConjugate d p)) (volumeOn (Ω ∩ V)) := by
  obtain ⟨R, hR, v, he⟩ := h
  have hv := W1pFunction.memLp_sobolevConjugate_on_ball hd hR hp hpd v
  exact ⟨euclideanBall x R, isOpen_euclideanBall .., center_mem_euclideanBall x hR,
    (memLpOn_mono inter_subset_right hv).ae_eq he⟩

end IsotropicDrift.Foundations.Neumann

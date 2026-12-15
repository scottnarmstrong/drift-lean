/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ReflectedEquation
public import IsotropicDrift.Foundations.Neumann.CollarPerturbation
import EllipticRegularity.CalderonZygmund.IdentityBall
import PDEFoundation.Sobolev.H1.Smooth

/-!
# Interior and reflected boundary gradient integrability

Localizing the Neumann problem in Section 4 of an earlier version, gives
EllipticRegularityLean's perturbative interior estimate in ordinary balls both inside the
domain and across each curved wall.
-/

public section

open MeasureTheory PDE Set Filter Metric Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem gradMemLpOn_of_memLp_vecEuclideanNorm
    {U : Set (Vec d)} {p : ℝ≥0∞} {G : Vec d → Vec d}
    (hm : GradMemLpOn U 2 G)
    (h : MemLp (fun x => vecEuclideanNorm (G x)) p (volumeOn U)) :
    GradMemLpOn U p G := fun i =>
  h.mono' (hm i).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm (G x) i)

/-- EllipticRegularityLean's perturbative estimate upgrades the gradient on the half-ball
for any coefficient lying within a dimension- and exponent-specific
distance from the identity. -/
theorem exists_perturbation_for_gradMemLpOn_halfBall
    (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : Vec d) (R : ℝ) (_ : 0 < R) (A : CoeffField d),
      (∀ i j, AEMeasurable (fun y => A y i j) (volumeOn (euclideanBall x R))) →
      (∀ᵐ y ∂volumeOn (euclideanBall x R), IsMatrixPerturbationLE ε (A y) 1) →
      ∀ (v : H1Function (euclideanBall x R)) (F : Vec d → Vec d),
        GradMemLpOn (euclideanBall x R) (ENNReal.ofReal p) F →
        IsWeakDivergenceFormSolutionOn A (euclideanBall x R) v 0 F →
        GradMemLpOn (euclideanBall x (R/2)) (ENNReal.ofReal p) v.grad := by
  obtain ⟨C, hC, hCZ⟩ := exists_calderonZygmund_identity_ball_constants d hd
  let ε : ℝ := 1 / (C * p)
  refine ⟨ε, div_pos zero_lt_one (mul_pos (zero_lt_one.trans_le hC) (by linarith)), ?_⟩
  intro x R hR A hA hclose v F hF hsol
  obtain ⟨_, hg, _⟩ := hCZ p hp R hR x A hA hclose v F
    (fun i => (hF i).aestronglyMeasurable) hF.memLp_vecEuclideanNorm hsol
  exact gradMemLpOn_of_memLp_vecEuclideanNorm
    (gradMemLpOn_mono (euclideanBall_mono (by positivity) (show R/2 ≤ R by linarith)) v.gradMemL2) hg

/-- The Laplace Neumann identity restricts to the interior divergence-form
equation in EllipticRegularityLean's sign convention. -/
theorem IsWeakSolution.to_identity_divergence_form {Ω : Set (Vec d)}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H1Function Ω} {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : IsWeakSolution u f F) :
    IsWeakDivergenceFormSolutionOn (fun _ => (1 : Mat d)) Ω u f (-F) := by
  have hOne (x : Vec d) : matVecMul (1 : Mat d) (u.grad x) = u.grad x :=
    Matrix.one_mulVec _
  have hData : DivergenceFormL2DataOn (fun _ => (1 : Mat d)) Ω u f (-F) := by
    refine ⟨?_, hu.1, fun i => by
      change MemLpOn Ω 2 (-(fun x => F x i))
      exact (hu.2.1 i).neg⟩
    intro i
    simpa only [hOne] using u.gradMemL2 i
  intro φ
  let v : H1Function Ω := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨ho.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hb⟩
    (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ.toFun)
  refine ⟨hData.testable φ, ?_⟩
  have hDot (X Y : Vec d) : vecDot (-X) Y = -(vecDot X Y) := by
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  simp only [hOne, Pi.neg_apply, hDot, integral_neg, sub_neg_eq_add]
  exact hu.2.2 v

/-- Interior balls inside the domain give local gradient integrability
of a Neumann flux projection. -/
theorem IsWeakSolution.exists_local_gradMemLpOn_of_mem {Ω : Set (Vec d)}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H1Function Ω} {F : Vec d → Vec d} (hu : IsWeakSolution u 0 F)
    {p : ℝ} (hp : 2 ≤ p) (hF : GradMemLpOn Ω (ENNReal.ofReal p) F) {x : Vec d} (hx : x ∈ Ω) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      GradMemLpOn (Ω ∩ V) (ENNReal.ofReal p) u.grad := by
  by_cases hd : 0 < d
  swap
  · have he : d = 0 := by omega
    subst d
    exact ⟨Ω, ho, hx, fun i => Fin.elim0 i⟩
  obtain ⟨ε, hε, hCZ⟩ := exists_perturbation_for_gradMemLpOn_halfBall hd hp
  obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp ho x hx
  have hsub : euclideanBall x R ⊆ Ω := fun y hy => hB (by
    rw [mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy))
  have hW := (hu.to_identity_divergence_form ho hb).restrict ho (isOpen_euclideanBall _ _) hsub
  have hC : ∀ᵐ y ∂volumeOn (euclideanBall x R),
      IsMatrixPerturbationLE ε (1 : Mat d) 1 := Eventually.of_forall fun _ ξ => by
    change vecEuclideanNorm (((1 : Mat d) - 1).mulVec ξ) ≤ ε * vecEuclideanNorm ξ
    rw [sub_self, Matrix.zero_mulVec, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg hε.le (vecEuclideanNorm_nonneg _)
  have hF' : GradMemLpOn (euclideanBall x R) (ENNReal.ofReal p) (-F) := fun i => by
    change MemLpOn (euclideanBall x R) (ENNReal.ofReal p) (-(fun y => F y i))
    exact ((gradMemLpOn_mono hsub hF) i).neg
  have hP := hCZ x R hR (fun _ => 1) (fun _ _ => aemeasurable_const)
    hC _ _ hF' hW
  exact ⟨euclideanBall x (R/2), isOpen_euclideanBall _ _,
    (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).2 (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity),
    gradMemLpOn_mono inter_subset_right hP⟩

/-- On a sufficiently thin reflected collar, the half-ball estimate
upgrades the physical gradient up to the spherical boundary. -/
theorem IsWeakSolution.exists_local_gradMemLpOn_of_sphere_wall
    (hd : 2 ≤ d) {Ω : Set (Vec d)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H1Function Ω} {F : Vec d → Vec d} (hu : IsWeakSolution u 0 F)
    {p : ℝ} (hp : 2 ≤ p) (hF : GradMemLpOn Ω (ENNReal.ofReal p) F)
    {r l R : ℝ} (hr : 0 < r) (hl : l < r) (hR : r < R)
    (b : Bool) (hside : ∀ a : ℝ, 0 < a → l < a → a < r → r ^ 2 / a < R →
      signedSphereSide b r a true = Ω ∩ sphereCollar r a)
    {x : Vec d} (hx : vecEuclideanNorm x = r) :
    ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧
      GradMemLpOn (Ω ∩ V) (ENNReal.ofReal p) u.grad := by
  obtain ⟨ε, hε, hCZ⟩ := exists_perturbation_for_gradMemLpOn_halfBall (by omega : 0 < d) hp
  obtain ⟨a, ha, hal, har, har', hclose⟩ :=
    exists_sphereCollar_small_perturbation (d := d) hr hl hR hε
  let U := sphereCollar (d := d) r a
  let V := signedSphereSide (d := d) b r a true
  have hV : V = Ω ∩ U := hside a ha hal har har'
  have hU : IsOpen U := isOpen_roundAnnulus ..
  obtain ⟨w, _, hEq, hw⟩ := hu.exists_reflected_equation hd ha har b ho hb hV
  have h0 : reflectedSource r a b (0 : Vec d → ℝ) = 0 := by
    have he : (fun y : Vec d => (inversionFactor r y) ^ d * (0 : Vec d → ℝ) (sphereInversion r y)) =
        0 := by funext y; exact mul_zero _
    rw [reflectedSource, he, indicator_zero', indicator_zero', add_zero]
  rw [h0] at hw
  have hxU : x ∈ U := by
    change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < r ^ 2 / a
    rw [sub_zero, hx]
    exact ⟨har, (lt_div_iff₀ ha).2 (by
      nlinarith only [mul_lt_mul_of_pos_left har hr])⟩
  obtain ⟨s, hs, hB⟩ := Metric.isOpen_iff.mp hU x hxU
  have hsub : euclideanBall x s ⊆ U := fun y hy => hB (by
    rw [mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt ((mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hy))
  have hCZco : ∀ᵐ y ∂volumeOn (euclideanBall x s),
      IsMatrixPerturbationLE ε (reflectedCoeff d r a b y) 1 :=
    (ae_restrict_mem (isOpen_euclideanBall _ _).measurableSet).mono fun y hy => hclose b y (hsub hy)
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  have hF' : GradMemLpOn V (ENNReal.ofReal p) F := gradMemLpOn_mono (hV ▸ inter_subset_left) hF
  have hFR := gradMemLpOn_mono hsub (gradMemLpOn_reflectedFlux ha har hF')
  have hNeg : GradMemLpOn (euclideanBall x s) (ENNReal.ofReal p) (-reflectedFlux r a b F) :=
    fun i => by
      change MemLpOn (euclideanBall x s) (ENNReal.ofReal p)
        (-(fun y => reflectedFlux r a b F y i))
      exact (hFR i).neg
  have hG := hCZ x s hs (reflectedCoeff d r a b)
    (fun i j => (measurable_reflectedCoeff_apply r a b i j).aemeasurable) hCZco _ _ hNeg
    (hw.restrict hU (isOpen_euclideanBall _ _) hsub)
  let B := euclideanBall x (s/2)
  have hBsub : B ⊆ U := (euclideanBall_mono (by positivity) (show s/2 ≤ s by linarith)).trans hsub
  have hc : x ∈ B := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).2 (by
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; positivity)
  refine ⟨B, isOpen_euclideanBall _ _, hc, fun i => ?_⟩
  have hAE : (fun y => w.grad y i) =ᵐ[volumeOn (Ω ∩ B)] fun y => u.grad y i := by
    filter_upwards [ae_restrict_mem (ho.inter (isOpen_euclideanBall _ _)).measurableSet] with y hy
    have hyV : y ∈ V := by rw [hV]; exact ⟨hy.1, hBsub hy.2⟩
    exact congrFun (hEq hyV) i
  exact MemLp.ae_eq hAE (memLpOn_mono inter_subset_right (hG i))

end IsotropicDrift.Foundations.Neumann

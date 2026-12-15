/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.UnitCore.PositiveSolution
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Unit.Trace
import IsotropicDrift.Proofs.UnitA.Coefficient
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The unit-trace problem for one admitted group at one realization

"Solution and positivity" of `l.unit` (Section 13), for a repair context whose
updated pair is a representative with positive density and skew matrix field, a cutoff `θ_γ`
supported in `B̄_{R_rep}(x_γ)`, and the local logarithmic oscillation bound given by
`t.harnack` with the empty hierarchy.

Boundary regularity of `u_γ` (Section 13, last two sentences) is not used: since
`θ_γ = 0` off a compact subset of `W_γ`, the interior bounds on that set propagate to `W_γ` by
testing the equation with truncations of `u_γ`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.RoughDrift

variable {d : ℕ}

private theorem repairBall_eq (γ : GroupBall d) (hR : 0 < γ.radius) :
    repairBall γ = euclideanBall γ.center (2 * γ.radius) := by
  ext x
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hR)]
  rfl

/-- Transfer of a representative-level weak gradient along a.e. equality of the function and
the gradient. -/
private theorem isW1pLocOnWithGrad_congr {U : Set (Vec d)} {p : ℝ≥0∞}
    {u v : Vec d → ℝ} {du dv : Vec d → Vec d} (h : IsW1pLocOnWithGrad U p u du)
    (hv : v =ᵐ[volume.restrict U] u) (hdv : dv =ᵐ[volume.restrict U] du) :
    IsW1pLocOnWithGrad U p v dv := by
  obtain ⟨hloc, hweak, hmem⟩ := h
  refine ⟨hloc.congr_ae hv.symm, fun i φ hφ hφc hφU => ?_, fun K hK hKU i => ?_⟩
  · have h₁ : (∫ x in U, v x * (fderiv ℝ φ x) (basisVec i)) =
        ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) :=
      integral_congr_ae (hv.mono fun x hx =>
        congrArg (· * (fderiv ℝ φ x) (basisVec i)) hx)
    have h₂ : (∫ x in U, dv x i * φ x) = ∫ x in U, du x i * φ x :=
      integral_congr_ae (hdv.mono fun x hx => congrArg (fun w => w i * φ x) hx)
    rw [h₁, h₂]
    exact hweak i φ hφ hφc hφU
  · refine (hmem K hK hKU i).ae_eq ?_
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hKU) hdv] with x hx
    exact (congrFun hx i).symm

/-- **`l.unit`, solution and positivity** (Section 13), for one admitted group
at one realization. The threshold `c₂` depends only on `d`. The unit-trace problem
has a solution which is continuous, in `W^{1,2d}_loc(W_γ)` and positive; solutions are unique
a.e.; every continuous solution is in `W^{1,2d}_loc(W_γ)` and positive. -/
theorem unit_solution_of_facts (d : ℕ) (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
    ∀ (c : RepairCtx d) (n : ℕ) (γ : GroupBall d),
      AEStronglyMeasurable c.ω.a volume →
      (∀ᵐ y ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (c.ω.a y) ξ)) →
      (∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (c.ω.a y - 1) (c₂ / 4)) →
      (∀ K : Set (Vec d), IsCompact K → ∀ i : Fin d,
        MemLp (fun x => c.ω.b (c.p.S.m (n + 1)) x i) (2 * d : ℕ) (volume.restrict K)) →
      (c.upd n).IsRepresentative → (∀ x, 0 < (c.upd n).rho x) →
      (∀ x, ((c.upd n).h x).transpose = -(c.upd n).h x) →
      0 < γ.radius → Continuous (c.theta n γ) → (∀ x, |c.theta n γ x| ≤ 1) →
      (∀ x, x ∉ closedEBall γ.center γ.radius → c.theta n γ x = 0) →
      (∀ (a : CoeffField d) (F : Vec d → Vec d) (x : Vec d) (s ρ : ℝ) (k : Mat d),
        0 < s → 0 < ρ → k.transpose = -k →
        AEStronglyMeasurable a (volumeOn (euclideanBall x (2 * s))) →
        (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), OpNormLe (a y - ρ • (1 + k)) (ρ / 2)) →
        (∀ i : Fin d, MemLp (fun y => F y i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
        ∃ C : ℝ, ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
          (∀ i : Fin d, MemLp (fun y => D y i) (2 * d : ℕ)
            (volumeOn (euclideanBall x (2 * s)))) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)),
            vecEuclideanNorm (D y) ≤ vecEuclideanNorm (F y)) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), 0 < v y) →
          IsWeakDivergenceFormSolutionOn (fun y => (a y).transpose) (euclideanBall x (2 * s))
            v 0 (fun y => v y • D y) →
          ∃ lo hi, hi - lo ≤ C ∧
            ∀ᵐ y ∂volumeOn (euclideanBall x (s / 2)), Real.log (v y) ∈ Icc lo hi) →
      (∃ (u : Vec d → ℝ) (du : Vec d → Vec d),
          c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
          IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
      (∀ (u u' : Vec d → ℝ) (du du' : Vec d → Vec d),
          c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
          (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
            ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
      ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
        c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
        IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
          ∀ x ∈ repairBall γ, 0 < u x := by
  obtain ⟨c₂, hc₂, hc₂', hsolve⟩ := UnitCore.exists_regular_positive_unit_trace d hd
  refine ⟨c₂, hc₂, hc₂', ?_⟩
  intro c n γ ham hacoer haclose hb hrep hρ hskew hR hθc hθ1 hθ0 hharnack
  let W := repairBall γ
  have hWe : W = euclideanBall γ.center (2 * γ.radius) := repairBall_eq γ hR
  have hW : IsOpen W := isOpen_eBall _ _
  have hWm : MeasurableSet W := hW.measurableSet
  have hWb : Bornology.IsBounded W := by
    rw [hWe]
    exact Metric.isBounded_ball.subset (euclideanBall_subset_supBall (mul_pos two_pos hR))
  have hWc : IsPreconnected W := by
    rw [hWe]
    exact (convex_euclideanBall _ _).isPreconnected
  have hWv : volume W ≠ 0 := by
    rw [hWe]
    exact (volume_euclideanBall_pos _ (mul_pos two_pos hR)).ne'
  have hδ : 0 ≤ c₂ / 4 := by positivity
  have hδ1 : c₂ / 4 ≤ 1 := by linarith only [hc₂']
  let a : CoeffField d := c.aNew n
  let F : Vec d → Vec d := fun x => c.theta n γ x • c.eNew n x
  have ha : AEStronglyMeasurable a (volume.restrict W) :=
    unit_coeff_aestronglyMeasurable ham hrep
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict W, ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (a x) v) ≤ M * vecEuclideanNorm v :=
    unit_coeff_bound hrep hδ haclose hWb hWm
  obtain ⟨κ, hκ, hell⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ᵐ x ∂volume.restrict W, ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) :=
    unit_coeff_coercive hrep hρ hskew hacoer hWb hWm
  have hF (i : Fin d) : MemLp (fun x => F x i) (2 * d : ℕ) (volume.restrict W) := by
    have he : MemLp (fun x => c.eNew n x i) (2 * d : ℕ) (volume.restrict W) :=
      unit_residual_memLp ham hrep hδ hδ1 haclose _ hb hWb hWm i
    refine he.of_le_mul (c := 1)
      (hθc.aestronglyMeasurable.restrict.mul he.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    change ‖c.theta n γ x * c.eNew n x i‖ ≤ 1 * ‖c.eNew n x i‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hθ1 x) (norm_nonneg _)
  let K := closedEBall γ.center γ.radius
  have hKe : K = euclideanClosedBall γ.center γ.radius := by
    ext x
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    rfl
  have hK : IsCompact K := hKe ▸ isCompact_euclideanClosedBall _ hR.le
  have hKW : K ⊆ W := fun x hx =>
    (show vecEuclideanNorm (x - γ.center) ≤ γ.radius from hx).trans_lt
      (by linarith only [hR])
  have hF0 : ∀ᵐ x ∂volume.restrict (W \ K), F x = 0 := by
    refine ae_restrict_of_forall_mem (hWm.diff hK.measurableSet) fun x hx => ?_
    change c.theta n γ x • c.eNew n x = 0
    rw [hθ0 x hx.2, zero_smul]
  -- the small balls on which the coefficient is nearly `κ (Id + k₀)`
  have hnear (x : Vec d) (hx : x ∈ W) :=
    unit_coeff_close (ω := c.ω) (F := c.upd n) hrep hρ hskew hc₂ hc₂' haclose x
      (hW.mem_nhds hx)
  obtain ⟨u, htrace, hu, hcont, ⟨l, k, hl, hrange⟩, hloc, hgrad, _⟩ :=
    hsolve W hW hWb hWc hWv a F κ M hκ ha hM hell hF K hK hKW hF0 (by
      intro x hx
      obtain ⟨r, ρ, hr, hρ', hsub, k, hk, h⟩ := hnear x hx
      exact ⟨r, ρ, hr, hρ', hsub, k, hk, h⟩) (by
      intro x hx
      obtain ⟨r, ρ, hr, hρ', hsub, k, hk, h⟩ := hnear x hx
      have h2s : 2 * (r / 2) = r := by ring
      have hsubW : euclideanBall x (2 * (r / 2)) ⊆ W := by rwa [h2s]
      obtain ⟨C, hC⟩ := hharnack a F x (r / 2) ρ k (half_pos hr) hρ' hk
        (ha.mono_measure (Measure.restrict_mono_set volume hsubW)) (by
          rw [h2s]
          have hle : c₂ * ρ ≤ ρ / 2 :=
            (mul_le_mul_of_nonneg_right hc₂' hρ'.le).trans_eq (by ring)
          exact h.mono fun y hy ξ =>
            (hy ξ).trans (mul_le_mul_of_nonneg_right hle (vecEuclideanNorm_nonneg ξ)))
        (fun i => (hF i).mono_measure (Measure.restrict_mono_set volume hsubW))
      exact ⟨r / 2, C, half_pos hr, hsubW, hC⟩)
  have hsol : c.IsUnitSolution n γ u.toFun u.grad := c.isUnitSolution_of_h1 n γ htrace hu
  have hW1 : IsW1pLocOnWithGrad W (2 * d : ℕ) u.toFun u.grad :=
    ⟨hloc, u.hasWeakGradient, hgrad⟩
  have huniq (v v' : Vec d → ℝ) (dv dv' : Vec d → Vec d)
      (hv : c.IsUnitSolution n γ v dv) (hv' : c.IsUnitSolution n γ v' dv') :
      v =ᵐ[volume.restrict W] v' ∧ dv =ᵐ[volume.restrict W] dv' :=
    c.unitSolution_ae_eq n γ hd hκ ha hM hell hF hv hv'
  refine ⟨⟨u.toFun, u.grad, hsol, hcont, hW1⟩, huniq, fun v dv hv hvc => ?_⟩
  obtain ⟨hval, hg⟩ := huniq v u.toFun dv u.grad hv hsol
  refine ⟨isW1pLocOnWithGrad_congr hW1 hval hg, fun x hx => ?_⟩
  have heq : v x = u.toFun x := Measure.eqOn_open_of_ae_eq hval hW hvc hcont hx
  rw [heq]
  exact hl.trans_le (hrange x hx).1

end IsotropicDrift.Construction

end

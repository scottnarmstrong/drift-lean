/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Foundations.UnitCore.PositiveSolution
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Proofs.UnitA.LocalHarnack
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Foundations.Truncation.Multiplicative
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.RoughDrift.LevelSets
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Construction.KitNotation
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.W1p.Local

/-!
# The bound on `log h_z` for a compactly supported drift (Section 15)

The print approximates `(a, b)` by mollifications and uses boundary regularity of the smooth
solutions (Gilbarg–Trudinger 8.13, 8.18). Here the drift is cut off to a compact
subset of `B_z`: the solution with unit trace is then continuous, with positive upper and lower
bounds on `B_z` (the argument of Section 13), and Lemma `l.truncation`(ii)(b) with `m = 0`
applies to it directly. The coefficient is not mollified.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- A function of `H¹₀(U)` cannot be bounded below by a positive constant. -/
theorem localFactor_not_h10_ge_const (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (hpos : volume U ≠ 0) (w : H10Function U) {t : ℝ} (ht : 0 < t)
    (hw : ∀ᵐ x ∂volume.restrict U, t ≤ w.toH1Function.toFun x) : False := by
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let k : H1Function U := H1Function.const t
  have hk : MemH10 U k.toFun :=
    memH10_of_ae_nonneg_of_ae_le hU hfin k w (Eventually.of_forall fun _ => ht.le) hw
  let v := ofMemH10 hU k hk
  have hg : ‖v.toH1Function.gradMemL2.toHilbertVectorLp‖ = 0 := by
    have h0 : v.toH1Function.gradMemL2.toHilbertVectorLp = 0 := by
      refine Lp.ext (v.toH1Function.gradMemL2.coeFn_toHilbertVectorLp.trans
        (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
      exact Eventually.of_forall fun x => rfl
    rw [h0, norm_zero]
  have hzero := ae_eq_zero_of_grad_norm_zero hd v hg
  have : (ae (volume.restrict U)).NeBot := ae_neBot.mpr (by
    rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨x, hx⟩ := hzero.exists
  exact ht.ne' hx

/-- The local Harnack input of `exists_regular_positive_unit_trace`: `t.harnack` with the empty
hierarchy (`unit_local_harnack`), at one admissible choice of the scale data, on which its
conclusion does not depend. -/
private theorem local_harnack (hd : 3 ≤ d) (a : CoeffField d) (F : Vec d → Vec d) (x : Vec d)
    (s : ℝ) (hs : 0 < s) (ha : AEStronglyMeasurable a (volumeOn (euclideanBall x (2 * s))))
    (hnear : ∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)),
      OpNormLe (a y - (1 : ℝ) • (1 + 0)) (1 / 2))
    (hF : ∀ i : Fin d, MemLp (fun y => F y i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) :
    ∃ C : ℝ, ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
      (∀ i : Fin d, MemLp (fun y => D y i) (2 * d : ℕ)
        (volumeOn (euclideanBall x (2 * s)))) →
      (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)),
        vecEuclideanNorm (D y) ≤ vecEuclideanNorm (F y)) →
      (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), 0 < v y) →
      IsWeakDivergenceFormSolutionOn (fun y => (a y).transpose) (euclideanBall x (2 * s))
        v 0 (fun y => v y • D y) →
      ∃ lo hi, hi - lo ≤ C ∧
        ∀ᵐ y ∂volumeOn (euclideanBall x (s / 2)), Real.log (v y) ∈ Icc lo hi := by
  obtain ⟨K, E, h⟩ := EventuallyDim.exists (unit_local_harnack hd)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : (1 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨S, η, -, hS⟩ := EventuallyScales.exists hα
    (h (3 / 2) hα (by linarith only [hd']))
  exact hS a F x s 1 0 hs one_pos (by rw [Matrix.transpose_zero, neg_zero]) ha hnear hF

/-- The logarithmic oscillation bound on `B_z` for a solution that is continuous and bounded
between positive constants: Lemma `l.truncation`(ii)(b) with `m = 0`, `Ω = Z = E = B_z`. -/
private theorem logOsc_bound (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Vec d) (a : CoeffField d) (D : Vec d → Vec d),
      AEStronglyMeasurable a (volume.restrict (eBall z (Real.sqrt d))) →
      (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ ξ : Vec d,
        1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      MemDriftLpOn (eBall z (Real.sqrt d)) D →
      ∀ u : H1Function (eBall z (Real.sqrt d)), ContinuousOn u.toFun (eBall z (Real.sqrt d)) →
        (∃ l k : ℝ, 0 < l ∧ ∀ x ∈ eBall z (Real.sqrt d), l ≤ u x ∧ u x ≤ k) →
        MemH10 (eBall z (Real.sqrt d)) (fun x => u x - 1) →
        IsWeakAdjointSol a D (eBall z (Real.sqrt d)) u →
        ∀ x ∈ eBall z (Real.sqrt d), ∀ y ∈ eBall z (Real.sqrt d),
          Real.log (u x) - Real.log (u y) ≤
            K * (eLpNorm (fun w => vecEuclideanNorm (D w)) (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict (eBall z (Real.sqrt d)))).toReal := by
  obtain ⟨C, hC, hmul⟩ := Truncation.multiplicative d hd
  let Λ : ℝ := (zeroBoundarySobolevConstantTwo d : ℝ)
  let V : ℝ := (volume (eBall (0 : Vec d) (Real.sqrt d))).toReal ^ (1 / (2 * (d : ℝ)))
  let q : ℝ := (Real.sqrt (1 / 2))⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  have hK : 0 ≤ C * Λ * q * V * q :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) hq) hV) hq
  refine ⟨C * Λ * q * V * q, hK, ?_⟩
  intro z
  have hr := localFactor_radius_pos hd
  obtain ⟨B, hB⟩ : ∃ B, B = eBall z (Real.sqrt d) := ⟨_, rfl⟩
  rw [← hB]
  intro a D ha hbound hell hD u hcont hrange htrace hsol x hx y hy
  have hBo : IsOpen B := hB ▸ localFactor_isOpen_eBall z hr
  have hBb : Bornology.IsBounded B := hB ▸ localFactor_isBounded_eBall z hr
  have hfin : volume B ≠ ⊤ := hBb.measure_lt_top.ne
  let H : Fin 0 → Set (Vec d) := fun j => j.elim0
  have hHempty : (⋃ j, H j) = ∅ := iUnion_of_empty H
  have hext : Truncation.exterior B H = B := by
    change B \ ⋃ j, H j = B
    rw [hHempty, sdiff_empty]
  let aT : Vec d → Mat d := fun w => (a w).transpose
  have haT : AEMeasurable aT (volume.restrict B) :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      ((continuous_id.matrix_elem j i).comp_aestronglyMeasurable ha).aemeasurable
  have hboundT : ∃ M : ℝ, ∀ᵐ w ∂volume.restrict B, ∀ v,
      vecEuclideanNorm (matVecMul (aT w) v) ≤ M * vecEuclideanNorm v :=
    ⟨2, hbound.mono fun w hw v => localFactor_transpose_bound (by norm_num) hw v⟩
  have hellT : ∀ᵐ w ∂volume.restrict B, ∀ v,
      1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (aT w)) v) := by
    filter_upwards [hell] with w hw v
    rw [Truncation.vecDot_matVecMul_symmPart]
    refine (hw v).trans_eq ?_
    exact (Matrix.dotProduct_transpose_mulVec (a w) v v).symm
  have hSob : ∀ w : H10Function B, Truncation.IsConstantNearHoles B H w.toFun →
      (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict B)).toReal ≤
        Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict B)).toReal := by
    intro w _
    have h := eLpNorm_indicator_h10_le hd (le_refl (sobolevTwoStar d : ℝ≥0∞)) w
      (MeasurableSet.univ)
    rw [indicator_univ, sub_self, ENNReal.rpow_zero, mul_one] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      w.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul] at h'
    exact h'
  have hDp : MemLp (fun w => vecEuclideanNorm (D w)) (ENNReal.ofReal (2 * (d : ℝ)))
      (volume.restrict B) := hD.2
  have hI : MemH10 B (fun w => u w - 1) ∧ ({0} : Set ℝ) = {0} := ⟨htrace, rfl⟩
  have hres := hmul 0 B H hBo hBb
    ⟨z, Real.sqrt d, hr, Or.inl (hB.trans (localFactor_eBall_eq z hr))⟩
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) B hBo.measurableSet
    (hext.symm ▸ Subset.rfl) aT (1 / 2) (1 / 2) Λ (by norm_num) (by norm_num) haT hboundT
    hellT hellT hSob D hD.1 hDp (by
      rw [hext, Set.sdiff_self]
      exact (Measure.restrict_empty (μ := (volume : Measure (Vec d)))).symm ▸ rfl)
    u hcont hrange (UnitCore.to_divergence_form hsol) {0} (Or.inr hI)
  have hunion : (volume (({0} : Set ℝ) ∪ ⋃ j, Truncation.boundaryLogInterval u.toFun (H j))).toReal
      = 0 := by
    rw [iUnion_of_empty, union_empty, Real.volume_singleton, ENNReal.toReal_zero]
  rw [hunion, zero_add, hext] at hres
  -- the flux norm
  have hflux : (eLpNorm (fun w => Truncation.fluxMagnitude (aT w) (D w))
      (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B)).toReal ≤
        q * (eLpNorm (fun w => vecEuclideanNorm (D w)) (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict B)).toReal := by
    have hm := Truncation.memLp_fluxMagnitude (p := ENNReal.ofReal (2 * (d : ℝ)))
      (c := 1 / 2) (by norm_num) haT hD.1 hDp hellT
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := ENNReal.ofReal (2 * (d : ℝ)))
      hm.aestronglyMeasurable
      (g := fun w => vecEuclideanNorm (D w)) (c := q)
      (hellT.mono fun w hw => show ‖Truncation.fluxMagnitude (aT w) (D w)‖ ≤
          q * ‖vecEuclideanNorm (D w)‖ by
        rw [Real.norm_of_nonneg (show 0 ≤ Truncation.fluxMagnitude _ _ from Real.sqrt_nonneg _),
          Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact Truncation.fluxMagnitude_le (by norm_num) hw (D w))
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hDp.eLpNorm_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at h'
  have hvol : (volume B).toReal ^ (1 / (2 * (d : ℝ))) = V := by
    rw [hB, localFactor_volume_eBall]
  rw [hvol] at hres
  -- the two points lie below the supremum and above the infimum
  obtain ⟨l, k, hl, hlk⟩ := hrange
  have hmem (w : Vec d) (hw : w ∈ B) :
      (Real.log ∘ u.toFun) w ∈ Icc (Real.log l) (Real.log k) :=
    ⟨Real.log_le_log hl (hlk w hw).1,
      Real.log_le_log (hl.trans_le (hlk w hw).1) (hlk w hw).2⟩
  have habove : BddAbove ((Real.log ∘ u.toFun) '' B) :=
    ⟨Real.log k, forall_mem_image.mpr fun w hw => (hmem w hw).2⟩
  have hbelow : BddBelow ((Real.log ∘ u.toFun) '' B) :=
    ⟨Real.log l, forall_mem_image.mpr fun w hw => (hmem w hw).1⟩
  have h₁ := le_csSup habove (mem_image_of_mem (Real.log ∘ u.toFun) hx)
  have h₂ := csInf_le hbelow (mem_image_of_mem (Real.log ∘ u.toFun) hy)
  have hfinal := hres.trans (mul_le_mul_of_nonneg_left hflux
    (mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) hq) hV))
  rw [Function.comp_apply] at h₁ h₂
  refine (sub_le_sub h₁ h₂).trans (hfinal.trans_eq ?_)
  ring

/-- **Steps (2) and (3) for a compactly supported drift**: the solution of the `h_z` problem is
continuous on `B_z` and `|log h_z| ≤ C(d) ‖D‖_{L^{2d}(B_z)}`. -/
theorem localFactor_compact_drift (d : ℕ) (hd : 3 ≤ d) :
    ∃ c₂ K : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧ 0 ≤ K ∧
      ∀ (z : Vec d) (a : CoeffField d) (D : Vec d → Vec d),
        AEStronglyMeasurable a (volume.restrict (eBall z (Real.sqrt d))) →
        (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c₂ * vecEuclideanNorm ξ) →
        (∀ i : Fin d, MemLp (fun x => D x i) (2 * d : ℕ)
          (volume.restrict (eBall z (Real.sqrt d)))) →
        ∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ eBall z (Real.sqrt d) →
          (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d) \ Kc), D x = 0) →
          ∃ u : H1Function (eBall z (Real.sqrt d)),
            (∃ w : H10Function (eBall z (Real.sqrt d)),
              (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), u.toFun x - 1 = w.toFun x) ∧
                ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), u.grad x = w.grad x) ∧
            IsWeakAdjointSol a D (eBall z (Real.sqrt d)) u ∧
            ∀ x ∈ eBall z (Real.sqrt d), 0 < u x ∧
              |Real.log (u x)| ≤ K * (eLpNorm (fun w => vecEuclideanNorm (D w))
                (ENNReal.ofReal (2 * (d : ℝ)))
                  (volume.restrict (eBall z (Real.sqrt d)))).toReal := by
  obtain ⟨c₂, hc₂, hc₂', hreg⟩ := UnitCore.exists_regular_positive_unit_trace d hd
  obtain ⟨K, hK, hosc⟩ := logOsc_bound hd
  refine ⟨c₂, K, hc₂, hc₂', hK, fun z => ?_⟩
  have hr := localFactor_radius_pos hd
  obtain ⟨B, hB⟩ : ∃ B, B = eBall z (Real.sqrt d) := ⟨_, rfl⟩
  rw [← hB]
  intro a D ha hnear hD Kc hKc hKcB hzero
  have hBo : IsOpen B := hB ▸ localFactor_isOpen_eBall z hr
  have hBb : Bornology.IsBounded B := hB ▸ localFactor_isBounded_eBall z hr
  have hfin : volume B ≠ ⊤ := hBb.measure_lt_top.ne
  have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hfin
  have hbound := hnear.mono fun x hx ξ => (localFactor_matrix_bounds hc₂' hx ξ).1
  have hell := hnear.mono fun x hx ξ => (localFactor_matrix_bounds hc₂' hx ξ).2
  have hDmem : MemDriftLpOn B D := memDriftLpOn_of_components hD
  have hball (x : Vec d) (hx : x ∈ B) : ∃ r : ℝ, 0 < r ∧ euclideanBall x r ⊆ B := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hBo x hx
    have hd0 : (0 : ℝ) < Real.sqrt d := hr
    refine ⟨ε, hε, fun y hy => hsub ?_⟩
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hε] at hy
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact (abs_apply_le_vecEuclideanNorm (y - x) i).trans_lt hy
  obtain ⟨u, htrace, hsol, hcont, hrange, -, -, -⟩ := hreg B hBo hBb
    (hB ▸ localFactor_isPreconnected_eBall z hr) (hB ▸ localFactor_volume_eBall_pos z hr)
    a D (1 / 2) 2 (by norm_num) ha hbound hell hD Kc hKc hKcB hzero
    (fun x hx => by
      obtain ⟨r, hr0, hsub⟩ := hball x hx
      refine ⟨r, 1, hr0, one_pos, hsub, 0, by rw [Matrix.transpose_zero, neg_zero], ?_⟩
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hnear] with y hy ξ
      rw [one_smul, add_zero, mul_one]
      exact hy ξ)
    (fun x hx => by
      obtain ⟨r, hr0, hsub⟩ := hball x hx
      have hs : 2 * (r / 2) = r := by ring
      have hsub' : euclideanBall x (2 * (r / 2)) ⊆ B := hs.symm ▸ hsub
      have hμ := Measure.restrict_mono_set volume hsub'
      obtain ⟨C, hC⟩ := local_harnack hd a D x (r / 2) (half_pos hr0) (ha.mono_measure hμ)
        (by
          filter_upwards [ae_mono hμ hnear] with y hy ξ
          rw [one_smul, add_zero]
          exact (hy ξ).trans (mul_le_mul_of_nonneg_right hc₂' (vecEuclideanNorm_nonneg _)))
        (fun i => (hD i).mono_measure hμ)
      exact ⟨r / 2, C, half_pos hr0, hsub', hC⟩)
  -- the trace with its gradient
  obtain ⟨w, hw⟩ := htrace
  have hwval : ∀ᵐ x ∂volume.restrict B, u.toFun x - 1 = w.toH1Function.toFun x :=
    Eventually.of_forall fun x => (congrFun hw x).symm
  have hwgrad : ∀ᵐ x ∂volume.restrict B, u.grad x = w.toH1Function.grad x := by
    have h := grad_ae_eq_of_ae_eq hBo (u - H1Function.const 1) w.toH1Function
      (Eventually.of_forall fun x => (congrFun hw x).symm)
    filter_upwards [h] with x hx
    refine Eq.trans ?_ hx
    change u.grad x = u.grad x - 0
    rw [sub_zero]
  refine ⟨u, ⟨w, hwval, hwgrad⟩, hsol, fun x hx => ?_⟩
  obtain ⟨l, k, hl, hlk⟩ := hrange
  have hupos (y : Vec d) (hy : y ∈ B) : 0 < u y := hl.trans_le (hlk y hy).1
  refine ⟨hupos x hx, ?_⟩
  have hpair : ∀ x ∈ B, ∀ y ∈ B, Real.log (u x) - Real.log (u y) ≤
      K * (eLpNorm (fun w => vecEuclideanNorm (D w)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict B)).toReal := by
    subst hB
    exact hosc z a D ha hbound hell hDmem u hcont ⟨l, k, hl, hlk⟩ ⟨w, hw⟩ hsol
  set M := K * (eLpNorm (fun w => vecEuclideanNorm (D w)) (ENNReal.ofReal (2 * (d : ℝ)))
    (volume.restrict B)).toReal with hM
  rw [abs_le]
  by_contra hcon
  rcases not_and_or.mp hcon with h | h
  · -- `log u < -M` somewhere forces `1 - u` to be bounded below
    have hc : 0 < -M - Real.log (u x) := by linarith only [not_le.mp h]
    refine localFactor_not_h10_ge_const hd hBo hfin (hB ▸ localFactor_volume_eBall_pos z hr)
      (h10Sub (h10Sub w w) w) (t := 1 - Real.exp (-(-M - Real.log (u x))))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))) ?_
    filter_upwards [hwval, ae_restrict_mem hBo.measurableSet] with y hy hyB
    change _ ≤ (w.toH1Function.toFun y - w.toH1Function.toFun y) - w.toH1Function.toFun y
    rw [sub_self, zero_sub, ← hy]
    have hlog : Real.log (u y) ≤ -(-M - Real.log (u x)) := by
      have := hpair y hyB x hx
      linarith only [this]
    have := (Real.log_le_iff_le_exp (hupos y hyB)).mp hlog
    linarith only [this]
  · have hc : 0 < Real.log (u x) - M := by linarith only [not_le.mp h]
    refine localFactor_not_h10_ge_const hd hBo hfin (hB ▸ localFactor_volume_eBall_pos z hr)
      w (t := Real.exp (Real.log (u x) - M) - 1)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)) ?_
    filter_upwards [hwval, ae_restrict_mem hBo.measurableSet] with y hy hyB
    rw [← hy]
    have hlog : Real.log (u x) - M ≤ Real.log (u y) := by
      have := hpair x hx y hyB
      linarith only [this]
    have := (Real.le_log_iff_exp_le (hupos y hyB)).mp hlog
    linarith only [this]

end IsotropicDrift.LocalFactor

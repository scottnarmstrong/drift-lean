/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Proofs.Moments2.Cells
import IsotropicDrift.Proofs.Moments3.RatioBounds
import IsotropicDrift.Proofs.Moments3.Oscillation
import IsotropicDrift.Proofs.Moments3.Norms
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Proofs.UnitB.HarnackInputs

/-!
# The ratio estimate (Section 14, (e.mom.ratio))

For `r_h/100 ≤ s ≤ r_{h+1}`, `U' = B_{2s}(x₀)` with `e_b = 0` on `U'` and every cell of level `h`
meeting `U'` unmarked, `v = ρ_b/ρ_h` satisfies
`osc_{B_{s/2}(x₀)} log v ≤ C(d) (1 + T₀³ s ‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(U')})`, `T₀ = r_h^{δ₁}`.

The properties of the unmarked cells (`T₀⁻¹ ≤ ρ_h ≤ T₀` and `‖e_h‖_{L̲^{2d}(q)} ≤ ε_h/r_h`),
the bounds of (H3) off `closure(B_{1.60}[ℋ_h])` and the regularity of the two pairs are written
out as hypotheses.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **(e.mom.ratio)** (Section 14). There is `C(d)` such that, at every
sufficiently large base exponent: let `ℋ` be admissible at stage `h`,
`r_h/100 ≤ s ≤ r_{h+1}` and `U' = B_{2s}(x₀)`; let `a` satisfy (A2) with contrast at most `3/2`
and `b_b, b_h ∈ L^{2d}(U')`; let the pairs `(ρ_b, h_b)`, `(ρ_h, h_h)` be as in (H3), with
`(H3)`'s bound for `h_h`, `ρ_h` off `closure(B_{1.60}[ℋ])`; let `e_b = 0` on `U'`; and let every
cell of level `h` meeting `U'` satisfy `T₀⁻¹ ≤ ρ_h ≤ T₀` and `‖e_h‖_{L̲^{2d}(q)} ≤ ε_h/r_h`,
`T₀ = r_h^{δ₁}`. Then `v = ρ_b/ρ_h` satisfies, for all `x, y ∈ B_{s/2}(x₀)`,
`|log v x - log v y| ≤ C (1 + T₀³ s ‖b_b - b_h‖_{L̲^{2d}(U')})`. -/
theorem ratio_oscillation (hd : 3 ≤ d) :
    ∃ C : ℝ, ForHierarchyScales d fun K α S =>
    ∀ (h : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S h H →
    ∀ (x₀ : Vec d) (s : ℝ), S.r h / 100 ≤ s → s ≤ S.r (h + 1) →
    ∀ (a : Vec d → Mat d) (bb bh : Vec d → Vec d) (Fb Fh : FieldPair d),
      -- (A2) and the drifts
      AEStronglyMeasurable a (volume.restrict (eBall x₀ (2 * s))) →
      (∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
          vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ) →
      (∀ i, MemLp (fun x => bb x i) (2 * d : ℕ) (volume.restrict (eBall x₀ (2 * s)))) →
      (∀ i, MemLp (fun x => bh x i) (2 * d : ℕ) (volume.restrict (eBall x₀ (2 * s)))) →
      -- (H3) at the stage `b`
      IsW1pLocWithGrad (2 * d : ℕ) Fb.rho Fb.drho →
      (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fb.h x i j) (Fb.dh i j)) →
      (∀ x, (Fb.h x).transpose = -Fb.h x) →
      Continuous Fb.rho → (∀ x, 0 < Fb.rho x) →
      -- (H3) at the stage `h`
      IsW1pLocWithGrad (2 * d : ℕ) Fh.rho Fh.drho →
      (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fh.h x i j) (Fh.dh i j)) →
      (∀ x, (Fh.h x).transpose = -Fh.h x) →
      Continuous Fh.rho → (∀ x, 0 < Fh.rho x) → Continuous Fh.h →
      (∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)), x ∉ closure (ballUnion 1.60 H) →
        ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (Fh.h x) ξ) ≤
          (K.cEff / 2 - |Fh.rho x - 1|) * vecEuclideanNorm ξ) →
      -- `e_b = 0` on `U'`
      (∀ᵐ x ∂volume.restrict (eBall x₀ (2 * s)),
        gaugedDrift a bb Fb.rho Fb.drho Fb.dh x = 0) →
      -- the cells of level `h` meeting `U'` are unmarked
      (∀ j : Fin d → ℤ, (momCell (S.r h) j ∩ eBall x₀ (2 * s)).Nonempty →
        (∀ x ∈ momCell (S.r h) j, (S.r h ^ K.delta1 α)⁻¹ ≤ Fh.rho x ∧
          Fh.rho x ≤ S.r h ^ K.delta1 α) ∧
        avgLpNorm (2 * d : ℕ) (cube (S.r h • latticePoint j) (S.r h))
            (fun y => vecEuclideanNorm (gaugedDrift a bh Fh.rho Fh.drho Fh.dh y)) ≤
          ENNReal.ofReal (S.eps h / S.r h)) →
      ∀ x ∈ eBall x₀ (s / 2), ∀ y ∈ eBall x₀ (s / 2),
        |Real.log (Fb.rho x / Fh.rho x) - Real.log (Fb.rho y / Fh.rho y)| ≤
          C * (1 + (S.r h ^ K.delta1 α) ^ 3 * s *
            (avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s))
              (fun z => vecEuclideanNorm (bb z - bh z))).toReal) := by
  obtain ⟨CH, hCH⟩ := harnack_center hd
  set A : ℝ := 51 * Real.sqrt d with hA
  refine ⟨max CH 0 * (2 + 2 * A), ?_⟩
  refine ForHierarchyScales.mono (forHierarchyScales_and hCH
    (forHierarchyScales_and momRatio_cEff_threshold momRatio_label_threshold)) ?_
  rintro K α S ⟨hhar, hce, hlabth⟩ h H hH x₀ s hs1 hs2 a bb bh Fb Fh ha hab hbb hbh
    hρb hhb hskb hcb hpb hρh hhh hskh hch hph hchh hcon heb hcells x hx y hy
  have hd0 : 0 < d := by omega
  have hrh := hierarchy_radius_pos S h
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have h2s : (0 : ℝ) < 2 * s := by positivity
  have hUo : IsOpen (eBall x₀ (2 * s)) := by
    rw [← harnack_euclideanBall_eq_eBall h2s]
    exact isOpen_euclideanBall _ _
  have hsub : eBall x₀ (2 * s) ⊆ euclideanClosedBall x₀ (2 * s) := by
    rw [← harnack_euclideanBall_eq_eBall h2s]
    exact euclideanBall_subset_euclideanClosedBall _ _
  have hKc := isCompact_euclideanClosedBall x₀ h2s.le
  have hU0 : volume (eBall x₀ (2 * s)) ≠ 0 := (harnack_volume_eBall_pos h2s).ne'
  set T : ℝ := S.r h ^ K.delta1 α with hT
  have hδ : 0 ≤ K.delta1 α :=
    div_nonneg (mom_tau_pos K S.one_lt_alpha).le
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hT1 : 1 ≤ T := Real.one_le_rpow (hierarchy_radius_one_le S h) hδ
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  -- the density `ρ_h` on `U'`
  have hρU : ∀ z ∈ eBall x₀ (2 * s), T⁻¹ ≤ Fh.rho z ∧ Fh.rho z ≤ T := fun z hz =>
    (hcells _ ⟨z, mom_mem_cell_index hrh z, hz⟩).1 z (mom_mem_cell_index hrh z)
  -- the equation for `v`
  obtain ⟨Dv, hDv, heq⟩ := ratio_weak_equation hd hUo a bb bh Fb Fh hρb hhb hskb hρh hhh
    hskh hch hph heb
  have haup : ∀ᵐ z ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a z) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ :=
    hab.mono fun z hz ξ => (hz ξ).2
  obtain ⟨heLp, hρtop⟩ := momRatio_drift_memLp h2s ha haup hbh hρh hhh hch
  have hΔLp : ∀ i, MemLp (fun z => (bb z - bh z) i) (2 * d : ℕ)
      (volume.restrict (eBall x₀ (2 * s))) := fun i => (hbb i).sub (hbh i)
  have hDLp : ∀ i, MemLp (fun z => momRatioDrift a bb bh Fh z i) (2 * d : ℕ)
      (volume.restrict (eBall x₀ (2 * s))) := fun i =>
    (heLp i).add (((hΔLp i).fun_mul (r := ((2 * d : ℕ) : ℝ≥0∞)) hρtop).ae_eq
      (Eventually.of_forall fun z => mul_comm ((bb z - bh z) i) (Fh.rho z)))
  -- the norms
  have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  set Δ : ℝ := (avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s))
    (fun z => vecEuclideanNorm (bb z - bh z))).toReal with hΔ
  have hΔ0 : 0 ≤ Δ := ENNReal.toReal_nonneg
  have hΔfin := momRatio_avgLpNorm_ne_top (f := fun z => bb z - bh z) hU0 hΔLp
  have heps : 0 ≤ S.eps h / S.r h :=
    div_nonneg (div_nonneg (Real.rpow_nonneg hrh.le _) (by norm_num)) hrh.le
  have hecov := momRatio_avgLpNorm_le_of_cells hd0 hrh hs1 x₀
    (momRatio_memLp_norm heLp) (fun j hj => (hcells j hj).2)
  set N : ℝ := A * (S.eps h / S.r h) + T * Δ with hNdef
  have hA0 : 0 ≤ A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hN0 : 0 ≤ N := add_nonneg (mul_nonneg hA0 heps) (mul_nonneg hT0.le hΔ0)
  have hN : avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s))
      (fun z => vecEuclideanNorm (momRatioDrift a bb bh Fh z)) ≤ ENNReal.ofReal N := by
    refine (momRatio_norm_drift_le hUo.measurableSet hp
      (fun z hz => ⟨(hph z).le, (hρU z hz).2⟩) hT0.le hDLp heLp hΔLp).trans ?_
    rw [hNdef, ENNReal.ofReal_add (mul_nonneg hA0 heps) (mul_nonneg hT0.le hΔ0),
      ENNReal.ofReal_mul hT0.le, hΔ, ENNReal.ofReal_toReal hΔfin]
    exact add_le_add hecov le_rfl
  -- the coefficient `a_h`
  obtain ⟨Mh, hMh0, hMh⟩ := momRatio_bounded_matrix hchh hKc
  have hahm : AEStronglyMeasurable (gaugedCoeff a Fh.rho Fh.h)
      (volume.restrict (eBall x₀ (2 * s))) := by
    have h1 : AEStronglyMeasurable (β := Fin d → Fin d → ℝ) a
        (volume.restrict (eBall x₀ (2 * s))) := ha
    have h2 : Continuous (Y := Fin d → Fin d → ℝ) Fh.h := hchh
    exact (hch.aestronglyMeasurable.smul h1).sub h2.aestronglyMeasurable
  have hahM : ∀ᵐ z ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (gaugedCoeff a Fh.rho Fh.h z) ξ) ≤
        (T * (3 / 2) + Mh) * vecEuclideanNorm ξ := by
    filter_upwards [haup, ae_restrict_mem hUo.measurableSet] with z hz hzU ξ
    rw [momRatio_matVecMul_gauged, sub_eq_add_neg]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    have h1 : vecEuclideanNorm (Fh.rho z • matVecMul (a z) ξ) ≤
        T * (3 / 2 * vecEuclideanNorm ξ) := by
      rw [vecEuclideanNorm_smul, abs_of_pos (hph z)]
      exact mul_le_mul (hρU z hzU).2 (hz ξ) (vecEuclideanNorm_nonneg _) hT0.le
    have h2 : vecEuclideanNorm (-matVecMul (Fh.h z) ξ) ≤ Mh * vecEuclideanNorm ξ := by
      rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
      exact hMh z (hsub hzU) ξ
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hahell : ∀ᵐ z ∂volume.restrict (eBall x₀ (2 * s)), ∀ ξ : Vec d,
      T⁻¹ * vecNormSq ξ ≤ vecDot ξ (matVecMul (gaugedCoeff a Fh.rho Fh.h z) ξ) := by
    filter_upwards [hab, ae_restrict_mem hUo.measurableSet] with z hz hzU ξ
    rw [momRatio_gauged_form a Fh.rho (hskh z)]
    exact mul_le_mul (hρU z hzU).1 (hz ξ).1 (vecNormSq_nonneg ξ) (hph z).le
  have hahext : ∀ᵐ z ∂volume.restrict (eBall x₀ (2 * s)), z ∉ closure (ballUnion 1.60 H) →
      (∀ ξ : Vec d, vecEuclideanNorm (matVecMul (gaugedCoeff a Fh.rho Fh.h z) ξ) ≤
          2 * vecEuclideanNorm ξ) ∧
        ∀ ξ : Vec d, 1 / 2 * vecNormSq ξ ≤
          vecDot ξ (matVecMul (gaugedCoeff a Fh.rho Fh.h z) ξ) := by
    filter_upwards [hab, hcon] with z hz hz' hmem
    exact momRatio_exterior_bounds hd0 hce (hph z).le (hskh z) hz (hz' hmem)
  -- the continuity and the weak gradient of `v`
  have hv : Continuous fun z => Fb.rho z / Fh.rho z := hcb.div hch fun z => (hph z).ne'
  have hweak : HasWeakGradientOn (eBall x₀ (2 * s)) (fun z => Fb.rho z / Fh.rho z) Dv :=
    hDv.2.1.restrict hUo (subset_univ _)
  have hDv2 : ∀ i, MemLp (fun z => Dv z i) 2 (volume.restrict (eBall x₀ (2 * s))) := by
    intro i
    have : IsFiniteMeasure (volume.restrict (eBall x₀ (2 * s))) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (momRatio_volume_eBall_ne_top x₀ h2s).lt_top⟩
    refine ((hDv.2.2 _ hKc i).mono_measure
      (Measure.restrict_mono_set volume hsub)).mono_exponent ?_
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hlam1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hosc := momRatio_harnack_osc hd (HarnackAt.mono_const hhar (le_max_left CH 0)) hH hs
    (fun β hβ _ => momRatio_label_radius hlabth hH hs1 hβ) (inv_pos.mpr hT0) hlam1
    hahm (add_nonneg (mul_nonneg hT0.le (by norm_num)) hMh0) hahM hahell hahext hDLp hv
    (fun z => div_pos (hpb z) (hph z)) hweak hDv2 (fun φ => (heq φ).2) hN0 hN x hx y hy
  refine hosc.trans ?_
  -- the arithmetic
  set E : ℝ := S.r h ^ (K.delta1 α * (3 / 2)) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow (hierarchy_radius_one_le S h)
    (mul_nonneg hδ (by norm_num))
  set q : ℝ := (4 * (d : ℝ) - 3) / (8 * d - 12) with hq
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq34 : q ≤ 3 / 4 := by
    rw [hq, div_le_iff₀ (by linarith only [hd'])]
    linarith only [hd']
  have hsqrt : (Real.sqrt T⁻¹)⁻¹ = T ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow]
  have hpow : T⁻¹ ^ (-q) = T ^ q := by
    rw [Real.inv_rpow hT0.le, Real.rpow_neg hT0.le, inv_inv]
  have hw : T ^ q * T ^ (1 / 2 : ℝ) ≤ E := by
    rw [← Real.rpow_add hT0, hE, Real.rpow_mul hrh.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hq34])
  have hTE : E * T ≤ T ^ 3 := by
    have h1 : E = T ^ (3 / 2 : ℝ) := by rw [hE, Real.rpow_mul hrh.le]
    have h2 : T ^ (3 / 2 : ℝ) * T = T ^ (5 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one T]
      rw [← Real.rpow_add hT0]
      norm_num
    rw [h1, h2, ← Real.rpow_natCast T 3]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hsN : s * N ≤ A * E⁻¹ + T * (s * Δ) := by
    have h1 : s * (S.eps h / S.r h) ≤ E⁻¹ := by
      have h2 : s * (S.eps h / S.r h) ≤ S.r (h + 1) * (S.eps h / S.r h) :=
        mul_le_mul_of_nonneg_right hs2 heps
      have h3 : S.r (h + 1) * (S.eps h / S.r h) = S.eps h * S.bigL h := by
        unfold ScaleParameters.bigL
        ring
      exact h2.trans (h3.trans_le (momRatio_eps_mul_ratio_le S hd0 h))
    have h4 := mul_le_mul_of_nonneg_left h1 hA0
    have e : s * N = A * (s * (S.eps h / S.r h)) + T * (s * Δ) := by
      rw [hNdef]
      ring
    linarith only [h4, e]
  have e : max CH 0 * (1 + s * N + T⁻¹ ^ (-q) * s * ((Real.sqrt T⁻¹)⁻¹ * N)) =
      max CH 0 * (1 + s * N + (T ^ q * T ^ (1 / 2 : ℝ)) * (s * N)) := by
    rw [hsqrt, hpow]
    ring
  rw [e]
  exact momRatio_final_arith (le_max_right CH 0) hA0 hs.le hN0 hE1 hw hT0.le hTE hΔ0 hsN

end IsotropicDrift.Construction

end

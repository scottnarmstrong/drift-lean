/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments3.RatioOscillation
public import IsotropicDrift.Proofs.Moments5.SparseFinal
public import IsotropicDrift.Proofs.MomentsGlue.Topology
public import IsotropicDrift.Proofs.MomentsGlue.WeakH10
public import IsotropicDrift.Proofs.MomentsGlue.H1Local
public import IsotropicDrift.Proofs.MomentsGlue.Facts
public import IsotropicDrift.Proofs.MomentsGlue.Coeff
public import IsotropicDrift.Proofs.MomentsGlue.Drift
public import IsotropicDrift.Proofs.MomentsGlue.Veq
import IsotropicDrift.Proofs.Moments3.RatioBounds
import IsotropicDrift.Proofs.Moments3.WeakEquation
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Proofs.Moments5.NormTools
import IsotropicDrift.Proofs.Moments5.IntervalVol
import IsotropicDrift.Proofs.Moments3.Norms
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The sparse comparison for a hierarchy stage (Section 14)

`momGlue_sparse_core`: the analytic content of Step 4 for the data of one stage `h` of an
admissible hierarchy, stated for abstract fields. It combines `ratio_weak_equation` (the printed
`e.mom.veq` tested on `C_c^∞`), the adapter to `H¹₀(V)` tests, the topology of
`momGlue_topology`, `ratio_oscillation` (`e.mom.ratio`) and `sparse_comparison` (`e.mom.sparse`).
-/

public section

open MeasureTheory Filter Set PDE IsotropicDrift.Foundations
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The contrast allowance is at most `1/10`. -/
theorem momGlue_cEff_threshold :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ 1 / 10 := by
  refine eventuallyDim_mono (fun K E h α _ _ => ?_)
    (eventuallyDim_of_cEff_cShell (d := d) (c := 1 / 10) (s := 0) (by norm_num))
  exact Eventually.of_forall fun m => Eventually.of_forall fun η S _ => h.1

/-- **`e.mom.sparse` for the data of one stage** (Section 14). -/
theorem momGlue_sparse_core (hd : 3 ≤ d) :
    ∃ CS : ℝ, 1 ≤ CS ∧ ForHierarchyScales d fun K α S =>
    ∀ (h : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S h H →
    ∀ (xU : Vec d) (LU R : ℝ) (Q Ωh HU : Set (Vec d)) (a : Vec d → Mat d)
      (bb bh : Vec d → Vec d) (Fb Fh : FieldPair d) (marked : (Fin d → ℤ) → Prop)
      (M : Finset (Fin d → ℤ)),
      R = LU * S.r h → 10 ^ 4 * Real.sqrt d ≤ LU → LU ≤ S.bigL h →
      IsOpen Q → cube xU (4 * R) ⊆ Q →
      (M.card : ℝ) ≤ LU / (100 * Real.sqrt d) →
      (∀ q, q ∈ M ↔ marked q ∧ (momCell (S.r h) q ∩ cube xU (4 * R)).Nonempty) →
      (∀ x ∈ cubeUnion (fun q : Fin d → ℤ => S.r h • latticePoint q) (3 * S.r h / 4) M,
        compFill (fun q : Fin d → ℤ => S.r h • latticePoint q) (3 * S.r h / 4) M x ⊆ HU) →
      -- (A2) and the drifts
      AEStronglyMeasurable a volume →
      (∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
        vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
          vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ) →
      (∀ T : Set (Vec d), IsCompact T → ∀ i,
        MemLp (fun x => bb x i) (2 * d : ℕ) (volume.restrict T)) →
      (∀ T : Set (Vec d), IsCompact T → ∀ i,
        MemLp (fun x => bh x i) (2 * d : ℕ) (volume.restrict T)) →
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
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ closure (ballUnion 1.60 H) → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (Fh.h x) ξ) ≤
          (K.cEff / 2 - |Fh.rho x - 1|) * vecEuclideanNorm ξ) →
      (∀ x ∈ Ωh, |Fh.rho x - 1| ≤ K.cEff / 2) →
      -- `e_b = 0` on `Q ⊇ 4U`
      (∀ᵐ x ∂volume.restrict Q, gaugedDrift a bb Fb.rho Fb.drho Fb.dh x = 0) →
      -- the unmarked cells of level `h`
      (∀ j : Fin d → ℤ, ¬ marked j →
        (∀ x ∈ momCell (S.r h) j, (S.r h ^ K.delta1 α)⁻¹ ≤ Fh.rho x ∧
          Fh.rho x ≤ S.r h ^ K.delta1 α) ∧
        avgLpNorm (2 * d : ℕ) (cube (S.r h • latticePoint j) (S.r h))
            (fun y => vecEuclideanNorm (gaugedDrift a bh Fh.rho Fh.drho Fh.dh y)) ≤
          ENNReal.ofReal (S.eps h / S.r h)) →
      ∀ x ∈ (cube xU (26 / 10 * R) \ HU) ∩ Ωh, ∀ y ∈ (cube xU (26 / 10 * R) \ HU) ∩ Ωh,
        |Real.log (Fb.rho x) - Real.log (Fb.rho y)| ≤ CS * (1 + (M.card : ℝ)) +
          CS * (Real.sqrt (S.bigL h) * (S.r h ^ K.delta1 α) ^ 3 * R *
            (avgLpNorm (2 * d : ℕ) (cube xU (4 * R))
              (fun z => vecEuclideanNorm (bb z - bh z))).toReal) := by
  obtain ⟨CR, hCR⟩ := ratio_oscillation hd
  obtain ⟨CS, hCS1, hmain⟩ := sparse_comparison hd (max CR 0) (le_max_right _ _)
  refine ⟨CS, hCS1, ?_⟩
  refine ForHierarchyScales.mono (forHierarchyScales_and hCR momGlue_cEff_threshold) ?_
  rintro K α S ⟨hrat, hce⟩ h H hH xU LU R Q Ωh HU a bb bh Fb Fh marked M hR hLU1 hLU2 hQ hWQ
    hcard hM hHU ha hA2 hbb hbh hρb hhb hskb hcb hpb hρh hhh hskh hch hph hchh hcon hΩ heb hunm
    x hx y hy
  have hd0 : 0 < d := by omega
  have hrh := hierarchy_radius_pos S h
  have hr1 := hierarchy_radius_one_le S h
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd0)
  have hsd0 : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hsd
  have hLU0 : 0 < LU := by nlinarith only [hLU1, hsd]
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hLU0 hrh
  set T0 : ℝ := S.r h ^ K.delta1 α with hT0def
  have hδ : 0 ≤ K.delta1 α :=
    div_nonneg (mom_tau_pos K S.one_lt_alpha).le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hT1 : 1 ≤ T0 := Real.one_le_rpow hr1 hδ
  have heps : 0 ≤ S.eps h := div_nonneg (Real.rpow_nonneg hrh.le _) (by norm_num)
  have hLh : S.bigL h * S.r h = S.r (h + 1) := by
    unfold ScaleParameters.bigL; field_simp
  -- the topology
  have hm100 : 100 * (M.card : ℝ) * S.r h ≤ R := by
    have h1 : 100 * (M.card : ℝ) ≤ LU / Real.sqrt d := by
      rw [le_div_iff₀ hsd0]
      rw [le_div_iff₀ (by positivity)] at hcard
      linarith only [hcard]
    have h2 : LU / Real.sqrt d ≤ LU := div_le_self hLU0.le hsd
    rw [hR]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hrh.le
  have hR1000 : 1000 * S.r h ≤ R := by
    rw [hR]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hLU1, hsd]) hrh.le
  obtain ⟨Rs, w, k, Hf, Qf, hw1, hRs1, hRs2, hHc, hHV, hHdisj, hconn, hQcover, hQdisj, hQM,
    hsep, hfills, hshell, hHfill⟩ := momGlue_topology (by omega) hrh M hm100 hR1000 xU
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw1
  have hRs0 : 0 < Rs := by linarith only [hRs1, hw0, hR0]
  have hVball : centeredAxisCube xU Rs = Metric.ball xU Rs := sparse_axisCube_eq_ball xU hRs0
  have hVo : IsOpen (centeredAxisCube xU Rs) := by rw [hVball]; exact Metric.isOpen_ball
  have hVK : IsCompact (closure (centeredAxisCube xU Rs)) := by
    rw [hVball]; exact Metric.isBounded_ball.isCompact_closure
  have hW : cube xU (4 * R) = Metric.ball xU (2 * R) := by
    rw [sparse_cube_eq_ball xU (by positivity)]; ring_nf
  have hVW : centeredAxisCube xU Rs ⊆ cube xU (4 * R) := by
    rw [hVball, hW]
    exact Metric.ball_subset_ball (by linarith only [hRs2, hw0, hR0])
  -- the coefficient and the drifts on `V`
  obtain ⟨aT, hae, hmeasT, ⟨B, hB0, hBd⟩, hell⟩ := momGlue_coeff hVK ha hA2 hch hph hchh hskh
  obtain ⟨heLp, hDLp, hΔLp, hρtop⟩ := momGlue_drift_package hd0 (hs := by positivity)
    (W := cube xU (4 * R)) (subset_refl _) ha
    (hA2.mono fun x hx ξ => (hx ξ).2) hbb hbh hρh hhh hch
  have hrest {f : Vec d → ℝ} {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict (cube xU (4 * R)))) :
      MemLp f p (volume.restrict (centeredAxisCube xU Rs)) :=
    hf.mono_measure (Measure.restrict_mono_set volume hVW)
  obtain ⟨v, hv, hveq⟩ := momGlue_veq hd hQ hVo hVK (hVW.trans hWQ) hρb hhb hskb hρh hhh hskh
    hcb hch hph heb hae hmeasT hB0 hBd (fun i => hrest (hDLp i))
  have hWo : volume (cube xU (4 * R)) ≠ 0 := by
    rw [sparse_cube_eq_ball xU (by positivity)]
    exact (Metric.measure_ball_pos volume xU (by positivity)).ne'
  have hΔfin := momRatio_avgLpNorm_ne_top (f := fun z => bb z - bh z) hWo hΔLp
  have hρ2d : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; norm_num
  -- the hypotheses of `sparse_comparison`
  have hε : S.bigL h * S.eps h ≤ T0 ^ (-(3 / 2 : ℝ)) := by
    rw [mul_comm, hT0def, momGlue_T0_pow hrh.le]
    exact momRatio_eps_mul_ratio_le S hd0 h
  have hecell : ∀ q : Fin d → ℤ, ¬ marked q →
      avgLpNorm (2 * d : ℕ) (momCell (S.r h) q)
          (fun x => vecEuclideanNorm (gaugedDrift a bh Fh.rho Fh.drho Fh.dh x)) ≤
        ENNReal.ofReal (S.eps h / S.r h) := fun q hq => by
    rw [momGlue_avgLpNorm_cell hrh]
    exact (hunm q hq).2
  have hlogρ : ∀ x ∈ Ωh, |Real.log (Fh.rho x)| ≤ 1 / 10 := fun x hx =>
    momGlue_abs_log_le ((hΩ x hx).trans (by linarith only [hce]))
  have hDm : AEStronglyMeasurable (momRatioDrift a bb bh Fh)
      (volume.restrict (centeredAxisCube xU Rs)) :=
    (AEMeasurable.of_eval fun i => (hrest (hDLp i)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hDL : MemLp (fun x => vecEuclideanNorm (momRatioDrift a bb bh Fh x))
      (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (centeredAxisCube xU Rs)) := by
    rw [hρ2d]; exact momGlue_memLp_norm fun i => hrest (hDLp i)
  have hem : AEStronglyMeasurable
      (fun x => vecEuclideanNorm (gaugedDrift a bh Fh.rho Fh.drho Fh.dh x))
      (volume.restrict (centeredAxisCube xU Rs)) :=
    momRatio_memLp_norm fun i => hrest (heLp i)
  have hΔm : AEStronglyMeasurable (fun x => vecEuclideanNorm (bb x - bh x))
      (volume.restrict (cube xU (4 * R))) := momRatio_memLp_norm hΔLp
  have haT : AEMeasurable aT (volume.restrict (centeredAxisCube xU Rs)) :=
    (by
      have h1 : AEStronglyMeasurable (β := Fin d → Fin d → ℝ) aT volume := hmeasT
      exact h1.aemeasurable.restrict)
  have hbd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (centeredAxisCube xU Rs), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (aT x) ξ) ≤ B * vecEuclideanNorm ξ :=
    ⟨B, (ae_restrict_iff' hVo.measurableSet).mpr (Filter.Eventually.of_forall hBd)⟩
  have hratio : ∀ (x₀ : Vec d) (s : ℝ), S.r h / 100 ≤ s → s ≤ S.bigL h * S.r h →
      eBall x₀ (2 * s) ⊆ cube xU (4 * R) →
      (∀ j, marked j → Disjoint (momCell (S.r h) j) (eBall x₀ (2 * s))) →
      ∀ y ∈ eBall x₀ (s / 2), ∀ y' ∈ eBall x₀ (s / 2),
        |Real.log (v y) - Real.log (v y')| ≤ max CR 0 * (1 + T0 ^ 3 * s *
          (avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s))
            (fun x => vecEuclideanNorm (bb x - bh x))).toReal) := by
    intro x₀ s hs1 hs2 hsub hdisj y hy y' hy'
    have hs2' : s ≤ S.r (h + 1) := by rw [← hLh]; exact hs2
    have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs1
    have h2s : (0 : ℝ) < 2 * s := by positivity
    have hsubK : eBall x₀ (2 * s) ⊆ euclideanClosedBall x₀ (2 * s) := by
      rw [← harnack_euclideanBall_eq_eBall h2s]
      exact euclideanBall_subset_euclideanClosedBall _ _
    have hKc := isCompact_euclideanClosedBall x₀ h2s.le
    have hunm' : ∀ j : Fin d → ℤ, (momCell (S.r h) j ∩ eBall x₀ (2 * s)).Nonempty →
        (∀ x ∈ momCell (S.r h) j, (S.r h ^ K.delta1 α)⁻¹ ≤ Fh.rho x ∧
          Fh.rho x ≤ S.r h ^ K.delta1 α) ∧
        avgLpNorm (2 * d : ℕ) (cube (S.r h • latticePoint j) (S.r h))
            (fun y => vecEuclideanNorm (gaugedDrift a bh Fh.rho Fh.drho Fh.dh y)) ≤
          ENNReal.ofReal (S.eps h / S.r h) := fun j hj =>
      hunm j fun hmk => (Set.not_disjoint_iff_nonempty_inter.mpr hj) (hdisj j hmk)
    have h1 := hrat h H hH x₀ s hs1 hs2' a bb bh Fb Fh ha.restrict (ae_restrict_of_ae
      (hA2)) (fun i => (hbb _ hKc i).mono_measure (Measure.restrict_mono_set volume hsubK))
      (fun i => (hbh _ hKc i).mono_measure (Measure.restrict_mono_set volume hsubK)) hρb hhb hskb
      hcb hpb hρh hhh hskh hch hph hchh (ae_restrict_of_ae hcon)
      (ae_restrict_of_ae_restrict_of_subset (hsub.trans hWQ) heb) hunm' y hy y' hy'
    rw [hv y, hv y']
    refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    positivity
  have hHV' : ∀ j, Hf j ⊆ centeredAxisCube xU Rs := fun j => by rw [hVball]; exact hHV j
  have hfills' : ∀ q ∈ M, momCell (S.r h) q ∩ centeredAxisCube xU Rs ⊆ ⋃ j, Hf j := fun q hq => by
    rw [hVball]; exact hfills q hq
  have hsubU : (⋃ j, Hf j) ⊆ HU := by
    refine iUnion_subset fun j => ?_
    obtain ⟨i, hi, hj⟩ := hHfill j
    rw [hj]
    exact hHU _ (closedBall_subset_cubeUnion hi (Metric.mem_closedBall_self (by positivity)))
  have hxm : x ∈ (cube xU (26 / 10 * R) \ ⋃ j, Hf j) ∩ Ωh :=
    ⟨⟨hx.1.1, fun h' => hx.1.2 (hsubU h')⟩, hx.2⟩
  have hym : y ∈ (cube xU (26 / 10 * R) \ ⋃ j, Hf j) ∩ Ωh :=
    ⟨⟨hy.1.1, fun h' => hy.1.2 (hsubU h')⟩, hy.2⟩
  exact hmain xU (S.r h) R LU (S.bigL h) Rs w T0 (S.eps h) marked M Fh.rho Fb.rho Ωh aT
    (gaugedDrift a bh Fh.rho Fh.drho Fh.dh) (fun z => bb z - bh z) (momRatioDrift a bb bh Fh) v k Hf
    Qf hrh hR hLU1 hLU2 hT1 heps hε hcard hM (fun q hq => (hunm q hq).1) hecell hlogρ hch hcb hph
    hpb hv (fun x => rfl) hDm hDL hem hΔm hΔfin haT hbd hell hveq hratio hHc hHV' hHdisj hconn
    hQcover hQdisj hQM hsep hfills' hRs1 hRs2 hw1 hshell x hxm y hym

end IsotropicDrift.Construction

end

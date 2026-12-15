/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchBounds.Terms
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.PatchBounds.Solenoidal
import IsotropicDrift.Foundations.PatchBounds.DisjointSum
import IsotropicDrift.Foundations.PatchBounds.DbarBound
import IsotropicDrift.Foundations.PatchCore.Enlargements
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.SweepInput
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The sup bound of the sweep potential

The bound of `|P|` of Section 11, before the estimates of `∇d_F`: p.sweep(iii) applied
to `J = Π_D χ Y - Σ_j a_j` with `V_A = D ∩ U'`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ} {p : ConstructionParams d} {C₀ : ℝ} {n tr : ℕ} {H : Set (Label d)}
  {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
  {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
  {F : Vec d → Vec d} {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d}

/-- The norm of `Π_D χ Y` off `V` (Section 11, the term `1_D F` included). -/
private theorem patch_weighted_current_norm_le (hd : 3 ≤ d) (g : PatchGeometry p n H D)
    (hp : PatchHyp p C₀ n H tr D a ρ Dρ h Dh) (hdata : PatchData D (gaugedCoeff a ρ h) F v Dv ξ)
    {DdF : Vec d → Vec d}
    (hDdF : VecMemLp (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius)) DdF)
    {V : Set (Vec d)} (hV : MeasurableSet V)
    (hUV : ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆ V) :
    vecLpNorm (2 * d : ℕ) (univ \ V) (fun x =>
        ((∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x) •
          patchCurrent (gaugedCoeff a ρ h) D F Dv ξ DdF x) ≤
      2 * vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
            (vecIndicator Vᶜ DdF) +
        vecLpNorm (2 * d : ℕ) D.carrier F +
        vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator Vᶜ
          (fun y => matTVec (gaugedCoeff a ρ h y) (Dv y) + ξ y)) := by
  classical
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let c := gaugedCoeff a ρ h
  let Y := patchCurrent c D F Dv ξ DdF
  let w : Vec d → ℝ := fun x =>
    (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x
  let Z : Vec d → Vec d := fun y => matTVec (c y) (Dv y) + ξ y
  have hR := g.radius_pos D (g.hole D (mem_insert D _))
  have hWm : MeasurableSet W := (eBall_isOpen _ _).measurableSet
  have hWB : W ⊆ eBall D.rootCenter (1.8 * D.rootRadius) := patch_ball_sub_equation g
  have hDm : MeasurableSet D.carrier := by
    have hD := g.hole D (mem_insert D _)
    have hu : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList H))) :=
      isOpen_iUnion fun Q => isOpen_iUnion fun _ =>
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    exact hu.connectedComponentIn.measurableSet
  have hDW : D.carrier ⊆ W := g.carrier_sub.trans
    (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) hR.le))
  let G₁ : Vec d → ℝ := W.indicator fun x => vecEuclideanNorm (vecIndicator Vᶜ DdF x)
  let G₂ : Vec d → ℝ := D.carrier.indicator fun x => vecEuclideanNorm (F x)
  let G₃ : Vec d → ℝ := D.carrier.indicator fun x => vecEuclideanNorm (vecIndicator Vᶜ Z x)
  have hind : ∀ G : Vec d → Vec d, (fun x => vecEuclideanNorm (vecIndicator Vᶜ G x)) =
      Vᶜ.indicator (fun x => vecEuclideanNorm (G x)) := by
    intro G
    funext x
    by_cases hx : x ∈ Vᶜ
    · rw [vecIndicator, ite_eq_left hx, indicator_of_mem hx]
    · rw [vecIndicator, ite_eq_right hx, indicator_of_notMem hx,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
  have hnorm : ∀ (S : Set (Vec d)) (G : Vec d → Vec d), (∀ i, AEStronglyMeasurable
        (fun x => G x i) (volume.restrict S)) →
      AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict S) := by
    intro S G hG
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i => (hG i).aemeasurable).aestronglyMeasurable
  have hG1m : AEStronglyMeasurable G₁ volume := by
    refine (aestronglyMeasurable_indicator_iff hWm).mpr ?_
    rw [hind]
    exact (hnorm W DdF fun i => (hDdF i).aestronglyMeasurable).indicator hV.compl
  have hG2m : AEStronglyMeasurable G₂ volume :=
    (aestronglyMeasurable_indicator_iff hDm).mpr
      (hnorm D.carrier F fun i => (hdata.1 i).aestronglyMeasurable)
  have hZm : ∀ i, AEStronglyMeasurable (fun x => Z x i) (volume.restrict D.carrier) := by
    intro i
    have hcm : AEStronglyMeasurable c (volume.restrict D.carrier) :=
      (aestronglyMeasurable_patch_coeff hp).mono_measure
        (Measure.restrict_mono_set _ (hDW.trans hWB))
    have hDvm : ∀ k, AEStronglyMeasurable (fun x => Dv x k) (volume.restrict D.carrier) :=
      fun k => (hdata.2.2.2.1 k).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set _ (subset_univ _))
    have hξm : AEStronglyMeasurable (fun x => ξ x i) (volume.restrict D.carrier) :=
      (hdata.2.2.2.2.1 i).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set _ (subset_univ _))
    refine AEStronglyMeasurable.add (AEMeasurable.aestronglyMeasurable ?_) hξm
    change AEMeasurable (fun x => ∑ k, c x k i * Dv x k) (volume.restrict D.carrier)
    exact Finset.aemeasurable_fun_sum _ fun k _ =>
      ((continuous_id.matrix_elem k i).comp_aestronglyMeasurable hcm).aemeasurable.mul
        (hDvm k).aemeasurable
  have hG3m : AEStronglyMeasurable G₃ volume := by
    refine (aestronglyMeasurable_indicator_iff hDm).mpr ?_
    rw [hind]
    exact (hnorm D.carrier Z hZm).indicator hV.compl
  -- the pointwise bound off `V`
  have hpt : ∀ᵐ x ∂volume.restrict (univ \ V),
      vecEuclideanNorm (w x • Y x) ≤ 2 * G₁ x + (G₂ x + G₃ x) := by
    obtain ⟨_, _, _, _, _, ⟨S, _, hSD, hS⟩, _⟩ := hdata
    filter_upwards [ae_restrict_of_ae (patch_ae_matTVec_le hp), ae_restrict_of_ae hS,
      ae_restrict_mem (MeasurableSet.univ.diff hV)] with x hc hS hxV
    have hG1 : 0 ≤ G₁ x := indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _
    have hG2 : 0 ≤ G₂ x := indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _
    have hG3 : 0 ≤ G₃ x := indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) _
    by_cases hw : w x = 0
    · rw [hw, zero_smul, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    have hxW : x ∈ W := by
      by_contra hxW
      exact hw (patch_weight_eq_zero g hxW)
    have hxU : x ∉ ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) :=
      fun h => hxV.2 (hUV h)
    have hG1x : G₁ x = vecEuclideanNorm (DdF x) := by
      simp only [G₁, indicator_of_mem hxW, vecIndicator,
        ite_eq_left (show x ∈ Vᶜ from hxV.2)]
    have hsplit : Y x = matTVec (c x) (DdF x) +
        (vecIndicator D.carrier F x + Z x) := by
      funext i
      simp only [Y, Z, patchCurrent, matTVec, matVecMul, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring
    have hw1 : vecEuclideanNorm (w x • Y x) ≤ vecEuclideanNorm (Y x) := by
      have h := patch_weight_nonneg_le_one g x
      rw [vecEuclideanNorm_smul, abs_of_nonneg h.1]
      exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) h.2
    have h1 : vecEuclideanNorm (matTVec (c x) (DdF x)) ≤ 2 * G₁ x := by
      rw [hG1x]
      exact hc (hWB hxW) hxU _
    have h2 : vecEuclideanNorm (vecIndicator D.carrier F x + Z x) ≤ G₂ x + G₃ x := by
      by_cases hxD : x ∈ D.carrier
      · have e2 : G₂ x = vecEuclideanNorm (vecIndicator D.carrier F x) := by
          simp only [G₂, indicator_of_mem hxD, vecIndicator, ite_eq_left hxD]
        have e3 : G₃ x = vecEuclideanNorm (Z x) := by
          simp only [G₃, indicator_of_mem hxD, vecIndicator,
            ite_eq_left (show x ∈ Vᶜ from hxV.2)]
        rw [e2, e3]
        exact vecEuclideanNorm_add_le _ _
      · have h0 := hS fun h => hxD (hSD h)
        have hZ0 : Z x = 0 := by
          funext i
          simp only [Z, h0.2.1, h0.2.2, matTVec, matVecMul, Pi.add_apply, Pi.zero_apply,
            mul_zero, Finset.sum_const_zero, add_zero]
        have hF0 : vecIndicator D.carrier F x = 0 := by
          rw [vecIndicator, ite_eq_right hxD]
        rw [hF0, hZ0, add_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact add_nonneg hG2 hG3
    refine hw1.trans ?_
    rw [hsplit]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add h1 h2)
  -- the norms
  have hsumm : AEStronglyMeasurable (fun x => w x • Y x) (volume.restrict (univ \ V)) :=
    (patch_weighted_current_measurable g hp hdata hDdF).restrict
  have hbound : vecLpNorm q (univ \ V) (fun x => w x • Y x) ≤
      eLpNorm ((2 : ℝ) • G₁ + (G₂ + G₃)) q volume := by
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := univ \ V)))
    refine eLpNorm_mono_ae_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hsumm) ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx
  refine hbound.trans ((eLpNorm_add_le hq).trans ?_)
  rw [add_assoc]
  refine add_le_add ?_ ((eLpNorm_add_le hq).trans (add_le_add ?_ ?_))
  · rw [eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = 2 by
      rw [Real.enorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat]]
    exact le_of_eq (congrArg _ (eLpNorm_indicator_eq_eLpNorm_restrict hWm))
  · exact (eLpNorm_indicator_eq_eLpNorm_restrict hDm).le
  · exact (eLpNorm_indicator_eq_eLpNorm_restrict hDm).le

/-- **The sup bound of `P`** (Section 11), in terms of `‖1_{ℝ^d ∖ V} ∇d_F‖` and
`‖1_{V_ext} ∇d_F‖`. -/
theorem patch_P_core (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (kit : Kit d), KitSpec κ p kit →
      κ.Standing p →
      ∀ (n : ℕ) (H : Set (Label d)) (D : Hole d), PatchGeometry p n H D →
      ∀ (C₀ : ℝ) (tr : ℕ) (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C₀ n H tr D a ρ Dρ h Dh →
        let Us := dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩
        let Vs := dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩
        let Us' := dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩
        IsIncreasingPairBalls p n Vs Us' → ballsSet Us ⊆ ballsSet Vs →
        ballsSet Vs ⊆ ballsSet Us' → ballsSet Us' ⊆ (⋃ D' ∈ holes p H, D'.carrier) →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) (out : PatchOut d),
        IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F v Dv ξ out →
      ∀ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF →
        IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF →
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
              (D.carrier ∩ ballsSet Us') →
            ENNReal.ofReal (matNorm (out.P x)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) *
                  (1.65 * D.rootRadius) ^ (1 / 2 : ℝ)) *
                (2 * vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
                      (vecIndicator (ballsSet Vs)ᶜ DdF) +
                  vecLpNorm (2 * d : ℕ) D.carrier F +
                  vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator (ballsSet Vs)ᶜ
                    (fun y => matTVec (gaugedCoeff a ρ h y) (Dv y) + ξ y)) +
                  ENNReal.ofReal (C * n) *
                    vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * D.rootRadius))
                      (vecIndicator (Vext p H) DdF)) := by
  obtain ⟨CL, hCL, hlift⟩ := patch_lift_terms hd κ
  refine ⟨CL, hCL, ?_⟩
  intro p kit hKit hκ n H D g C₀ tr a ρ Dρ h Dh hp Us Vs Us' hpair hUV hVU hU' F v Dv ξ out
    hout dF DdF hsol hreg
  obtain ⟨hdata, dF', DdF', Dχ, Dω, hsol', hχm, hχw, hω, hP, _⟩ := patch_out_unpack hout
  classical
  let c := gaugedCoeff a ρ h
  let W := eBall D.rootCenter (1.65 * D.rootRadius)
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hqt : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hR : 0 < D.rootRadius := g.radius_pos D (g.hole D (mem_insert D _))
  have hWB : W ⊆ B := patch_ball_sub_equation g
  obtain ⟨hdeq, hgeq⟩ := patch_dF_unique hd g hp hdata.1 hsol hsol'
  have hreg' := isW1pLocOnWithGrad_congr_ae hreg hdeq hgeq
  have hDdF' := patch_grad_memLp g hreg'
  let Y := patchCurrent c D F Dv ξ DdF'
  let I := patchNeighbors p H D
  let w : Vec d → ℝ := fun x =>
    (∏ᶠ j ∈ I, (1 - holeCutoff p H j x)) * holeCutoff p H D x
  let aj := patchLift p kit H D Dχ Dω Y
  have hU : ballsSet Us ⊆ ⋃ D' ∈ holes p H, D'.carrier := (hUV.trans hVU).trans hU'
  have hfin : (insert D I).Finite := g.finite.insert D
  let s := hfin.toFinset
  have hs : ∀ j, j ∈ s ↔ j ∈ insert D I := fun j => hfin.mem_toFinset
  have hL := fun j (hj : j ∈ s) => hlift p kit.lift hKit.1 hκ n H D g C₀ tr a ρ Dρ h Dh hp hU F v
    Dv ξ hdata dF' DdF' hsol' hDdF' Dχ Dω hχm hχw hω j ((hs j).mp hj)
  have ham : ∀ j ∈ s, AEStronglyMeasurable (aj j) volume := by
    intro j hj
    refine (aemeasurable_pi_iff.mpr fun i => ?_).aestronglyMeasurable
    have h := ((hL j hj).2.2.1 i).aestronglyMeasurable.aemeasurable
    rwa [Measure.restrict_univ] at h
  have hgradW : AEStronglyMeasurable DdF' (volume.restrict W) :=
    (aemeasurable_pi_iff.mpr fun i =>
      (hDdF' i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  -- `a_j ∈ L^{2d}`
  have haLp : ∀ j ∈ s, MemLp (aj j) q volume := by
    intro j hj
    have hfinite : vecLpNorm q (clearA j.rootCenter j.rootRadius \
        obstacleSet (holeBalls p H)) DdF' < ⊤ := by
      have hsub : clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) ⊆ W :=
        sdiff_subset.trans ((patch_clearA_sub_clearAplus g ((hs j).mp hj)).trans
          (patch_clearAplus_sub g ((hs j).mp hj)))
      have hsumm : MemLp (fun x => ∑ i, ‖DdF' x i‖) q (volume.restrict
          (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) :=
        memLp_finsetSum _ fun i _ =>
          ((hDdF' i).mono_measure (Measure.restrict_mono_set _ hsub)).norm
      have hmem : MemLp (fun x => vecEuclideanNorm (DdF' x)) q (volume.restrict
          (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) := by
        refine hsumm.mono' (continuous_vecEuclideanNorm.comp_aestronglyMeasurable
          (hgradW.mono_measure (Measure.restrict_mono_set _ hsub))) (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        simpa only [Real.norm_eq_abs] using vecEuclideanNorm_le_sum_abs (DdF' x)
      exact hmem
    have h1 : vecLpNorm q univ (aj j) < ⊤ :=
      (hL j hj).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)
    unfold vecLpNorm at h1
    rw [Measure.restrict_univ] at h1
    refine lt_of_le_of_lt (eLpNorm_mono_ae (ham j hj) (ae_of_all _ fun x => ?_)) h1
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact norm_le_vecEuclideanNorm _
  have haW : ∀ j ∈ s, ∀ᵐ x ∂volume, x ∉ W → aj j x = 0 := by
    intro j hj
    filter_upwards [(hL j hj).2.1] with x hx hxW
    exact hx fun h => hxW (patch_clearAplus_sub g ((hs j).mp hj) h)
  -- the current `J`
  let J : Vec d → Vec d := fun x => w x • Y x - ∑ j ∈ s, aj j x
  have hJeq : patchJ p kit H D Dχ Dω Y = J := by
    funext x
    have he : (∑ᶠ j ∈ insert D I, aj j x) = ∑ j ∈ s, aj j x :=
      finsum_mem_eq_finite_toFinset_sum _ hfin
    change w x • Y x - (∑ᶠ j ∈ insert D I, aj j x) = _
    rw [he]
  have hJLp : MemLp J q volume := by
    have h1 : MemLp (fun x => w x • Y x) q volume :=
      patch_weighted_current_memLp g hp hdata hDdF' le_rfl
    have h2 : MemLp (fun x => ∑ j ∈ s, aj j x) q volume := memLp_finsetSum s haLp
    exact h1.sub h2
  have hdiv : IsDivFreeOn univ J := by
    have hq2 : (2 : ℝ≥0∞) ≤ q := by
      dsimp only [q]; exact_mod_cast (show 2 ≤ 2 * d by omega)
    have h4 : (2 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 4 * d by omega)
    refine patch_current_divFree hd g hp hdata hsol' hDdF' hχm hχw hω aj s hs (fun j hj => ?_)
      (fun j hj => (hL j hj).2.2.2.2.2) (fun j hj => (hL j hj).2.2.2.1)
    have hR' := g.radius_pos j (g.hole j ((hs j).mp hj))
    let T := eBall j.rootCenter (1.62 * j.rootRadius)
    have hTm : MeasurableSet T := (eBall_isOpen _ _).measurableSet
    have : IsFiniteMeasure (volume.restrict T) := patch_isFiniteMeasure_ball _ _
    have hT : MemLp (aj j) 2 (volume.restrict T) :=
      MemLp.of_eval fun i => by
        have h := ((hL j hj).2.2.1 i)
        exact (h.mono_measure (Measure.restrict_mono_set _ (subset_univ T))).mono_exponent h4
    have hind : T.indicator (aj j) =ᵐ[volume] aj j := by
      filter_upwards [(hL j hj).2.1] with x hx
      by_cases hxT : x ∈ T
      · rw [indicator_of_mem hxT]
      · rw [indicator_of_notMem hxT]
        exact (hx fun h => hxT h.2).symm
    exact ((memLp_indicator_iff_restrict hTm).mpr hT).ae_eq hind
  have hset : SweepSetting Us' D.rootCenter (1.65 * D.rootRadius) SweepDomain.outward J := by
    refine ⟨mul_pos (by norm_num) hR, ?_, hdiv, ?_⟩
    · intro i
      change MemLp (fun x => J x i) q (volume.restrict univ)
      rw [Measure.restrict_univ]
      exact hJLp.eval i
    · have hall : ∀ᵐ x ∂volume, ∀ j ∈ s, x ∉ W → aj j x = 0 :=
        (ae_ball_iff s.countable_toSet).mpr haW
      filter_upwards [hall] with x hx hxW
      change w x • Y x - ∑ j ∈ s, aj j x = 0
      rw [show w x = 0 from patch_weight_eq_zero g hxW, zero_smul,
        Finset.sum_eq_zero fun j hj => hx j hj hxW, sub_zero]
  have hJzero : ∀ D' ∈ holeSet H, D' ≠ D → ∀ᵐ x ∂volume, x ∈ D'.carrier → J x = 0 := by
    intro D' hD' hne
    have hall : ∀ᵐ x ∂volume, ∀ j ∈ s, x ∈ obstacleSet (holeBalls p H) → aj j x = 0 :=
      (ae_ball_iff s.countable_toSet).mpr fun j hj => (hL j hj).2.2.2.2.1
    filter_upwards [hall] with x hx hxD
    have hxK := patch_carrier_sub_obstacle g hD' hxD
    change w x • Y x - ∑ j ∈ s, aj j x = 0
    rw [show w x = 0 from g.zero_on D' hD' hne x hxD, zero_smul,
      Finset.sum_eq_zero fun j hj => hx j hj hxK, sub_zero]
  have hinput := patch_outward_sweepInput (Vs := Vs) (Us' := Us') hR g.carrier_sub hU' hset
    hJzero
  have hVA := union_components_inside_patch_hole (g.hole D (mem_insert D _))
    (U' := ballsSet Us') hU'
  dsimp only at hinput
  have hconcl := ((hKit.2.2.2.2.2.1 hκ n).1 Vs Us' hpair D.rootCenter (1.65 * D.rootRadius)
    SweepDomain.outward _).1 J hinput
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hiii⟩ := hconcl
  -- the norm of `J` off `V`
  have hVm : MeasurableSet (ballsSet Vs) :=
    (isOpen_biUnion fun _ _ => eBall_isOpen _ _).measurableSet
  let G : Vec d → ℝ := fun x => vecEuclideanNorm (vecIndicator (Vext p H) DdF' x)
  have hGm : AEStronglyMeasurable G (volume.restrict W) := by
    have he : G = (Vext p H).indicator (fun x => vecEuclideanNorm (DdF' x)) := by
      funext x
      by_cases hx : x ∈ Vext p H
      · simp only [G, vecIndicator, ite_eq_left hx, indicator_of_mem hx]
      · simp only [G, vecIndicator, ite_eq_right hx, indicator_of_notMem hx,
          vecEuclideanNorm_eq_zero_iff.mpr rfl]
    rw [he]
    exact (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hgradW).indicator
      isClosed_closure.isOpen_compl.measurableSet
  have hsumA : vecLpNorm q univ (fun x => ∑ j ∈ s, aj j x) ≤
      ((Finset.Icc 9 (n + 1)).card : ℝ≥0∞) *
        (ENNReal.ofReal CL * eLpNorm G q (volume.restrict W)) := by
    refine patch_sum_generations_le hq hqt s (holeGen p H) (Finset.Icc 9 (n + 1))
      (fun j hj => g.gen j ((hs j).mp hj)) (fun j => clearAplus j.rootCenter j.rootRadius)
      (fun j _ => (patch_isOpen_annulus _ _ _).measurableSet)
      (fun i hi j hj hne heq => g.separated i ((hs i).mp hi) j ((hs j).mp hj) hne heq)
      aj ham (fun j hj => (hL j hj).2.1) W
      (fun j hj => patch_clearAplus_sub g ((hs j).mp hj)) G hGm _ (fun j hj => ?_)
    have hAm : MeasurableSet (clearA j.rootCenter j.rootRadius) :=
      (patch_isOpen_annulus _ _ _).measurableSet
    have hsub := patch_clearA_sub_clearAplus g ((hs j).mp hj)
    refine (hL j hj).1.trans (mul_le_mul_right ?_ _)
    refine (patch_norm_off_obstacle_le g hAm (hgradW.mono_measure
      (Measure.restrict_mono_set _
        (hsub.trans (patch_clearAplus_sub g ((hs j).mp hj))))) q).trans ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub)
  have hcard : (Finset.Icc 9 (n + 1)).card ≤ n := by
    rw [Nat.card_Icc]
    have := g.stage
    omega
  have hGeq : eLpNorm G q (volume.restrict W) =
      vecLpNorm q W (vecIndicator (Vext p H) DdF) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hgeq] with x hx
    by_cases h : x ∈ Vext p H
    · simp only [G, vecIndicator, ite_eq_left h, hx]
    · simp only [G, vecIndicator, ite_eq_right h]
  have hAeq : vecLpNorm q W (vecIndicator (ballsSet Vs)ᶜ DdF') =
      vecLpNorm q W (vecIndicator (ballsSet Vs)ᶜ DdF) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hgeq] with x hx
    by_cases h : x ∈ (ballsSet Vs)ᶜ
    · simp only [vecIndicator, ite_eq_left h, hx]
    · simp only [vecIndicator, ite_eq_right h]
  have hJV : vecLpNorm q (univ \ ballsSet Vs) J ≤
      2 * vecLpNorm q W (vecIndicator (ballsSet Vs)ᶜ DdF) +
        vecLpNorm q D.carrier F +
        vecLpNorm q D.carrier (vecIndicator (ballsSet Vs)ᶜ
          (fun y => matTVec (c y) (Dv y) + ξ y)) +
        ENNReal.ofReal (CL * n) * vecLpNorm q W (vecIndicator (Vext p H) DdF) := by
    have hwY := (patch_weighted_current_measurable g hp hdata hDdF').restrict
      (s := univ \ ballsSet Vs)
    have hsm : AEStronglyMeasurable (fun x => ∑ j ∈ s, aj j x) volume :=
      Finset.aestronglyMeasurable_fun_sum s ham
    have htri := patch_vecLpNorm_add_le (W := univ \ ballsSet Vs) hq
      (A := fun x => w x • Y x) (B := fun x => -∑ j ∈ s, aj j x) hwY hsm.neg.restrict
    simp only [← sub_eq_add_neg] at htri
    have hneg : vecLpNorm q (univ \ ballsSet Vs) (fun x => -∑ j ∈ s, aj j x) ≤
        vecLpNorm q univ (fun x => ∑ j ∈ s, aj j x) := by
      unfold vecLpNorm
      simp only [vecEuclideanNorm_neg]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (subset_univ _))
    have h1 := patch_weighted_current_norm_le hd g hp hdata hDdF' hVm hUV
    rw [hAeq] at h1
    refine htri.trans (add_le_add h1 (hneg.trans (hsumA.trans ?_)))
    rw [hGeq, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [mul_comm CL, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast hcard) _
  -- conclusion
  filter_upwards [hP] with x hx hxm
  have hxW : x ∈ W := hxm.1
  rw [hx, indicator_of_mem hxW]
  change ENNReal.ofReal (matNorm (kit.sweepTheta n Vs Us' D.rootCenter (1.65 * D.rootRadius)
    SweepDomain.outward _ (patchJ p kit H D Dχ Dω Y) x)) ≤ _
  rw [hJeq]
  refine (hiii x ⟨hxW, ?_⟩).trans (mul_le_mul_right hJV _)
  rw [hVA]
  exact hxm.2

end IsotropicDrift.Foundations.PatchBounds

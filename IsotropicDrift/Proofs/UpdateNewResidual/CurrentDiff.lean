/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.UpdateNewResidual.AnnulusConv
import IsotropicDrift.Proofs.UpdateNewResidual.Coeff
import IsotropicDrift.Proofs.UpdateNewResidual.GenSum
import IsotropicDrift.Proofs.UpdateNewResidual.JqDiff
import IsotropicDrift.Proofs.UpdateNewResidual.LiftBound
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry

/-!
# The difference of two currents (Section 11)

`newres_current_diff`: for `|z'' - z₀| ≤ 2.1 S` and trials that pass the cap test,
`S ‖𝒥𝐪_{z''} - 𝒥𝐪_{z₀}‖_{L̲^{4d}(B_{1.1S}(z₀))} ≤ C (1+n) e_ov`, from the overlap bound
(e.upd.overlap, Section 11), which is the hypothesis `(H-ov)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem newres_current_diff (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
        (z₀ z'' : Fin d → ℤ) (Cov : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z ∈ ({z₀, z''} : Set (Fin d → ℤ)),
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution (eBall (latticePoint z) (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
      capTheta p dat n σ Pm st ω ν z₀ = 1 → capTheta p dat n σ Pm st ω ν z'' = 1 →
      0 ≤ Cov →
      eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
          (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
        ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
          (vecIndicator (Vext p st.labels) fun x =>
            trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
        ENNReal.ofReal (Cov * ovBound p n ν) →
      ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.1 * S))
          (fun x => jQ p kit dat n σ Pm st ω ν z'' x - jQ p kit dat n σ Pm st ω ν z₀ x) ≤
        ENNReal.ofReal (C * (1 + (n : ℝ)) * Cov * ovBound p n ν) := by
  obtain ⟨C₀, hC₀, hConv⟩ := newres_clearAnnulus_lp_conversion (d := d) (by omega)
  let L : ℝ≥0∞ := C₀ * ENNReal.ofReal (5 * κ.C)
  let X : ℝ≥0∞ := ENNReal.ofReal (((1.5 : ℝ) / 1.1) ^ d) ^ (1 / ((4 * d : ℕ) : ℝ≥0∞)).toReal
  have hLtop : L ≠ ⊤ := ENNReal.mul_ne_top hC₀.ne ENNReal.ofReal_ne_top
  have hXtop : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨2 * (X * (1 + L)).toReal, by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearAplus_disjoint hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
    (ForHierarchyScales.and (update_lift_clearDomain hd) (trialCap_obstacles hd))))))))
  intro K α T ⟨hmargin, hfin, hdisj, hclearH, hRamp, hPi, hDomain, hobst⟩ E η Λ kit dat n σ Pm
    st ω ν z₀ z'' Cov
  dsimp only
  intro hKit hstand hH hω hΛ1 hΛ hσ hρ hskew hH3 hD htrial hz hcap₀ hcap'' hCov hov
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨hS1, hrS, -, hroot⟩ := hmargin E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hroot' : ∀ i ∈ oldRoots p st, 0 < i.radius ∧ i.generation ≤ n ∧ i.radius ≤ S / 1000 :=
    fun i hi => ⟨(hroot i hi).1, (hroot i hi).2.1, (hroot i hi).2.2.trans hrS⟩
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hVext : Vext p st.labels = (obstacleSet (oldBalls p st.labels))ᶜ := by
    rw [Vext, ← obstacleSet_oldBalls p st]
  have hK : MeasurableSet (obstacleSet (oldBalls p st.labels)) := isClosed_closure.measurableSet
  have hVm : MeasurableSet (Vext p st.labels) := by rw [hVext]; exact hK.compl
  obtain ⟨hPiC, hPiRange, hPiZero⟩ := hPi n st hH p
  -- domains and gradient bounds of the lift data, for the two centres
  have hdom : ∀ z ∈ ({z₀, z''} : Set (Fin d → ℤ)), ∀ i ∈ annIndex p st S z,
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x)) := by
    intro z hzmem i hi
    exact hDomain n st hH p dat σ Pm ω ν z i hi (hroot i hi.1).1 (hD i hi.1).1 (hD i hi.1).2
      (htrial z hzmem).1 (htrial z hzmem).2
  have hgrad : ∀ i ∈ oldRoots p st, ∀ᵐ x ∂volume.restrict (clearA i.center i.radius),
      vecEuclideanNorm (dat.dlam i x) ≤ 5 / i.radius := by
    intro i hi
    exact ae_restrict_of_ae ((lamAnn_weak_gradient_le_of_ramp_support p st hi (hroot i hi).1
      (hRamp n st hH p i hi) (hD i hi).1 (hD i hi).2).mono fun x hx => hx.1)
  have hliftsupp : ∀ z ∈ ({z₀, z''} : Set (Fin d → ℤ)), ∀ i ∈ annIndex p st S z,
      ∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius →
        liftZI p kit dat n σ Pm st ω ν z i x = 0 := by
    intro z hzmem i hi
    exact (liftZI_support_and_avgLpNorm_le κ p kit dat n σ Pm st ω ν z i hKit hstand hFixed
      (hclearH E η Λ n st hH i hi.1) (hdom z hzmem i hi) (hgrad i hi.1)).2.1
  obtain ⟨t, htmem, hae⟩ := newres_jQ_sub_ae p kit dat n σ Pm st ω ν z₀ z'' hS hz
    (fun i hi => (hroot' i hi).2.2) (fun z => hfin n st hH p S z)
    (fun z hz' => hliftsupp z (by rcases hz' with rfl | rfl <;> simp))
  have hmem₀ : z₀ ∈ ({z₀, z''} : Set (Fin d → ℤ)) := by simp
  have hmem'' : z'' ∈ ({z₀, z''} : Set (Fin d → ℤ)) := by simp
  set B := eBall (latticePoint z₀) (1.1 * S) with hBdef
  set U := eBall (latticePoint z₀) (1.5 * S) with hUdef
  let F : Vec d → Vec d := vecIndicator (Vext p st.labels) fun x =>
    trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x
  let W : Label d → Vec d → Vec d := fun i x =>
    liftZI p kit dat n σ Pm st ω ν z'' i x - liftZI p kit dat n σ Pm st ω ν z₀ i x
  -- the lifts of one annulus
  have hone : ∀ i ∈ t, VecMemLp (4 * d : ℕ) univ (W i) ∧
      (∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius → W i x = 0) ∧
      vecLpNorm (4 * d : ℕ) (clearAplus i.center i.radius) (W i) ≤
        L * vecLpNorm (4 * d : ℕ) (clearA i.center i.radius) F := by
    intro i hi
    obtain ⟨h0, h1, -⟩ := htmem i hi
    exact newres_lift_diff_bound (by omega) κ hConv p kit dat n σ Pm st ω ν z₀ z'' i hKit hstand
      hFixed (hclearH E η Λ n st hH i h0.1) (hdom z₀ hmem₀ i h0) (hdom z'' hmem'' i h1)
      (hgrad i h0.1)
  -- balls
  have hself : vecEuclideanNorm (latticePoint z₀ - latticePoint z₀) = 0 := by
    rw [sub_self]; exact vecEuclideanNorm_eq_zero_iff.mpr rfl
  have hz' : vecEuclideanNorm (latticePoint z₀ - latticePoint z'') ≤ 2.1 * S := by
    rw [vecEuclideanNorm_sub_comm]; exact hz
  have hBU : B ⊆ U := newres_eBall_subset (by rw [hself]; linarith only [hS])
  have hU₀ : U ⊆ eBall (latticePoint z₀) (4 * S) :=
    newres_eBall_subset (by rw [hself]; linarith only [hS])
  have hU'' : U ⊆ eBall (latticePoint z'') (4 * S) :=
    newres_eBall_subset (by linarith only [hz', hS])
  have hq₀ : VecMemLp (2 * d : ℕ) U (trialQ p dat n σ Pm st ω ν z₀) := fun j =>
    ((htrial z₀ hmem₀).1 j).mono_measure (Measure.restrict_mono hU₀ le_rfl)
  have hq'' : VecMemLp (2 * d : ℕ) U (trialQ p dat n σ Pm st ω ν z'') := fun j =>
    ((htrial z'' hmem'').1 j).mono_measure (Measure.restrict_mono hU'' le_rfl)
  have hqd : AEStronglyMeasurable (fun x => trialQ p dat n σ Pm st ω ν z'' x -
      trialQ p dat n σ Pm st ω ν z₀ x) (volume.restrict U) :=
    (AEMeasurable.of_eval (fun j => ((hq'' j).sub (hq₀ j)).aemeasurable)).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F (volume.restrict U) := hqd.indicator hVm
  -- summation over the generations
  have hep : ENNReal.ofReal (((4 * d : ℕ) : ℝ)) = ((4 * d : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  have hAU : ∀ i ∈ t, clearA i.center i.radius ⊆ U := by
    intro i hi x hx
    obtain ⟨h0, h1, y, hyA, hyB⟩ := htmem i hi
    have hr := (hroot' i h0.1).2.2
    have hr0 := (hroot' i h0.1).1
    have hx' : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := hx.2
    have hy' : vecEuclideanNorm (y - i.center) < 1.62 * i.radius := hyA.2
    have hy'' : vecEuclideanNorm (y - latticePoint z₀) < 1.1 * S := hyB
    have t1 := euclidean_dist_triangle x i.center (latticePoint z₀)
    have t2 := euclidean_dist_triangle i.center y (latticePoint z₀)
    rw [vecEuclideanNorm_sub_comm i.center y] at t2
    change vecEuclideanNorm (x - latticePoint z₀) < 1.5 * S
    linarith only [t1, t2, hx', hy', hy'', hr, hS]
  have hW : ∀ i ∈ t, AEStronglyMeasurable (W i) volume := by
    intro i hi
    have h := (hone i hi).1
    exact (AEMeasurable.of_eval (fun j => by
      simpa only [Measure.restrict_univ] using (h j).aemeasurable)).aestronglyMeasurable
  have hgen := newres_gen_sum_le (p := ((4 * d : ℕ) : ℝ)) (by exact_mod_cast
      (show 1 ≤ 4 * d by omega)) n (t := t) (w := W) (U := U) (F := F) (C := L)
    (fun i hi => ⟨(hroot' i (htmem i hi).1.1).1, (hroot' i (htmem i hi).1.1).2.1⟩)
    (fun i hi j hj => hdisj n st hH p i (htmem i hi).1.1 j (htmem j hj).1.1) hAU hFm hW
    (fun i hi => (hone i hi).2.1) (fun i hi => by rw [hep]; exact (hone i hi).2.2)
  rw [hep] at hgen
  -- the current difference on `B`
  set e : ℝ≥0∞ := ((4 * d : ℕ) : ℝ≥0∞) with he
  have he1 : 1 ≤ e := by
    rw [he]; exact_mod_cast (show 1 ≤ 4 * d by omega)
  let T' : Vec d → Vec d := fun x => piAnn p st x • (trialQ p dat n σ Pm st ω ν z'' x -
    trialQ p dat n σ Pm st ω ν z₀ x)
  let G : Vec d → Vec d := fun x => ∑ i ∈ t, W i x
  have hTm : AEStronglyMeasurable T' (volume.restrict B) :=
    hPiC.aestronglyMeasurable.smul (hqd.mono_measure (Measure.restrict_mono hBU le_rfl))
  have hGm : AEStronglyMeasurable G (volume.restrict B) := by
    have : G = ∑ i ∈ t, W i := funext fun x => (Finset.sum_apply x t W).symm
    rw [this]
    exact (Finset.aestronglyMeasurable_sum t hW).restrict
  have hT : vecLpNorm e B T' ≤ vecLpNorm e U F := by
    have h1 : vecLpNorm e B T' ≤ ENNReal.ofReal 1 * vecLpNorm e B F := by
      refine newres_vecLpNorm_le_mul zero_le_one hTm ?_
      refine ae_restrict_of_forall_mem (isOpen_lt (continuous_vecEuclideanNorm.comp
        (continuous_id.sub continuous_const)) continuous_const).measurableSet fun x hx => ?_
      by_cases hxV : x ∈ Vext p st.labels
      · simp only [T', F, vecIndicator, hxV, ite_true, vecEuclideanNorm_smul, one_mul]
        rw [abs_of_nonneg (hPiRange x).1]
        exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hPiRange x).2
      · simp only [T', hPiZero x hxV, zero_smul, vecEuclideanNorm_eq_zero_iff.mpr rfl, F,
          vecIndicator, hxV, ite_false]
        simp
    rw [ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans (newres_vecLpNorm_mono_set hBU F)
  have hjd : vecLpNorm e B (fun x => jQ p kit dat n σ Pm st ω ν z'' x -
      jQ p kit dat n σ Pm st ω ν z₀ x) ≤ vecLpNorm e U F + ((n : ℝ≥0∞) + 1) * L * vecLpNorm e U F := by
    have heq : vecLpNorm e B (fun x => jQ p kit dat n σ Pm st ω ν z'' x -
        jQ p kit dat n σ Pm st ω ν z₀ x) = vecLpNorm e B (fun x => T' x - G x) := by
      unfold vecLpNorm
      refine eLpNorm_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [heq]
    refine (newres_vecLpNorm_sub_le he1 B hTm hGm).trans (add_le_add hT ?_)
    exact (newres_vecLpNorm_mono_set (subset_univ B) G).trans hgen
  -- normalization
  have hB0 : 0 < 1.1 * S := by positivity
  have hU0 : 0 < 1.5 * S := by positivity
  have hvolU : volume U = ENNReal.ofReal (((1.5 : ℝ) / 1.1) ^ d) * volume B := by
    rw [hUdef, hBdef, volume_eBall_scale (latticePoint z₀) (latticePoint z₀) hB0 hU0,
      mul_div_mul_right _ _ hS.ne']
  have hBpos : volume B ≠ 0 := volume_eBall_pos _ hB0
  have hBtop : volume B ≠ ⊤ := volume_eBall_ne_top _ _
  set a : ℝ := (1 / e).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hcpos : volume B ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hBpos) hBtop).ne'
  have hctop : volume B ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha0 hBtop
  have hjd' : vecLpNorm e B (fun x => jQ p kit dat n σ Pm st ω ν z'' x -
      jQ p kit dat n σ Pm st ω ν z₀ x) ≤ (1 + ((n : ℝ≥0∞) + 1) * L) * vecLpNorm e U F := by
    rw [add_mul, one_mul]; exact hjd
  rw [to_normed_update_ball hB0, to_normed_update_ball hU0, hvolU,
    ENNReal.mul_rpow_of_nonneg _ _ ha0] at hjd'
  have hX : ENNReal.ofReal (((1.5 : ℝ) / 1.1) ^ d) ^ a = X := rfl
  rw [hX] at hjd'
  have havg : vecAvgLpNorm e B (fun x => jQ p kit dat n σ Pm st ω ν z'' x -
      jQ p kit dat n σ Pm st ω ν z₀ x) ≤ (1 + ((n : ℝ≥0∞) + 1) * L) * X * vecAvgLpNorm e U F := by
    refine (ENNReal.mul_le_mul_iff_right hcpos hctop).mp ?_
    calc _ ≤ _ := hjd'
      _ = _ := by ring
  -- the gradient of the difference of the trials
  have hrem : removedSet p n st.labels ⊆ obstacleSet (oldBalls p st.labels) :=
    (hobst E η Λ n st hH).2.1.trans (hobst E η Λ n st hH).2.2.1
  have hcoef := newres_transCoeff_le_two (σ := σ) (Pm := Pm) (by omega) hω hΛ1 hΛ hσ hρ hskew
    hH3 hrem
  have hFle : vecAvgLpNorm e U F ≤ ENNReal.ofReal 2 * vecAvgLpNorm e U
      (vecIndicator (Vext p st.labels) fun x =>
        trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) :=
    newres_vecAvgLpNorm_le_mul (by norm_num) hFm (ae_restrict_of_ae
      (newres_vecIndicator_trialQ_sub_le (by omega) hcoef hcap₀ hcap''))
  have hov' : ENNReal.ofReal S * vecAvgLpNorm e U
      (vecIndicator (Vext p st.labels) fun x =>
        trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
      ENNReal.ofReal (Cov * ovBound p n ν) := le_trans le_add_self hov
  -- the final constants
  have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1 := le_add_self
  have hfac : (1 + ((n : ℝ≥0∞) + 1) * L) ≤ ((n : ℝ≥0∞) + 1) * (1 + L) := by
    rw [mul_add, mul_one]
    exact add_le_add hn1 le_rfl
  have hT0 : 0 ≤ (X * (1 + L)).toReal := ENNReal.toReal_nonneg
  have hconst : ENNReal.ofReal (2 * (X * (1 + L)).toReal * (1 + (n : ℝ))) =
      2 * (X * (1 + L)) * ((n : ℝ≥0∞) + 1) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hXtop (ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, hLtop⟩)), ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, add_comm (1 : ℝ≥0∞) (n : ℝ≥0∞)]
  have hCnn : 0 ≤ 2 * (X * (1 + L)).toReal * (1 + (n : ℝ)) := by positivity
  calc ENNReal.ofReal S * vecAvgLpNorm e B (fun x => jQ p kit dat n σ Pm st ω ν z'' x -
        jQ p kit dat n σ Pm st ω ν z₀ x)
      ≤ ENNReal.ofReal S * ((1 + ((n : ℝ≥0∞) + 1) * L) * X * (ENNReal.ofReal 2 *
        vecAvgLpNorm e U (vecIndicator (Vext p st.labels) fun x =>
          trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x))) :=
        mul_le_mul_right (havg.trans (mul_le_mul_right hFle _)) _
    _ = ((1 + ((n : ℝ≥0∞) + 1) * L) * X * ENNReal.ofReal 2) * (ENNReal.ofReal S *
        vecAvgLpNorm e U (vecIndicator (Vext p st.labels) fun x =>
          trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x)) := by ring
    _ ≤ (2 * (X * (1 + L)) * ((n : ℝ≥0∞) + 1)) * ENNReal.ofReal (Cov * ovBound p n ν) := by
        refine mul_le_mul' ?_ hov'
        rw [ENNReal.ofReal_ofNat]
        calc (1 + ((n : ℝ≥0∞) + 1) * L) * X * 2 ≤ (((n : ℝ≥0∞) + 1) * (1 + L)) * X * 2 := by
              gcongr
          _ = _ := by ring
    _ = _ := by
        rw [← hconst, ← ENNReal.ofReal_mul hCnn]
        congr 1
        ring

end IsotropicDrift.Construction

end

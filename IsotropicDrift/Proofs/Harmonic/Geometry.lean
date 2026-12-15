/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Foundations.Flattening.Weights
import IsotropicDrift.Proofs.Harmonic.Sampling
import IsotropicDrift.Proofs.Extension.Topology
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Topology.Compactness.LocallyFinite

/-! # Retained geometry for the harmonic approximation

The finite family consists of the retained balls meeting the concentric
ball of radius 1.58 times the working scale. The lower bound on the base
exponent supplies the paid-length estimate for their dilates.
-/

public section

open Set PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.HarnackCore
open GoodLambda (norm_sub_triangle eBall_eq_roundBall)

variable {d : ℕ}

private theorem etaExt_le_milli (hd : 3 ≤ d) : etaExt d ≤ 0.001 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
  have hc : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hC : 1 ≤ cZero d := by
    unfold cZero
    calc
      _ ≤ 20 * (1 : ℝ) * 10 ^ 10 * 1 := by norm_num
      _ ≤ _ := by gcongr
  unfold etaExt
  rw [show (0.001 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
  apply inv_anti₀ (by norm_num)
  calc
    _ ≤ 6000 * (1 : ℝ) * 1 := by norm_num
    _ ≤ _ := by gcongr

private theorem le_norm_of_mem_closure_eBall {z y : Vec d} {r : ℝ}
    (hy : y ∈ closure (eBall z r)) : vecEuclideanNorm (y - z) ≤ r :=
  closure_minimal (fun _ hz => le_of_lt hz)
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) hy

private theorem fixed_dilation_rescaled {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)} {t A : ℝ}
    {L : Set (LBall d)} {ι : Type*} (B : ι → LBall d)
    (hB : ∀ i, B i ∈ obstacleBalls t L)
    (hd : 3 ≤ d) (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
    (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hinj : InjOn LBall.label (obstacleBalls t L)) (I : Set ι) :
    IsRescaledList H (2 * cRad d * cAttach d) ((fun i => (B i).dilate 1.5) '' I) := by
  constructor
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ he
    exact congrArg (LBall.dilate 1.5) (hinj (hB i) (hB j) he)
  · rintro _ ⟨i, _, rfl⟩
    obtain ⟨hβ, hlo, hhi, hbc⟩ := retained_member_bounds hd hH hL hA ht ht' (hB i)
    have hβpos := (hH.1.1 _ hβ).1
    have hcoef : 0 ≤ cRad d * cAttach d :=
      mul_nonneg (cRad_pos d).le (zero_le_one.trans (one_le_cAttach d))
    change (B i).label ∈ H ∧ (B i).label.radius ≤ 1.5 * (B i).radius ∧
      1.5 * (B i).radius ≤ 2 * cRad d * cAttach d * (B i).label.radius ∧
      vecEuclideanNorm ((B i).center - (B i).label.center) ≤
        2 * cRad d * cAttach d * (B i).label.radius
    have hb := mul_nonneg hcoef hβpos.le
    have hl := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1.5)
    have hu := mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 1.5)
    rw [mul_assoc (2 : ℝ) (cRad d) (cAttach d), mul_assoc (2 : ℝ) _ _]
    exact ⟨hβ, by linarith only [hl, hβpos], by linarith only [hu, hb],
      by linarith only [hbc, hb]⟩

/-- All the local geometry in Section 8, using the base exponent and
separation thresholds from the hierarchy. -/
theorem exists_harmonicSampling_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ M : ℕ, ∀ {p : ConstructionParams d}, p.K = K → p.α = α → M ≤ p.S.mBase →
      0 < gHole p.S → 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 →
      ∀ {n : ℕ} {Bs : Set (Label d)}, IsFixedObstacleBalls p n Bs →
      ∀ (x : Vec d) {s : ℝ}, 0 < s →
      (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x (2 * s)).Nonempty →
        β.radius ≤ etaExt d * s) →
      ∃ (ι : Type) (_ : Fintype ι) (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
        obstacleSet Bs ∩ eBall x (1.58 * s) ⊆ A.coreUnion ∧
        (⋃ i, A.ball i) ⊆ eBall x (1.6 * s) ∩
          ⋃ β ∈ labelsMeeting (eBall x (2 * s)) Bs, eBall β.center (1.5 * β.radius) ∧
        ∀ i, A.radius i ≤ 0.0015 * s := by
  classical
  obtain ⟨Np, hpaid⟩ := quotient_paid_threshold hd hα hSep
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨Nm, hm⟩ := exists_nat_ge (100 / K.tau α)
  refine ⟨max Np Nm, ?_⟩
  intro p hK hpα hM hg hgs n Bs hBs x s hs hrad
  subst K
  subst α
  have hm' : 100 ≤ p.K.tau p.α * p.S.mBase := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hm.trans (by exact_mod_cast (le_max_right Np Nm).trans hM))
  have hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep := by
    have hc := mul_nonneg (cRad_pos d).le (zero_le_one.trans (one_le_cAttach d))
    calc
      _ ≤ 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) := by
        rw [mul_assoc (2 : ℝ) (cRad d) (cAttach d)]
        linarith only [hc]
      _ ≤ _ := hSep
  have ⟨hloc, hpos⟩ := fixed_obstacle_locallyFinite hd hBs hsep hm' hg hgs
  let J := {β : Bs | (closure (eBall β.val.center β.val.radius) ∩ eBall x (1.58 * s)).Nonempty}
  have hfin : J.Finite := (hloc.closure.finite_nonempty_inter_compact
    (eBall_closure_compact x (by positivity : 0 < 1.58 * s))).subset
      fun _ h => h.mono (inter_subset_inter_right _ subset_closure)
  obtain ⟨H, hH, A₀, t, L, hA₀, _, hL, ht, ht', hEq⟩ := hBs
  have hinj := (fixed_local_attachment_data hd hH hL hA₀ ht ht' hsep hm' hg hgs).2.2.1.1
  have hex (i : J) : ∃ B ∈ obstacleBalls t L, B.toLabel = i.val.val := by
    have h : i.val.val ∈ retainedLabels t L := hEq ▸ i.val.property
    exact h
  choose B hB hBi using hex
  have hr (i : J) : 0 < (B i).radius := retained_member_pos hd hH hL ht ht' (hB i)
  have hclose (i : J) : (closure (eBall (B i).center (B i).radius) ∩ eBall x (1.58 * s)).Nonempty := by
    have h := i.property
    change (closure (eBall i.val.val.center i.val.val.radius) ∩ _).Nonempty at h
    rw [← hBi i] at h
    exact h
  have hsmall (i : J) : (B i).radius ≤ 0.001 * s := by
    have hβ : (B i).toLabel ∈ Bs := hBi i ▸ i.val.property
    have h := hrad _ hβ ((hclose i).mono (inter_subset_inter_right _
      (eBall_mono_radius x (by linarith only [hs]))))
    exact h.trans (mul_le_mul_of_nonneg_right (etaExt_le_milli hd) hs.le)
  have hΩ (i : J) : closure (euclideanBall (B i).center (1.5 * (B i).radius)) ⊆ eBall x (1.6 * s) := by
    obtain ⟨z, hz, hzx⟩ := hclose i
    intro y hy
    rw [← eBall_eq_roundBall _ (mul_pos (by norm_num) (hr i))] at hy
    have hzy := norm_sub_triangle y (B i).center x
    have hcx := norm_sub_triangle (B i).center z x
    rw [vecEuclideanNorm_sub_comm (B i).center z] at hcx
    change vecEuclideanNorm (z - x) < 1.58 * s at hzx
    change vecEuclideanNorm (y - x) < 1.6 * s
    linarith only [hzy, hcx, le_norm_of_mem_closure_eBall hz, le_norm_of_mem_closure_eBall hy,
      hzx, hsmall i, hs]
  let inst : Fintype J := hfin.fintype
  have hseparated (i j : J) (hij : i ≠ j)
      (hgen : (B i).label.generation = (B j).label.generation) :
      2 * ((B i).radius + (B j).radius) ≤ vecEuclideanNorm ((B i).center - (B j).center) := by
    have hne : (B i).label ≠ (B j).label := by
      intro he
      apply hij
      apply Subtype.ext
      apply Subtype.ext
      exact (hBi i).symm.trans ((congrArg LBall.toLabel (hinj (hB i) (hB j) he)).trans (hBi j))
    have hb := retained_centers_separated hd hH hL hA₀ ht ht' hsep (hB i) (hB j) hne hgen
    linarith only [hb, hr i, hr j]
  have hgap (i j : J) (hgen : (B j).label.generation < (B i).label.generation) :
      1.5 * (B j).radius ≤ 0.044 * (B i).radius := by
    have hb := retained_radius_gap hd hH hL hA₀ ht ht' hm' (hB j) (hB i) hgen
    have hc := mul_le_mul_of_nonneg_right (small_gHole hg hgs) (hr i).le
    linarith only [hb, hc, hr i]
  have hlength (I : Set J) (y z : Vec d) (P : List (Vec d)) (hP : IsPolygonPath y z P) :
      let F := ballsOfList ((fun i => (B i).dilate 1.5) '' I)
      10 * meetingRadius F univ ≤ ENNReal.ofReal (vecEuclideanNorm (y - z)) →
      0.76 * vecEuclideanNorm (y - z) ≤ paidLength F P := by
    let A₁ := 2 * cRad d * cAttach d
    have hA₁ : 1 ≤ A₁ := by
      have hc : 1 ≤ cRad d := by
        unfold cRad
        linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
      have h := mul_le_mul hc (one_le_cAttach d) zero_le_one (cRad_pos d).le
      dsimp [A₁]
      rw [mul_assoc]
      linarith only [h]
    exact (hpaid p.S ((le_max_left Np Nm).trans hM) n H hH A₁ hA₁ le_rfl _
      (fixed_dilation_rescaled B hB hd hH hL hA₀ ht ht' hinj I)
      univ y z P hP (fun _ _ => mem_univ _)).1
  obtain ⟨A, hA⟩ := exists_harmonicSamplingFamily B hr hΩ hseparated hgap hlength
  refine ⟨J, inst, A, ?_, ?_, ?_⟩
  · rintro y ⟨hyK, hyx⟩
    obtain ⟨β, hβ, hyβ⟩ := fixed_obstacle_mem_closure_ball hloc hyK
    let i : J := ⟨⟨β, hβ⟩, ⟨y, hyβ, hyx⟩⟩
    have h := (hA i).2.2.2
    have hβ' : (B i).toLabel = β := hBi i
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [h]
    change vecEuclideanNorm (y - (B i).toLabel.center) ≤ (B i).toLabel.radius
    rw [hβ']
    exact le_norm_of_mem_closure_eBall hyβ
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have he : A.ball i = eBall (B i).center (1.5 * (B i).radius) := by
      rw [SamplingFamily.ball, (hA i).1, (hA i).2.1,
        eBall_eq_roundBall _ (mul_pos (by norm_num) (hr i))]
    refine ⟨A.closure_subset i (subset_closure hi), mem_iUnion₂.mpr ⟨(B i).toLabel, ?_, he ▸ hi⟩⟩
    refine ⟨hBi i ▸ i.val.property, ?_⟩
    have h : (closure (eBall (B i).center (B i).radius) ∩ eBall x (2 * s)).Nonempty :=
      (hclose i).mono (inter_subset_inter_right _ (eBall_mono_radius x (by linarith only [hs])))
    obtain ⟨y, hy, hx⟩ := h
    obtain ⟨z, hz, hzy⟩ := mem_closure_iff.mp hy _ (isOpen_eBall x (by positivity)) hx
    exact ⟨z, hzy, hz⟩
  · intro i
    rw [(hA i).2.1]
    linarith only [hsmall i]


end IsotropicDrift.Construction

end

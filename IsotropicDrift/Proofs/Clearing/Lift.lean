/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Proofs.Clearing.AnnularCovariance
import IsotropicDrift.Proofs.Clearing.AnnularCrescents
import IsotropicDrift.Proofs.Clearing.AnnularFormula
import IsotropicDrift.Proofs.Clearing.AnnularNorm
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.AnnularWeak
import IsotropicDrift.Proofs.Clearing.AnnulusRegularity
import IsotropicDrift.Proofs.Clearing.FormulaAlgebra
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.MeasurableLift
import IsotropicDrift.Proofs.Clearing.Partition
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.Clearing.Standing
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The annular lift off a fixed obstacle -/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

open PDE IsotropicDrift.Foundations

variable {d : ℕ}

/-- The annular lift: the current of the finite removal recursion for the datum
extended by zero from `A ∖ K` (Section 8). -/
private noncomputable def clearingLift (Bs : Set (Label d)) (x : Vec d) (R : ℝ) (k : ℕ)
    (g : Vec d → ℝ) : Vec d → Vec d :=
  annularCurrentOfFormula (annularEncounterList Bs x R) x R k
    ((clearA x R \ obstacleSet Bs).indicator g)

private theorem mem_of_closedBall_meets {Bs : Set (Label d)} {x : Vec d} {R : ℝ}
    {β : Label d} (hβ : β ∈ Bs) (hr : 0 < β.radius)
    (h : (euclideanClosedBall β.center β.radius ∩ clearAplus x R).Nonempty) :
    β ∈ labelsMeeting (clearAplus x R) Bs := by
  obtain ⟨y, hy, hyA⟩ := h
  rw [← clearing_closure_eBall hr] at hy
  obtain ⟨z, hzA, hzB⟩ := mem_closure_iff.mp hy (clearAplus x R) (isOpen_eAnnulus _ _ _) hyA
  exact ⟨hβ, z, hzB, hzA⟩

private theorem clearA_sdiff_eq_of_labelsMeeting {Bs Bs' : Set (Label d)} {x : Vec d} {R : ℝ}
    (hR : 0 < R)
    (hloc : LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius))
    (hpos : ∀ β ∈ Bs, 0 < β.radius)
    (hloc' : LocallyFinite (fun β : Bs' => eBall β.val.center β.val.radius))
    (hpos' : ∀ β ∈ Bs', 0 < β.radius)
    (h : labelsMeeting (clearAplus x R) Bs = labelsMeeting (clearAplus x R) Bs') :
    clearA x R \ obstacleSet Bs = clearA x R \ obstacleSet Bs' := by
  have hAA : clearA x R ⊆ clearAplus x R := fun y hy => by
    change 1.10 * R < vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) < 1.60 * R at hy
    exact ⟨by linarith only [hR, hy.1], by linarith only [hR, hy.2]⟩
  have key (B B' : Set (Label d))
      (hl : LocallyFinite (fun β : B => eBall β.val.center β.val.radius))
      (hp : ∀ β ∈ B, 0 < β.radius)
      (hl' : LocallyFinite (fun β : B' => eBall β.val.center β.val.radius))
      (hp' : ∀ β ∈ B', 0 < β.radius)
      (he : labelsMeeting (clearAplus x R) B = labelsMeeting (clearAplus x R) B')
      (y : Vec d) (hy : y ∈ clearA x R) (hK : y ∈ obstacleSet B) : y ∈ obstacleSet B' := by
    rw [obstacleSet_eq_iUnion_closedBall hl hp] at hK
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hK
    have hm := mem_of_closedBall_meets β.property (hp _ β.property) ⟨y, hβ, hAA hy⟩
    rw [he] at hm
    rw [obstacleSet_eq_iUnion_closedBall hl' hp']
    exact mem_iUnion.mpr ⟨⟨β.val, hm.1⟩, hβ⟩
  ext y
  exact and_congr_right fun hy => not_congr
    ⟨key Bs Bs' hloc hpos hloc' hpos' h y hy, key Bs' Bs hloc' hpos' hloc hpos h.symm y hy⟩

private theorem clearingDomain_integrable (hd : 3 ≤ d) {K : Set (Vec d)} {x : Vec d} {R : ℝ}
    (hR : 0 < R) {g : Vec d → ℝ} (hg : ClearDomain K x R g) :
    IntegrableOn g (clearA x R \ K) := by
  have : IsFiniteMeasure (volume.restrict (clearA x R \ K)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono sdiff_subset).trans_lt
      (clearing_annulus_isBounded x hR).measure_lt_top).ne
  exact hg.1.integrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))

private theorem clearingDomain_add (hd : 3 ≤ d) {K : Set (Vec d)} {x : Vec d} {R : ℝ}
    (hR : 0 < R) {g g' : Vec d → ℝ} (c : ℝ) (hg : ClearDomain K x R g)
    (hg' : ClearDomain K x R g') : ClearDomain K x R (fun y => g y + c * g' y) := by
  refine ⟨hg.1.add (hg'.1.const_mul c), ?_⟩
  rw [integral_add (clearingDomain_integrable hd hR hg)
    ((clearingDomain_integrable hd hR hg').const_mul c), integral_const_mul, hg.2, hg'.2,
    mul_zero, add_zero]

/-- **Proposition `p.clearing`(i)** (Section 8). -/
theorem p_clearing_lift (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) →
      PDE.Vec d → PDE.Vec d, ∀ p, LiftSpec κ p lift := by
  classical
  obtain ⟨C₁, g₁, v₁, hC₁, hg₁, hv₁, hFormula⟩ := exists_clearing_annular_formula hd
  obtain ⟨g₂, v₂, hg₂, hv₂, hWeak⟩ := exists_clearing_annular_weak_identity hd
  obtain ⟨g₃, hg₃, hInward⟩ := exists_clearing_annular_inward hd
  obtain ⟨C, hC, hNormal⟩ := exists_clearing_annular_normalization hd hC₁
  obtain ⟨φ, hφ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := exists_clearing_partition d
  let v := min (min v₁ v₂) 1
  have hv : 0 < v := lt_min (lt_min hv₁ hv₂) zero_lt_one
  have hvtop : v ≠ ∞ := ((min_le_right _ 1).trans_lt (by norm_num)).ne
  let a₀ := 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ)
  let a₁ := (1000000 * ((d : ℝ) + 1))⁻¹
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    exact mul_pos (mul_pos (mul_pos two_pos (cRad_pos d))
      (zero_lt_one.trans_le (one_le_cAttach d))) (Real.rpow_pos_of_pos (by norm_num) _)
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  let gm := min a₀ (min a₁ (min g₁ (min g₂ g₃)))
  have hgm : 0 < gm := lt_min ha₀ (lt_min ha₁ (lt_min hg₁ (lt_min hg₂ hg₃)))
  let κ : KitConstants d :=
    ⟨φ, hφ, π, hπ, max 1 C, le_max_left _ _, 1, one_pos, 49, by norm_num, gm, hgm,
      v.toReal, ENNReal.toReal_pos hv.ne' hvtop, fun _ _ => 0⟩
  refine ⟨κ, clearingLift, fun p hStand => ?_⟩
  have hR₀ : 49 ≤ κ.RStar := le_rfl
  have hk₀ : κ.gStar ≤ a₀ := min_le_left _ _
  have hk₁ : κ.gStar ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hk₂ : κ.gStar ≤ min g₁ (min g₂ g₃) := (min_le_right _ _).trans (min_le_right _ _)
  have hkg₁ : κ.gStar ≤ g₁ := hk₂.trans (min_le_left _ _)
  have hkg₂ : κ.gStar ≤ g₂ := hk₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkg₃ : κ.gStar ≤ g₃ := hk₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvκ : ENNReal.ofReal κ.vStar ≤ min v₁ v₂ := by
    change ENNReal.ofReal v.toReal ≤ min v₁ v₂
    rw [ENNReal.ofReal_toReal hvtop]
    exact min_le_left _ _
  have hkv₁ : ENNReal.ofReal κ.vStar ≤ v₁ := hvκ.trans (min_le_left _ _)
  have hkv₂ : ENNReal.ofReal κ.vStar ≤ v₂ := hvκ.trans (min_le_right _ _)
  obtain ⟨hSep, hm, hg, hgs⟩ := fixed_geometry_bounds_of_standing hStand hR₀ hk₀ hk₁
  -- the geometry of every fixed obstacle
  have hgeom (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs) :
      LocallyFinite (fun β : Bs => eBall β.val.center β.val.radius) ∧
        ∀ β ∈ Bs, 0 < β.radius := by
    have h := locallyFinite_retainedLabels_dilated hd hBs hSep hm hg hgs (θ := 1) zero_le_one
    exact ⟨by simpa only [one_mul] using h,
      fun β hβ => ((clearing_retained_spacing hd hBs hSep hm hg hgs).1 β hβ).1⟩
  -- existence and the properties of the solutions of the local formula
  have hsol (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs) (x : Vec d)
      (R : ℝ) (k : ℕ) (hClear : ClearHyp p n Bs x R k) (g : Vec d → ℝ)
      (hgD : ClearDomain (obstacleSet Bs) x R g) :
      (↑(annularEncounterList Bs x R) : Set (Label d)) =
          labelsMeeting (clearAplus x R) Bs ∧
        ∃ (S : Set (Vec d)) (G : Vec d → Vec d),
          HasAnnularCurrentFormula (annularEncounterList Bs x R) x R k
            ((clearA x R \ obstacleSet Bs).indicator g) G ∧
          IsCompact S ∧ S ⊆ clearAplus x R ∧ closure (clearA x R) ⊆ S ∧
          Function.support G ⊆ S \ obstacleSet Bs ∧
          DeRham.has_divergence G (-((clearA x R \ obstacleSet Bs).indicator g)) ∧
          GradMemLpOn univ (4 * d : ℕ) G ∧
          eLpNorm (fun y => vecEuclideanNorm (G y)) (4 * d : ℕ) volume ≤
            C₁ * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) *
              eLpNorm ((clearA x R \ obstacleSet Bs).indicator g) (2 * d : ℕ) volume := by
    obtain ⟨F, hF, u, h, hu, hT, hS, hSA, hAS, hGs, hDiv, hGp, hNorm⟩ :=
      hFormula κ p hStand hR₀ hk₀ hk₁ hkg₁ hkv₁ n Bs hBs x R k hClear g hgD
    have hL := annularEncounterList_eq F hF
    rw [hL]
    refine ⟨hF, _, _, ?_, hS, hSA, hAS, hGs, hDiv, hGp, hNorm⟩
    let : Fintype (annularProcessed F x R k) := Fintype.ofFinite _
    refine ⟨u, h, hu, ?_, ?_⟩
    · exact hT
    · rfl
  -- the lift solves the formula
  have hspec (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs) (x : Vec d)
      (R : ℝ) (k : ℕ) (hClear : ClearHyp p n Bs x R k) (g : Vec d → ℝ)
      (hgD : ClearDomain (obstacleSet Bs) x R g) :
      HasAnnularCurrentFormula (annularEncounterList Bs x R) x R k
        ((clearA x R \ obstacleSet Bs).indicator g) (clearingLift Bs x R k g) := by
    obtain ⟨_, _, G, hG, _⟩ := hsol n Bs hBs x R k hClear g hgD
    exact annularCurrentOfFormula_spec ⟨G, hG⟩
  intro n Bs hBs x R k hClear K A Ap
  have hR := hClear.1
  have hAm : MeasurableSet (clearA x R \ obstacleSet Bs) :=
    (isOpen_eAnnulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hgD
    obtain ⟨_, S, G, hG, hS, hSA, hAS, hGs, hDiv, hGp, hNorm⟩ :=
      hsol n Bs hBs x R k hClear g hgD
    have hae : clearingLift Bs x R k g =ᵐ[volume] G :=
      annular_formula_ae_unique (EventuallyEq.refl _ _)
        (hspec n Bs hBs x R k hClear g hgD) hG
    refine ⟨?_, ?_, ⟨S, hS, hSA, ?_⟩, ?_, ?_⟩
    · intro i
      have h : MemLp (fun y => G y i) (4 * d : ℕ) (volume.restrict univ) := hGp i
      exact h.ae_eq (ae_restrict_of_ae (hae.mono fun y hy => congrFun hy.symm i))
    · filter_upwards [hae] with y hy hyK
      rw [hy]
      exact Function.notMem_support.mp fun h => (hGs h).2 hyK
    · filter_upwards [hae] with y hy hyS
      rw [hy]
      exact Function.notMem_support.mp fun h => hyS (hGs h).1
    · intro w
      have h := hWeak κ p hStand hR₀ hk₀ hk₁ hkg₂ hkv₂ n Bs hBs x R k hClear g hgD S G hS
        hSA (sdiff_subset.trans (subset_closure.trans hAS)) hGs hDiv hGp w
      refine Eq.trans ?_ h
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hae] with y hy
      rw [hy]
    · have h := hNormal x R hR (obstacleSet Bs) isClosed_closure.measurableSet g G
        hgD.1.aestronglyMeasurable hNorm
      have he : vecAvgLpNorm (4 * d : ℕ) (clearAplus x R) (clearingLift Bs x R k g) =
          vecAvgLpNorm (4 * d : ℕ) (clearAplus x R) G := by
        unfold vecAvgLpNorm avgLpNorm
        refine eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae ?_) _)
        filter_upwards [hae] with y hy
        rw [hy]
      change vecAvgLpNorm (4 * d : ℕ) (clearAplus x R) (clearingLift Bs x R k g) ≤ _
      rw [he]
      refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact mul_le_mul_of_nonneg_right (le_max_right 1 C) hR.le
  · intro g g' c hgD hgD'
    have hsum := clearingDomain_add hd hR c hgD hgD'
    have hf : (clearA x R \ obstacleSet Bs).indicator (fun y => g y + c * g' y) =
        fun y => (clearA x R \ obstacleSet Bs).indicator g y +
          c * (clearA x R \ obstacleSet Bs).indicator g' y := by
      funext y
      by_cases hy : y ∈ clearA x R \ obstacleSet Bs
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, mul_zero, add_zero]
    have h₁ := hspec n Bs hBs x R k hClear _ hsum
    rw [hf] at h₁
    exact annular_formula_ae_unique (EventuallyEq.refl _ _) h₁
      ((hspec n Bs hBs x R k hClear g hgD).add_const_mul c
        (hspec n Bs hBs x R k hClear g' hgD'))
  · intro g g' hgD hgD' he
    have hf : (clearA x R \ obstacleSet Bs).indicator g =ᵐ[volume]
        (clearA x R \ obstacleSet Bs).indicator g' :=
      (ae_eq_restrict_iff_indicator_ae_eq hAm).mp he
    exact annular_formula_ae_unique hf (hspec n Bs hBs x R k hClear g hgD)
      (hspec n Bs hBs x R k hClear g' hgD')
  · intro O hO z g hgD
    obtain ⟨T, hT, hvec, hscal⟩ := exists_clearing_lattice_motion hO z
    have h := (hspec n Bs hBs x R k hClear g hgD).act hT
    have hF := (hsol n Bs hBs x R k hClear g hgD).1
    rw [← annularEncounterList_act hT _ hF, ← clearing_source_act hT Bs x R g] at h
    rw [← hvec, ← hscal]
    exact annular_formula_ae_unique (EventuallyEq.refl _ _)
      (annularCurrentOfFormula_spec ⟨_, h⟩) h
  · intro Bs' hBs' hmeet g _
    have hlist : annularEncounterList Bs x R = annularEncounterList Bs' x R := by
      unfold annularEncounterList
      change labelsMeeting (clearAplus x R) Bs = labelsMeeting (clearAplus x R) Bs' at hmeet
      simp only [hmeet]
    have hsets := clearA_sdiff_eq_of_labelsMeeting hR (hgeom n Bs hBs).1 (hgeom n Bs hBs).2
      (hgeom n Bs' hBs').1 (hgeom n Bs' hBs').2 hmeet
    refine EventuallyEq.of_eq ?_
    unfold clearingLift
    rw [hlist, hsets]
  · intro n' k'
    unfold IsBorelIn
    let dom : Set (Set (Label d) × Vec d × ℝ × (Vec d → Unit → ℝ)) :=
      {a | ∃ Bs, a.1 = Bs ∧ IsFixedObstacleBalls p n' Bs ∧
        ClearHyp p n' Bs a.2.1 a.2.2.1 k' ∧ ClearDomain (obstacleSet Bs) a.2.1 a.2.2.1
          (fun y => a.2.2.2 y ())}
    let : MeasurableSpace dom :=
      (liftSigma (d := d)).comap (Subtype.val : dom → _)
    change Measurable fun a : dom => localIntegrals (univ : Set (Vec d))
      (clearingLift a.val.1 a.val.2.1 a.val.2.2.1 k' (fun y => a.val.2.2.2 y ()))
    have hdom (a : dom) : IsFixedObstacleBalls p n' a.val.1 ∧
        ClearHyp p n' a.val.1 a.val.2.1 a.val.2.2.1 k' ∧
        ClearDomain (obstacleSet a.val.1) a.val.2.1 a.val.2.2.1
          (fun y => a.val.2.2.2 y ()) := by
      obtain ⟨Bs, he, h⟩ := a.property
      subst he
      exact h
    have hval : @Measurable dom _ _ (liftSigma (d := d)) Subtype.val :=
      Measurable.of_comap_le le_rfl
    let m₃ : MeasurableSpace (ℝ × (Vec d → Unit → ℝ)) :=
      MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) (fieldsSigma Unit)
    let m₂ : MeasurableSpace (Vec d × ℝ × (Vec d → Unit → ℝ)) :=
      MeasurableSpace.prod (inferInstance : MeasurableSpace (Vec d)) m₃
    have h₁ : @Measurable _ _ (liftSigma (d := d)) (ballsSigma (d := d)) Prod.fst :=
      Measurable.of_comap_le le_sup_left
    have h₂ : @Measurable _ _ (liftSigma (d := d)) m₂ Prod.snd :=
      Measurable.of_comap_le le_sup_right
    have h₃ : @Measurable _ _ m₂ _ Prod.fst := Measurable.of_comap_le le_sup_left
    have h₄ : @Measurable _ _ m₂ m₃ Prod.snd := Measurable.of_comap_le le_sup_right
    have h₅ : @Measurable _ _ m₃ _ Prod.fst := Measurable.of_comap_le le_sup_left
    have h₆ : @Measurable _ _ m₃ (fieldsSigma (d := d) Unit) Prod.snd :=
      Measurable.of_comap_le le_sup_right
    have hBsm : Measurable[inferInstance, ballsSigma] fun a : dom => a.val.1 := h₁.comp hval
    have hxm : Measurable fun a : dom => a.val.2.1 := h₃.comp (h₂.comp hval)
    have hRm : Measurable fun a : dom => a.val.2.2.1 := h₅.comp (h₄.comp (h₂.comp hval))
    have hgm : @Measurable dom _ _ (fieldsSigma (d := d) Unit) (fun a => a.val.2.2.2) :=
      h₆.comp (h₄.comp (h₂.comp hval))
    have hlocal : Measurable fun a : dom =>
        localIntegrals (univ : Set (Vec d)) a.val.2.2.2 :=
      (comap_measurable (localIntegrals (ι := Unit) (univ : Set (Vec d)))).comp hgm
    refine Measurable.of_eval fun E => Measurable.of_eval fun i => ?_
    exact measurable_clearing_lift_integral hd (fun a : dom => a.val.1) hBsm
      (fun a => a.val.2.1) hxm (fun a => a.val.2.2.1) hRm (fun a => (hdom a).2.1.1) k'
      (fun a y => a.val.2.2.2 y ())
      (fun E => (measurable_pi_apply ()).comp ((measurable_pi_apply E).comp hlocal))
      (fun a => (hdom a).2.2.1) (fun a => (hgeom n' _ (hdom a).1).1)
      (fun a => (hgeom n' _ (hdom a).1).2)
      (fun a => by
        rw [← (hsol n' _ (hdom a).1 _ _ k' (hdom a).2.1 _ (hdom a).2.2).1]
        exact Finset.finite_toSet _)
      (fun a F hF => hInward κ p hStand hR₀ hk₀ hk₁ hkg₃ n' _ (hdom a).1 _ _ k'
        (hdom a).2.1 F hF)
      (fun a F hF => by
        have h := hsol n' _ (hdom a).1 _ _ k' (hdom a).2.1 _ (hdom a).2.2
        have he : F = annularEncounterList a.val.1 a.val.2.1 a.val.2.2.1 :=
          Finset.coe_injective (hF.trans h.1.symm)
        obtain ⟨_, G, hG, _⟩ := h.2
        exact ⟨G, he ▸ hG⟩)
      E i

end IsotropicDrift.Construction

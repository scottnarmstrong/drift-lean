/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Foundations.UnitCore.UnitTraceCore
public import IsotropicDrift.Proofs.UnitB.GeomRaw
public import IsotropicDrift.Proofs.UnitB.HarnackInputs
import IsotropicDrift.Proofs.UnitB.CoeffDrift
import IsotropicDrift.Proofs.UnitB.CoeffElliptic
import IsotropicDrift.Proofs.UnitB.CoeffTheta
import IsotropicDrift.Proofs.UnitB.NearId
import IsotropicDrift.Proofs.UnitB.Obstacle
import IsotropicDrift.Proofs.UnitB.Unique
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Lemma `l.unit`, second half, at fixed hierarchy scales (Section 13)

The hypotheses of the internal unit-trace theorem `unit_trace_core` are supplied from the
construction: the raw geometry of an admitted group, the coefficient `a'_t`, the drift
`θ_γ e'_t`, the obstacle and the three Harnack inputs. A continuous solution of the
representative-level problem then agrees with the bundled one, which has the bounds (i), (ii).
-/

public section

open PDE MeasureTheory Set Filter
open IsotropicDrift.Foundations.UnitCore IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem unitB_bounded_ball (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (euclideanBall z R) :=
  Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR)

/-- The conclusion of `l.unit` (the last two clauses of item 3), at fixed scales. -/
theorem unitB_hier (hd : 3 ≤ d) (Λ Ccount : ℝ) (hΛ : 0 ≤ Λ) (hCc : 0 ≤ Ccount) :
    ∃ cS C : ℝ, 2 ≤ cS ∧ 0 ≤ C ∧
    ForHierarchyScales d fun K α S =>
      cS ≤ K.cShell → ∀ C' : ℝ, C ≤ C' → ∀ (E : ExtraConstants d) (η lam : ℝ) (p : ConstructionParams d),
      p = ⟨K, E, α, S, η, lam⟩ →
      1 ≤ lam → lam ≤ 1 + K.c0 → RepairGeomFacts p Ccount →
      (∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
        IsAdmissibleHierarchy S n (c.st n).labels → LabelCountFive S (c.st n).labels →
        ∀ α' ∈ c.candidates (c.activeAfter n) n,
          tsupport (c.phi n α') ⊆ closedEBall α'.center (3.96 * (cRad d * α'.radius))) →
      ∀ c : RepairCtx d, c.p = p → ∀ n : ℕ, 8 ≤ n →
        IsAdmissibleHierarchy S n (c.st n).labels → LabelCountFive S (c.st n).labels →
        (∀ w : H1Function (univ : Set (Vec d)),
          (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn (oldObstacle p (c.st n).labels)ᶜ)).toReal ≤
            Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2
              (volumeOn (oldObstacle p (c.st n).labels)ᶜ)).toReal) →
        InRealizationSpace p.Lam c.ω →
        Continuous (c.upd n).rho → Continuous (c.upd n).h →
        (∀ x, 0 < (c.upd n).rho x) → (∀ x, IsSkew ((c.upd n).h x)) →
        IsW1pLocWithGrad (2 * d : ℕ) (c.upd n).rho (c.upd n).drho →
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (c.upd n).h x i j) ((c.upd n).dh i j)) →
        (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ dilatedSet p n (c.st n).labels 4 →
          OpNormLe (c.aNew n x - 1) (2 * K.cEff)) →
        ∀ γ ∈ c.admitted n,
          ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
            c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
            (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
              ((2 * K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                u x ≤ (2 * K.cShell) ^ (groupCores γ).ncard) ∧
            (∀ x ∈ repairBall γ \ ⋃ a ∈ γ.ancestry, eBall a.center (1.01 * a.radius),
              |u x - 1| ≤ C' * c.profile n γ x ∧
                c.profile n γ x ≤ C' * S.r n ^ (-(0.19 * K.tau α))) := by
  obtain ⟨CH, hCH, hHarn⟩ := unitB_harnack_inputs hd
  obtain ⟨cS, C, hcS, hC, hcore⟩ := unit_trace_core d hd CH Λ Ccount hCH hΛ hCc
  refine ⟨cS, C, hcS, hC, ?_⟩
  refine ForHierarchyScales.mono ((((hcore.and hHarn).and (wSet_four_subset_ballUnion hd)).and
    (obstacle_nesting hd)).and forHierarchyScales_cEff_le_one) ?_
  rintro K α S ⟨⟨⟨⟨hcore, hh1, hh2, hh3⟩, hwS⟩, hnest⟩, hce1⟩
  intro hshell C' hCC E η lam p hp hLam1 hLam2 hGF hphi c hc n hn hadm hcount hSob hω hρc hhc hρpos
    hskew hρW hhW hoff γ hγ u du hsol hcont
  subst hp
  obtain ⟨p', ω, good, st, upd⟩ := c
  change p' = _ at hc
  subst hc
  -- raw geometry of the group
  obtain ⟨N, J, y, ρ, cc, t, f, eC, eA, hRpos, hN0, hNW, hJW, hRT, hlog, hCap, hρ, ht, hhat,
    hcoreB, hcand, hsep₁, hsep₂, hold, hNcard, hCinj, hCrange, hyρ, hAinj, hArange, hct, hCA,
    hprof, hH35, hH1, hX101, hG4, hAnc⟩ :=
    unitB_raw_geometry _ Ccount hGF ⟨_, ω, good, st, upd⟩ rfl n hn hadm hcount γ hγ
  subst hNcard
  set c : RepairCtx d := ⟨⟨K, E, α, S, η, lam⟩, ω, good, st, upd⟩ with hcdef
  have hR₂ : 0 < 2 * γ.radius := by positivity
  have hWeq : euclideanBall γ.center (2 * γ.radius) = repairBall γ := euclideanBall_eq_eBall hR₂
  have hWo : IsOpen (euclideanBall γ.center (2 * γ.radius)) := isOpen_euclideanBall _ _
  have hWb := unitB_bounded_ball γ.center hR₂
  have hLam1' : 1 ≤ c.p.Lam := hLam1
  have hLam2' : c.p.Lam ≤ 1 + c.p.K.c0 := hLam2
  obtain ⟨κ, M, hκ, ham, hM, hEll⟩ :=
    aNew_local_elliptic c n hWo.measurableSet hWb hLam1' hω hρc hhc hρpos hskew
  have hSharp := aNew_elliptic_off c n (euclideanBall γ.center (2 * γ.radius))
    (dilatedSet_four_subset_ballUnion (hwS n _ hadm)) hoff
  have hnear := aNew_near_const c n hWo hω hLam1' hLam2' hρc hhc hρpos hskew
  have hfinA : γ.ancestry.Finite := hArange ▸ Set.finite_range eA
  have hradA : ∀ a ∈ γ.ancestry, 0 < a.radius := by
    intro a ha
    obtain ⟨j, rfl⟩ : a ∈ Set.range eA := hArange.symm ▸ ha
    rw [← (hct j).2]
    exact ht j
  have hFm : ∀ i : Fin d, MemLp (fun x => (c.theta n γ x • c.eNew n x) i) (2 * d : ℕ)
      (volumeOn (euclideanBall γ.center (2 * γ.radius))) :=
    fun i => drift_memLp c n hWb hLam1' hω hρc hρW hhW hfinA hradA i
  have hsupp := fun a ha => hphi c rfl n hn hadm hcount a (hAnc a ha)
  have hGo : IsOpen (⋃ j, euclideanBall (cc j) (4 * (cRad d * t j))) :=
    isOpen_iUnion fun j => isOpen_euclideanBall _ _
  have hFsupport : ∀ᵐ x ∂volumeOn (euclideanBall γ.center (2 * γ.radius) \
      ⋃ j, euclideanBall (cc j) (4 * (cRad d * t j))), c.theta n γ x • c.eNew n x = 0 := by
    have h := drift_eq_zero_off c n hradA hsupp
      (euclideanBall γ.center (2 * γ.radius) \ ⋃ j, euclideanBall (cc j) (4 * (cRad d * t j)))
    filter_upwards [h, ae_restrict_mem (hWo.measurableSet.diff hGo.measurableSet)] with x hx hxm
    apply hx
    rw [hG4]
    exact hxm.2
  have hΩ₀ : euclideanBall γ.center (2 * γ.radius) \ ⋃ i, euclideanClosedBall (y i) (ρ i) =
      coreExterior γ := by
    rw [hWeq]
    unfold coreExterior
    rw [hH1]
  have hT : 0 < S.r (n + 1) := hierarchy_radius_pos S (n + 1)
  have hε : 0 ≤ S.eps (n + 1) := div_nonneg (Real.rpow_nonneg hT.le _) (by norm_num)
  have hL : 0 ≤ S.bigL (n + 1) :=
    (div_pos (hierarchy_radius_pos S (n + 1 + 1)) hT).le
  have hT2 := T2_real c n hγ.2.2.2.1 hT
    (mul_nonneg (mul_nonneg two_pos.le hε) (Real.rpow_nonneg hL _))
  rw [← hΩ₀] at hT2
  have hFzero : ∀ᵐ x ∂volumeOn ((euclideanBall γ.center (2 * γ.radius) \
      ⋃ i, euclideanClosedBall (y i) (ρ i)) ∩ oldObstacle (⟨K, E, α, S, η, lam⟩ : ConstructionParams d)
        (c.st n).labels), c.theta n γ x • c.eNew n x = 0 := by
    rw [hΩ₀]
    exact drift_eq_zero_obstacle c n hγ.2.2.2.2
  have hT3core : ∀ i, ∀ x ∈ oldObstacle (⟨K, E, α, S, η, lam⟩ : ConstructionParams d)
        (c.st n).labels ∩
        (euclideanClosedBall (y i) (4 * ρ i) \ euclideanBall (y i) (2 * ρ i)),
      ∀ v ∈ connectedComponentIn (oldObstacle (⟨K, E, α, S, η, lam⟩ : ConstructionParams d)
        (c.st n).labels) x,
      ∀ w ∈ connectedComponentIn (oldObstacle (⟨K, E, α, S, η, lam⟩ : ConstructionParams d)
        (c.st n).labels) x,
        vecEuclideanNorm (v - w) ≤
          min (gammaStar S) (S.r (n + 1 - 9) ^ (-(0.25 * K.tau α))) * ρ i := by
    intro i x hx v hv w hw
    have hρi : 0 < ρ i := (hρ i).1
    obtain ⟨hy, hr⟩ := hyρ i
    have hmem : eC i ∈ groupCores γ := hCrange ▸ mem_range_self i
    have h1 := hx.2.1
    have h2 := hx.2.2
    rw [euclideanClosedBall_eq_closedEBall (by positivity), hy, hr] at h1
    rw [euclideanBall_eq_eBall (by positivity), hy, hr] at h2
    have := hγ.2.2.2.2.2 (eC i) hmem x ⟨hx.1, h1, h2⟩ v hv w hw
    rw [← hr] at this
    exact this
  have hΩm : MeasurableSet (euclideanBall γ.center (2 * γ.radius) \
      ⋃ i, euclideanClosedBall (y i) (3.5 * ρ i)) :=
    hWo.measurableSet.diff (isCompact_iUnion fun i =>
      isCompact_euclideanClosedBall _ (mul_nonneg (by norm_num) (hρ i).1.le)).isClosed.measurableSet
  have hnest' := hnest n (c.st n).labels hadm
  have hres := hcore hshell n hn (c.st n).labels hadm γ.center γ.radius (groupCores γ).ncard J
    ((⟨K, E, α, S, η, lam⟩ : ConstructionParams d).capW0 n) hRpos hN0 hNW hJW y ρ cc t f
  dsimp only at hres
  have hres := hres hRT hlog hCap hρ ht hhat hcoreB hcand hsep₁ hsep₂ hold
    (oldObstacle (⟨K, E, α, S, η, lam⟩ : ConstructionParams d) (c.st n).labels)
    (measurableSet_oldObstacle _ _) hnest'.1 hnest'.2.1 hT3core hSob (c.aNew n) κ M hκ ham hM hEll
    hSharp hnear (fun x => c.theta n γ x • c.eNew n x) hFm hFsupport hFzero hT2
    (hh1 _ _ ham hnear _ hFm)
    (hh2 n _ hadm γ.center γ.radius (groupCores γ).ncard J y ρ cc t f hRpos (fun i => (hρ i).1) ht hcoreB hcand
      (c.aNew n) κ M hκ ham hM hEll hSharp _ hFm)
    (fun x hx D hD hD4 => hh3 n _ hadm γ.center γ.radius hRpos (c.aNew n) κ M hκ ham hM hEll hSharp
      _ hΩm Set.sdiff_subset x hx.1 D hD hD4)
  obtain ⟨u₀, htr, hsol₀, hc₀, hg, -⟩ := hres
  have hEq := unitB_unique_rep c n γ _ hWeq hd hκ ham hM hEll hFm (fun v => v = u₀)
    ⟨u₀, htr, hsol₀, hc₀, rfl⟩ u du hsol hcont
  obtain ⟨u₁, rfl, hu⟩ := hEq
  have hP0 : ∀ x, 0 ≤ c.profile n γ x := by
    intro x
    rw [hprof x]
    have hH0 : 0 ≤ 2 * K.cShell := by linarith only [hcS, hshell]
    refine add_nonneg (mul_nonneg (pow_nonneg hH0 _) (Finset.sum_nonneg fun i _ =>
      pow_nonneg (div_nonneg (hρ i).1.le (vecEuclideanNorm_nonneg _)) _))
      (mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos S n).le _)
        (Finset.sum_nonneg fun j _ => pow_nonneg (le_min zero_le_one
          (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (cRad_pos d).le (ht j).le))
            (vecEuclideanNorm_nonneg _))) _))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH35, ← hWeq] at hx
    rw [hu x hx.1]
    exact hg.2.2.2.1 x hx
  · rw [hX101, ← hWeq] at hx
    have hP : |u₁ x - 1| ≤ C * c.profile n γ x ∧
        c.profile n γ x ≤ C * S.r n ^ (-(0.19 * K.tau α)) := by
      rw [hprof x]
      exact hg.2.2.2.2 x hx
    rw [hu x hx.1]
    have hr0 : 0 ≤ S.r n ^ (-(0.19 * K.tau α)) :=
      Real.rpow_nonneg (hierarchy_radius_pos S n).le _
    refine ⟨hP.1.trans (mul_le_mul_of_nonneg_right hCC (hP0 x)), ?_⟩
    exact hP.2.trans (mul_le_mul_of_nonneg_right hCC hr0)

end IsotropicDrift.Construction

end

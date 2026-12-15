/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Proofs.UpdateCompetitor.Scales
import IsotropicDrift.Proofs.UpdateCompetitor.StripClaims
import IsotropicDrift.Proofs.UpdateStage2b.Obstacle
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The geometric facts of Stage 2 at a large base scale (Section 11)

Collected under the standing prefix `ForHierarchyScales`: the scales (`1000 H ≤ S`,
`H/S, N_{n+8} H/S ≤ r^{-0.4τ}`, `r^{1-τ} ≤ H`), the root balls (`b_i ≤ (15/2) r^{1-2τ}`),
the components of `H(3.6)` (diameter `≤ 24 r^{1-2τ}`, whole or in `Σ_H^+`), the old obstacle
inside the holes and the plateaux, and the vanishing of `Π` and `∇λ_i` on it.
-/

public section

open Set Filter MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

/-- The facts of the geometry at stage `n`, substep `ν`. -/
structure S2bGeom (π : Vec d → ℝ) (p : ConstructionParams d) (n ν : ℕ) (st : State d) :
    Prop where
  one_le_r : 1 ≤ p.S.r n
  tau_pos : 0 < p.K.tau p.α
  side_pos : 0 < p.rShifted (n + 1)
  side_le : 1000 * p.rShifted (n + 1) ≤ substepScale p n (ν + 1)
  side_ratio : p.rShifted (n + 1) / substepScale p n (ν + 1) ≤
    p.S.r n ^ (-(0.4 * p.K.tau p.α))
  count_ratio : (p.S.capN (n + 8) : ℝ) * p.rShifted (n + 1) / substepScale p n (ν + 1) ≤
    p.S.r n ^ (-(0.4 * p.K.tau p.α))
  side_large : p.S.r n ^ (1 - p.K.tau p.α) ≤ p.rShifted (n + 1)
  roots : CmpRootGeometry p st (p.rShifted (n + 1))
  root_radius : ∀ i ∈ oldRoots p st,
    i.radius ≤ 15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α)
  index : ∀ (s : ℝ) (z : Fin d → ℤ), (annIndex p st s z).Finite
  diam : ∀ x ∈ fillBalls st.labels 3.6,
    ∀ y ∈ connectedComponentIn (fillBalls st.labels 3.6) x,
    ∀ w ∈ connectedComponentIn (fillBalls st.labels 3.6) x,
      vecEuclideanNorm (y - w) ≤ 24 * p.S.r n ^ (1 - 2 * p.K.tau p.α)
  components : ∀ (z z0 : Fin d → ℤ) (Pm : Set (Vec d)),
    ∀ x ∈ fillBalls st.labels 3.6,
      let C := connectedComponentIn (fillBalls st.labels 3.6) x
      let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
      ((U ∩ C).Nonempty →
        Disjoint (U ∩ C) (cmpSigmaH U Pm (p.rShifted (n + 1))) →
        C ⊆ U ∧ ∀ k : Fin d → ℤ,
          (∃ y ∈ C, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0) →
          C ⊆ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ∧
            k ∈ cmpCells p n ν z z0 Pm) ∧
      ((U ∩ C ∩ cmpSigmaH U Pm (p.rShifted (n + 1))).Nonempty →
        C ⊆ cmpSigmaHPlus U Pm (p.rShifted (n + 1)) ∧
          ∀ xW : Vec d, (cube xW (2 * p.rShifted (n + 1)) ∩ C).Nonempty →
            cube xW (2 * p.rShifted (n + 1)) ⊆ cmpSigmaHPlus U Pm (p.rShifted (n + 1)))
  obstacle : (∀ᵐ x ∂volume, x ∈ closure (oldObstacle p st.labels) →
      x ∈ holeUnion p st ∧ x ∈ fillBalls st.labels 3.20) ∧
    ballUnion 1.60 st.labels ⊆ closure (oldObstacle p st.labels)
  vanish : ∀ (U : Set (Vec d)), Bornology.IsBounded U → ∀ dlam : Label d → Vec d → Vec d,
    (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
      HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
    ∀ᵐ y ∂volume, y ∈ closure (oldObstacle p st.labels) → piAnn p st y = 0 ∧
      ∀ i ∈ oldRoots p st, (eBall i.center (1.62 * i.radius) ∩ U).Nonempty → dlam i y = 0

private theorem s2b_one_le_cRad' (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have h : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [h]

/-- **The geometry of Stage 2** holds at all large base scales. -/
theorem s2b_geometry (hd : 3 ≤ d) {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      S2bGeom π (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν st := by
  have hsc : ForHierarchyScales d fun K α T =>
      (∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
        let H := p.rShifted (n + 1)
        let s := substepScale p n (ν + 1)
        0 < H ∧ 0 < s ∧ T.r n ≤ s ∧ 1000 * H ≤ s ∧
          H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          (T.capN (n + 8) : ℝ) * H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          T.r n ^ (1 - K.tau α) ≤ H ∧
          ∀ H' : Set (Label d), IsAdmissibleHierarchy T n H' → ∀ β ∈ H',
            cRad d * β.radius ≤ H / 10 ^ 6 ∧
              cRad d * β.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α)) ∧
      0 < K.tau α := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    obtain ⟨M, hM⟩ := exists_cmpScale_threshold (K := K) hd hα
    exact ⟨M, fun S hS => ⟨hM S hS, K.tau_pos hα⟩⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hsc
    (ForHierarchyScales.and (cmpRootGeometry_of_threshold hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (cmp_strip_components hd hπ)
    (ForHierarchyScales.and (s2b_obstacle_geometry hd)
    (ForHierarchyScales.and (oldRoots_subset_dilated_nominal hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
    (dlam_eq_zero_off_clearing_exterior hd))))))))
  rintro K α T ⟨⟨hsc, ht⟩, hgeo, hann, hstrip, hobs, hroots, hPi, hdl⟩ E η Λ n ν st hadm
  obtain ⟨hH, -, -, hHS, hHSr, hN, hrH, hlab⟩ := hsc E η Λ n ν
  have G := hgeo E η Λ n st hadm ((⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).rShifted (n + 1))
    fun β hβ => (hlab st.labels hadm β hβ).1
  have hr1 : 1 ≤ T.r n := by
    unfold ScaleParameters.r
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num : 0 < 3)
  refine
    { one_le_r := hr1
      tau_pos := ht
      side_pos := hH
      side_le := hHS
      side_ratio := hHSr
      count_ratio := hN
      side_large := hrH
      roots := G
      root_radius := fun i hi => ?_
      index := fun s z => hann n st hadm _ s z
      diam := fun x hx => ((hstrip E η Λ n ν st hadm 0 0 ∅).2 x hx).1
      components := fun z z0 Pm x hx => ((hstrip E η Λ n ν st hadm z z0 Pm).2 x hx).2
      obstacle := ⟨(hobs E η Λ n st hadm).1, (hobs E η Λ n st hadm).2.1⟩
      vanish := fun U hU dlam hdlam => ?_ }
  · obtain ⟨β, hβ, rfl⟩ := hroots n st hadm _ hi
    have h := (hlab st.labels hadm β hβ).2
    have h1 := mul_le_mul_of_nonneg_right (s2b_one_le_cRad' d) (hadm.1.1 β hβ).1.le
    change 2.50 * β.radius ≤ 15 / 2 * T.r n ^ (1 - 2 * K.tau α)
    linarith only [h, h1]
  · set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
    have hfin := G.finite U hU
    have hall : ∀ᵐ x ∂volume, ∀ i ∈ hfin.toFinset,
        x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) → dlam i x = 0 := by
      refine (eventually_all_finset _).mpr fun i hi => ?_
      have hi' := (hfin.mem_toFinset.mp hi).1
      exact hdl n st hadm p i hi' (G.radius i hi').1 (dlam i) (hdlam i hi').1 (hdlam i hi').2
    filter_upwards [hall] with y hy hyK
    refine ⟨(hPi n st hadm p).2.2 y (fun h => h hyK), fun i hi hne => ?_⟩
    refine hy i (hfin.mem_toFinset.mpr ⟨hi, hne⟩) fun h => h.2 ?_
    rw [obstacleSet_oldBalls]
    exact hyK

end IsotropicDrift.UpdateStage2b

end

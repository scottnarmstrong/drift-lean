/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The patch balls of one root generation are disjoint (Section 11)

The root of a hole is a label of `ℋ_n`; two holes whose root labels have the same generation have
roots at distance at least `r_sep (r̃_β + r̃_β') ≥ 8 (r_D + r_D')` (admissibility, `r_sep ≥ 24 C_rad`),
so the balls `B_{1.65 r_D}(x_D)` of the patches are disjoint. The generation used is the one of a
root label, a number at most `n`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **Disjoint patch balls within a generation** (Section 11). -/
theorem newres_hole_gen (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels →
      ∃ gen : Hole d → ℕ,
        (∀ D ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st.labels, gen D ≤ n) ∧
        ∀ D ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st.labels,
        ∀ D' ∈ holes (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st.labels,
          D' ≠ D → gen D' = gen D →
          Disjoint (eBall D.rootCenter (1.65 * D.rootRadius))
            (eBall D'.rootCenter (1.65 * D'.rootRadius)) := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd) (updRes_geometry hd))
  intro K α T ⟨hroots, hgeom⟩ E η Λ n st hH
  set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
  have hG := hgeom E η Λ n st hH
  have hex : ∀ D ∈ holes p st.labels, ∃ β ∈ st.labels, D.rootCenter = β.center ∧
      D.rootRadius = 3 * (cRad d * β.radius) := fun D hD => by
    obtain ⟨⟨β, hβ, h1, h2, -⟩, -⟩ := hroots n st.labels hH D hD
    exact ⟨β, hβ, h1, h2⟩
  let gen : Hole d → ℕ := fun D =>
    if h : D ∈ holes p st.labels then (Classical.choose (hex D h)).generation else 0
  have hgen : ∀ D (h : D ∈ holes p st.labels), gen D = (Classical.choose (hex D h)).generation :=
    fun D h => by simp only [gen, h, dite_true]
  refine ⟨gen, fun D hD => ?_, fun D hD D' hD' hne heq => ?_⟩
  · rw [hgen D hD]
    obtain ⟨hβ, -⟩ := Classical.choose_spec (hex D hD)
    exact (hH.1.1 _ hβ).2.2
  · obtain ⟨hβ, hc, hr⟩ := Classical.choose_spec (hex D hD)
    obtain ⟨hβ', hc', hr'⟩ := Classical.choose_spec (hex D' hD')
    set β := Classical.choose (hex D hD)
    set β' := Classical.choose (hex D' hD')
    rw [hgen D hD, hgen D' hD'] at heq
    have hrad : 0 < β.radius := (hH.1.1 β hβ).1
    have hrad' : 0 < β'.radius := (hH.1.1 β' hβ').1
    have hcr := cRad_pos d
    have hne' : β ≠ β' := by
      intro hbb
      apply hne
      obtain ⟨-, -, hRpos, -, -, -⟩ := hG.hole D hD
      obtain ⟨-, -, -, -, -, -⟩ := hG.hole D' hD'
      have hroot := (hroots n st.labels hH D hD).2.2.1
      have hroot' := (hroots n st.labels hH D' hD').2.2.1
      have hcen : D'.rootCenter = D.rootCenter := by rw [hc, hc', hbb]
      have hrr : D'.rootRadius = D.rootRadius := by rw [hr, hr', hbb]
      have hpt : D.rootCenter ∈ D.carrier ∩ D'.carrier := by
        refine ⟨(hG.hole D hD).2.1, ?_⟩
        have := hroot'
        rw [hcen, hrr] at this
        exact this (by
          show vecEuclideanNorm (D.rootCenter - D.rootCenter) < D.rootRadius
          rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hRpos)
      by_contra hDD
      exact Set.disjoint_left.mp (hG.disjoint D hD D' hD' (Ne.symm hDD)) hpt.1 hpt.2
    have hsep := hH.2.1 β hβ β' hβ' hne' heq.symm
    have hrs := K.rSep_ge
    refine Set.disjoint_left.mpr fun w hw hw' => ?_
    have h1 : vecEuclideanNorm (w - D.rootCenter) < 1.65 * D.rootRadius := hw
    have h2 : vecEuclideanNorm (w - D'.rootCenter) < 1.65 * D'.rootRadius := hw'
    have h3 := vecEuclideanNorm_add_le (D.rootCenter - w) (w - D'.rootCenter)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm D.rootCenter w] at h3
    rw [hc, hc'] at h3
    rw [hc, hr] at h1
    rw [hc', hr'] at h2
    have h4 : (24 * cRad d) * (β.radius + β'.radius) ≤
        K.rSep * (β.radius + β'.radius) := by
      exact mul_le_mul_of_nonneg_right hrs (by linarith only [hrad, hrad'])
    nlinarith only [h1, h2, h3, hsep, h4, hcr, hrad, hrad']

end IsotropicDrift.Construction

end

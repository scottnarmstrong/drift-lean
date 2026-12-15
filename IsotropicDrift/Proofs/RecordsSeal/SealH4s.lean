/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 9: (H4)(s) at stage `t` (Section 13)

Let `D ∈ 𝒟_t` meet `z + 32T□₀` and miss `⋃𝒫_t`. If `D` meets the zone `⋃_α B_{3.2 r̂_α}(x_α)` of
the new labels it lies in `𝒩_t`, where `e_t = 0`. Otherwise, by rebuilding, `D ∈ 𝒟_n`; if `D` meets
`𝒫_n^-` it lies in `⋃𝒫_t ∪ 𝒩_t` (step 8) hence in `𝒩_t`; if not, it is sealed: `e'_t = 0` a.e. on `D`,
and `∇ζ_γ = 0` a.e. on `D ⊆ B_{4 r̂_β}(x_β)`, so `e_t = 0` a.e. on `D` by `p.install`(i).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **(H4)(s) at stage `t`** (Section 13), for a field `res` with the residual identities of
`p.install`(i); `rγ` is the cutoff residual of each group. -/
theorem recordsSeal_H4s (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {T : ℝ}
    (res : PDE.Vec d → PDE.Vec d) (aγ : GroupBall d → PDE.Vec d → ℝ)
    (rγ : GroupBall d → PDE.Vec d → PDE.Vec d)
    (hoff : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
      res x = c.eNew n x)
    (hin : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      res x = aγ γ x • c.eNew n x + rγ γ x)
    (hnew : ∀ᵐ x ∂(volume.restrict (c.newRegion n)), res x = 0)
    (hr0 : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
      ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), rγ γ x = 0)
    (hmeasB : ∀ β ∈ (c.st n).labels, MeasurableSet (eBall β.center (4 * (cRad d * β.radius))))
    (hadmc : (c.admitted n).Countable) (hholesc : (c.holes (n + 1)).Countable)
    (hmeasD : ∀ D ∈ c.holes (n + 1), MeasurableSet D.carrier)
    (hmeasN : MeasurableSet (c.newRegion n))
    (hmeasR : ∀ γ ∈ c.admitted n, MeasurableSet (repairBall γ))
    (hci : ∀ D ∈ c.holes (n + 1), (D.carrier ∩ pendingMaterial (c.holes (n + 1)) (c.pendingNext n)).Nonempty →
      D.carrier ⊆ pendingMaterial (c.holes (n + 1)) (c.pendingNext n))
    (hreb1 : ∀ D ∈ c.holes (n + 1), Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
      eBall α.center (3.2 * (cRad d * α.radius))) → D ∈ c.holes n)
    (hreb2 : ∀ D ∈ c.holes (n + 1), (D.carrier ∩ ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
      eBall α.center (3.2 * (cRad d * α.radius))).Nonempty → D.carrier ⊆ c.newRegion n)
    (hregion : ∀ D ∈ c.holes n, (D.carrier ∩ c.mask n).Nonempty →
      (D.carrier ∩ cube (latticePoint z) (32 * T)).Nonempty →
        D.carrier ⊆ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) ∪ c.newRegion n)
    (hsealed : ∀ D ∈ c.holes n, (D.carrier ∩ cube (latticePoint z) (34 * T)).Nonempty →
      Disjoint D.carrier (c.mask n) → ∀ᵐ x ∂volume.restrict D.carrier, c.eNew n x = 0)
    (hroot : ∀ D ∈ c.holes n, ∃ β ∈ (c.st n).labels, D.carrier ⊆ eBall β.center (4 * (cRad d * β.radius)))
    (hT : 0 ≤ T) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∈ cube (latticePoint z) (32 * T) ∩ ((⋃ h ∈ c.holes (n + 1), h.carrier) \
        pendingMaterial (c.holes (n + 1)) (c.pendingNext n)) → res x = 0 := by
  have hmain : ∀ D ∈ c.holes (n + 1), ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∈ D.carrier → (∃ x₀ ∈ D.carrier ∩ cube (latticePoint z) (32 * T),
        x₀ ∉ pendingMaterial (c.holes (n + 1)) (c.pendingNext n)) → res x = 0 := by
    intro D hD
    by_cases hex : ∃ x₀ ∈ D.carrier ∩ cube (latticePoint z) (32 * T),
        x₀ ∉ pendingMaterial (c.holes (n + 1)) (c.pendingNext n)
    swap
    · exact Filter.Eventually.of_forall fun x _ h => absurd h hex
    obtain ⟨x₀, ⟨hx₀D, hx₀z⟩, hx₀p⟩ := hex
    have hDp : D.carrier ∩ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) = ∅ := by
      by_contra hne
      exact hx₀p (hci D hD (nonempty_iff_ne_empty.mpr hne) hx₀D)
    -- `D ⊆ 𝒩_t`
    have hNcase : D.carrier ⊆ c.newRegion n → ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        x ∈ D.carrier → res x = 0 := by
      intro hDN
      have := (ae_restrict_iff' hmeasN).mp hnew
      filter_upwards [this] with x hx hxD
      exact hx (hDN hxD)
    by_cases hz : (D.carrier ∩ ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
        eBall α.center (3.2 * (cRad d * α.radius))).Nonempty
    · filter_upwards [hNcase (hreb2 D hD hz)] with x hx hxD _ using hx hxD
    · have hdis : Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
          eBall α.center (3.2 * (cRad d * α.radius))) :=
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hz)
      have hDn := hreb1 D hD hdis
      by_cases hm : (D.carrier ∩ c.mask n).Nonempty
      · have hsub := hregion D hDn hm ⟨x₀, hx₀D, hx₀z⟩
        have hDN : D.carrier ⊆ c.newRegion n := fun x hx =>
          (hsub hx).resolve_left fun hp => by
            have : x ∈ D.carrier ∩ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) := ⟨hx, hp⟩
            rw [hDp] at this
            exact this
        filter_upwards [hNcase hDN] with x hx hxD _ using hx hxD
      · have hdm : Disjoint D.carrier (c.mask n) :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm)
        have hz34 : (D.carrier ∩ cube (latticePoint z) (34 * T)).Nonempty :=
          ⟨x₀, hx₀D, cube_subset_cube_of_le _ (by linarith only [hT]) hx₀z⟩
        have hs := (ae_restrict_iff' (hmeasD D hD)).mp (hsealed D hDn hz34 hdm)
        obtain ⟨β, hβ, hDβ⟩ := hroot D hDn
        have hin' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ γ ∈ c.admitted n, x ∈ repairBall γ →
            res x = aγ γ x • c.eNew n x + rγ γ x := by
          refine (ae_ball_iff hadmc).mpr fun γ hγ => ?_
          exact (ae_restrict_iff' (hmeasR γ hγ)).mp (hin γ hγ)
        have hr0' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ γ ∈ c.admitted n,
            x ∈ eBall β.center (4 * (cRad d * β.radius)) → rγ γ x = 0 :=
          (ae_ball_iff hadmc).mpr fun γ hγ => (ae_restrict_iff' (hmeasB β hβ)).mp (hr0 γ hγ β hβ)
        filter_upwards [hs, hoff, hin', hr0'] with x hx1 hx2 hx3 hx4 hxD _
        have he := hx1 hxD
        by_cases hr : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
        · obtain ⟨γ, hγ, hxγ⟩ := hr
          rw [hx3 γ hγ hxγ, he, smul_zero, zero_add]
          exact hx4 γ hγ (hDβ hxD)
        · push Not at hr
          rw [hx2 hr, he]
  have hall := (ae_ball_iff hholesc).mpr hmain
  filter_upwards [hall] with x hx ⟨hxz, hxU, hxp⟩
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
  exact hx D hD hxD ⟨x, ⟨hxD, hxz⟩, hxp⟩

end IsotropicDrift.Construction.RecordsSeal

end

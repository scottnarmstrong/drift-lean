/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.InstallAssembly.Disjoint

/-!
# The slope of the cutoff lives off the removed set

Where `∇ζ_γ ≠ 0` we have `1.26 R ≤ |x - x_γ| ≤ 1.49 R` and, a.e., `x ∉ 𝒰_t`: the removed set is
inside `B_{1.51}[ℋ_t]`, the old balls lie in the balls `B_{4 r̂_β}(x_β)` where `∇ζ_γ = 0`, and the
balls of the new labels lie in the enclosing balls of their groups (Section 13, (f) and the
proof of `(iii)`).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem instAsm_one_le_cRad : (1 : ℝ) ≤ cRad d := by
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  unfold cRad
  linarith only [hp]

private theorem instAsm_isOpen_eBall'' (z : Vec d) (r : ℝ) : IsOpen (eBall z r) := by
  have : eBall z r = (fun y => vecEuclideanNorm (y - z)) ⁻¹' Iio r := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- Off the removed set, the points are at least `1.5 r̃_α` from the center of each candidate
of an admitted group (the new labels have balls `B_{1.50 r̃_α}(x_α)` in `𝒰_t`). -/
theorem instAsm_off_candidates (c : RepairCtx d) (n : ℕ)
    (hinc : ballUnion 1.50 (upTo (c.nextLabels n) (n + 1)) ⊆ removedSet c.p (n + 1) (c.nextLabels n))
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : Vec d}
    (hx : x ∉ removedSet c.p (n + 1) (c.nextLabels n)) {α : CandBall d} (hα : α ∈ γ.ancestry) :
    1.5 * α.radius ≤ vecEuclideanNorm (x - α.center) := by
  refine not_lt.mp fun h => hx (hinc ?_)
  refine mem_iUnion₂.mpr ⟨⟨α.center, α.radius, n + 1⟩, ⟨Or.inr ⟨γ, hγ, α, hα, rfl⟩, le_rfl⟩, ?_⟩
  change vecEuclideanNorm (x - α.center) < 1.50 * α.radius
  exact h.trans_le (le_of_eq (by norm_num))

/-- **Geometry of the support of `∇ζ_γ`.** -/
theorem instAsm_dzeta_ne_zero_geometry (c : RepairCtx d) (n : ℕ)
    (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (hαpos : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry, 0 < α.radius)
    (hanc : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry,
      eBall α.center (4 * (cRad d * α.radius)) ⊆ closedEBall γ.center γ.radius)
    (hβpos : ∀ β ∈ (c.st n).labels, 0 < β.radius)
    (hcount : (c.st n).labels.Countable)
    (hinc : removedSet c.p (n + 1) (c.nextLabels n) ⊆
      ballUnion 1.51 (upTo (c.nextLabels n) (n + 1)))
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) (w : InstallWitness d)
    (hwz : ∀ᵐ x ∂(volume : Measure (Vec d)), vecEuclideanNorm (x - γ.center) < 1.26 * γ.radius →
      w.dzeta x = 0)
    (hwo : ∀ᵐ x ∂(volume : Measure (Vec d)), 1.49 * γ.radius < vecEuclideanNorm (x - γ.center) →
      w.dzeta x = 0)
    (hold : ∀ β ∈ (c.st n).labels,
      ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), w.dzeta x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), w.dzeta x ≠ 0 →
      1.26 * γ.radius ≤ vecEuclideanNorm (x - γ.center) ∧
      vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius ∧
      x ∉ removedSet c.p (n + 1) (c.nextLabels n) := by
  have hold' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ β ∈ (c.st n).labels,
      x ∈ eBall β.center (4 * (cRad d * β.radius)) → w.dzeta x = 0 := by
    refine (ae_ball_iff hcount).mpr fun β hβ => ?_
    exact (ae_restrict_iff' (instAsm_isOpen_eBall'' _ _).measurableSet).mp (hold β hβ)
  filter_upwards [hwz, hwo, hold'] with x h1 h2 h3 hne
  have hRγ := hR γ hγ
  have hlo : 1.26 * γ.radius ≤ vecEuclideanNorm (x - γ.center) :=
    not_lt.mp fun h => hne (h1 h)
  have hhi : vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius :=
    not_lt.mp fun h => hne (h2 h)
  refine ⟨hlo, hhi, fun hxU => ?_⟩
  obtain ⟨β, ⟨hβH, -⟩, hxβ⟩ := mem_iUnion₂.mp (hinc hxU)
  have hxβ' : vecEuclideanNorm (x - β.center) < 1.51 * β.radius := hxβ
  rcases hβH with hβ | ⟨γ', hγ', α, hα, rfl⟩
  · refine hne (h3 β hβ ?_)
    have h4 : 1.51 * β.radius ≤ 4 * (cRad d * β.radius) := by
      have := instAsm_one_le_cRad (d := d)
      nlinarith only [this, hβpos β hβ]
    exact hxβ'.trans_le h4
  · have hxα : x ∈ eBall α.center (4 * (cRad d * α.radius)) := by
      have h4 : 1.51 * α.radius ≤ 4 * (cRad d * α.radius) := by
        have := instAsm_one_le_cRad (d := d)
        nlinarith only [this, hαpos γ' hγ' α hα]
      exact hxβ'.trans_le h4
    have hcl : vecEuclideanNorm (x - γ'.center) ≤ γ'.radius := hanc γ' hγ' α hα hxα
    by_cases hg : γ' = γ
    · subst hg
      linarith only [hcl, hlo, hRγ]
    · have hx1 : x ∈ repairBall γ' := lt_of_le_of_lt hcl (by linarith only [hR γ' hγ'])
      have hx2 : x ∈ repairBall γ := lt_of_le_of_lt hhi (by linarith only [hRγ])
      exact Set.disjoint_left.mp (instAsm_admitted_disjoint c n hγ' hγ hg) hx1 hx2

end IsotropicDrift.Construction

end

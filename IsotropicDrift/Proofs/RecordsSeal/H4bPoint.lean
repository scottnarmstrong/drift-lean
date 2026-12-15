/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 10: the pointwise bound behind (H4)(b) (Section 13)

Off `⋃𝒫_t`, a.e. on `z + 4T□₀`: `e_t = 0` on `𝒩_t` and on `⋃𝒟_t ∖ ⋃𝒫_t` (H4)(s); elsewhere the
point is off `𝒫_n^-` (step 8), off `⋃𝒟_t ⊇ 𝒰_t`, and `e_t = (g_γ - ζ_γ u_γ θ_γ) e'_t + 𝐫_γ` in a repair
ball, `e_t = e'_t` outside; `|g_γ - ζ_γ u_γ θ_γ| ≤ 1 + |g_γ - 1|`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- **Pointwise (H4)(b)** (Section 13). -/
theorem recordsSeal_H4b_point (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} {T K₁ R : ℝ}
    (res : PDE.Vec d → PDE.Vec d) (aγ : GroupBall d → PDE.Vec d → ℝ)
    (rγ : GroupBall d → PDE.Vec d → PDE.Vec d) (hK : 0 ≤ K₁) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hoff : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
      res x = c.eNew n x)
    (hin : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      res x = aγ γ x • c.eNew n x + rγ γ x)
    (hnew : ∀ᵐ x ∂(volume.restrict (c.newRegion n)), res x = 0)
    (hs : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∈ cube (latticePoint z) (32 * T) ∩ ((⋃ h ∈ c.holes (n + 1), h.carrier) \
        pendingMaterial (c.holes (n + 1)) (c.pendingNext n)) → res x = 0)
    (hmask : c.mask n ∩ cube (latticePoint z) (32 * T) ⊆
      pendingMaterial (c.holes (n + 1)) (c.pendingNext n) ∪ c.newRegion n)
    (hrem : ∀ x, x ∉ (⋃ h ∈ c.holes (n + 1), h.carrier) → x ∉ removedSet c.p (n + 1) (c.nextLabels n))
    (hab : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ repairBall γ →
      x ∉ removedSet c.p (n + 1) (c.nextLabels n) → |aγ γ x| ≤ 1 + K₁)
    (hr : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ repairBall γ →
      vecEuclideanNorm (rγ γ x) ≤ R)
    (hadmc : (c.admitted n).Countable) (hmeasN : MeasurableSet (c.newRegion n))
    (hmeasR : ∀ γ ∈ c.admitted n, MeasurableSet (repairBall γ)) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ cube (latticePoint z) (4 * T) →
      (pendingMaterial (c.holes (n + 1)) (c.pendingNext n))ᶜ.indicator
          (fun y => vecEuclideanNorm (res y)) x ≤
        (1 + K₁) * (c.mask n)ᶜ.indicator (fun y => vecEuclideanNorm (c.eNew n y)) x + R := by
  have hin' : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ γ ∈ c.admitted n, x ∈ repairBall γ →
      res x = aγ γ x • c.eNew n x + rγ γ x :=
    (ae_ball_iff hadmc).mpr fun γ hγ => (ae_restrict_iff' (hmeasR γ hγ)).mp (hin γ hγ)
  have hab' := (ae_ball_iff hadmc).mpr hab
  have hr' := (ae_ball_iff hadmc).mpr hr
  have hnew' := (ae_restrict_iff' hmeasN).mp hnew
  filter_upwards [hoff, hs, hin', hab', hr', hnew'] with x h1 h2 h3 h4 h5 h6 hx4
  have hx32 : x ∈ cube (latticePoint z) (32 * T) :=
    cube_subset_cube_of_le _ (by linarith only [hT]) hx4
  have hg0 : 0 ≤ (c.mask n)ᶜ.indicator (fun y => vecEuclideanNorm (c.eNew n y)) x :=
    Set.indicator_nonneg (fun y _ => vecEuclideanNorm_nonneg _) x
  have hrhs : 0 ≤ (1 + K₁) * (c.mask n)ᶜ.indicator (fun y => vecEuclideanNorm (c.eNew n y)) x + R :=
    add_nonneg (mul_nonneg (by linarith only [hK]) hg0) hR
  by_cases hxp : x ∈ pendingMaterial (c.holes (n + 1)) (c.pendingNext n)
  · rw [Set.indicator_of_notMem (show x ∉ (pendingMaterial (c.holes (n + 1)) (c.pendingNext n))ᶜ
      from fun h => h hxp)]
    exact hrhs
  rw [Set.indicator_of_mem (show x ∈ (pendingMaterial (c.holes (n + 1)) (c.pendingNext n))ᶜ from hxp)]
  by_cases hxN : x ∈ c.newRegion n
  · rw [h6 hxN, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hrhs
  by_cases hxU : x ∈ ⋃ h ∈ c.holes (n + 1), h.carrier
  · rw [h2 ⟨hx32, hxU, hxp⟩, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hrhs
  have hrm := hrem x hxU
  have hxm : x ∉ c.mask n := fun hm => ((hmask ⟨hm, hx32⟩).elim hxp hxN)
  rw [Set.indicator_of_mem (show x ∈ (c.mask n)ᶜ from hxm)] at hrhs ⊢
  by_cases hB : ∃ γ ∈ c.admitted n, x ∈ repairBall γ
  · obtain ⟨γ, hγ, hxγ⟩ := hB
    rw [h3 γ hγ hxγ]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [vecEuclideanNorm_smul]
    have h4' := h4 γ hγ hxγ hrm
    have h5' := h5 γ hγ hxγ
    have := mul_le_mul_of_nonneg_right h4' (vecEuclideanNorm_nonneg (c.eNew n x))
    linarith only [this, h5']
  · push Not at hB
    rw [h1 hB]
    have := vecEuclideanNorm_nonneg (c.eNew n x)
    nlinarith only [this, hK, hR]

end IsotropicDrift.Construction.RecordsSeal

end

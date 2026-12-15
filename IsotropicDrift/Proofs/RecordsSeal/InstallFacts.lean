/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# `p.records`, step 10: the bounds of `p.install` used for (H4)(b) (Section 13)

On a repair ball the cutoff factor of the incoming residual is `g_γ - ζ_γ u_γ θ_γ`, bounded by
`1 + |g_γ - 1|`; the correction `Σ_γ 𝐫_γ` equals `𝐫_γ` there; and an `L^∞` bound of `T Σ_γ 𝐫_γ` is a
pointwise a.e. bound.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

theorem recordsSeal_zeta_mem (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (hγ : 0 < γ.radius)
    (x : PDE.Vec d) : 0 ≤ c.zeta n γ x ∧ c.zeta n γ x ≤ 1 := by
  unfold RepairCtx.zeta
  exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) (by positivity)), min_le_left _ _⟩

/-- `|g_γ - ζ_γ u_γ θ_γ| ≤ 1 + |g_γ - 1|` (Section 13). -/
theorem recordsSeal_a_bound (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d)
    (hγ : 0 < γ.radius) {x : PDE.Vec d} (hx : x ∈ repairBall γ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |c.gGroup n γ w x - c.zeta n γ x * w.u x * θ| ≤ 1 + |c.gGroup n γ w x - 1| := by
  have hg : c.gGroup n γ w x = 1 + c.zeta n γ x * (w.u x - 1) := by
    simp only [RepairCtx.gGroup, hx, ite_true]
  obtain ⟨hz0, hz1⟩ := recordsSeal_zeta_mem c n γ hγ x
  have key : c.gGroup n γ w x - c.zeta n γ x * w.u x * θ =
      (1 - c.zeta n γ x * θ) + (c.gGroup n γ w x - 1) * (1 - θ) := by rw [hg]; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have h1 : |1 - c.zeta n γ x * θ| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hz0, hz1, hθ0, hθ1]
  have h2 : |(c.gGroup n γ w x - 1) * (1 - θ)| ≤ |c.gGroup n γ w x - 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith only [hθ0, hθ1])
  linarith only [h1, h2]

/-- On a repair ball `Σ_γ 𝐫_γ = 𝐫_γ`. -/
theorem recordsSeal_rAll_eq (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hdisj : (c.admitted n).PairwiseDisjoint repairBall)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d} (hx : x ∈ repairBall γ) :
    c.rAll kit n w x = c.rGroup kit n γ (w γ) x := by
  classical
  have hoff (γ' : GroupBall d) (hγ' : γ' ∈ c.admitted n) (hne : γ' ≠ γ) : x ∉ repairBall γ' :=
    fun hx' => Set.disjoint_left.mp (hdisj hγ' hγ hne) hx' hx
  have hsingle : (↑({γ} : Finset (GroupBall d)) : Set (GroupBall d)) ⊆ c.admitted n := by
    simpa only [Finset.coe_singleton, singleton_subset_iff] using hγ
  unfold RepairCtx.rAll
  rw [finsum_mem_eq_sum_of_subset _ (t := {γ}) ?_ hsingle, Finset.sum_singleton]
  intro γ' h
  apply Finset.mem_singleton.mpr
  by_contra hne
  apply h.2
  have hno : x ∉ eBall γ'.center (1.50 * γ'.radius) := fun hb => hoff γ' h.1 hne (by
    have hb' : PDE.vecEuclideanNorm (x - γ'.center) < 1.50 * γ'.radius := hb
    have hn := PDE.vecEuclideanNorm_nonneg (x - γ'.center)
    change PDE.vecEuclideanNorm (x - γ'.center) < 2 * γ'.radius
    linarith only [hb', hn])
  simp only [RepairCtx.rGroup, hno, ite_false]

/-- An `L^∞` bound is a pointwise a.e. bound. -/
theorem recordsSeal_ae_le_of_top {f : PDE.Vec d → PDE.Vec d} {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (h : ENNReal.ofReal T * eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) ⊤ volume ≤
      ENNReal.ofReal B) : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), PDE.vecEuclideanNorm (f x) ≤ B / T := by
  have hne : eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) ⊤ volume ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hT)] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have h1 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      ‖PDE.vecEuclideanNorm (f x)‖ₑ ≤ eLpNorm (fun x => PDE.vecEuclideanNorm (f x)) ⊤ volume := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_of_eLpNorm_ne_top hne)]
    exact enorm_ae_le_eLpNormEssSup _ _
  filter_upwards [h1] with x hx
  have h2 : ENNReal.ofReal T * ‖PDE.vecEuclideanNorm (f x)‖ₑ ≤ ENNReal.ofReal B :=
    (mul_le_mul_right hx _).trans h
  rw [Real.enorm_eq_ofReal (PDE.vecEuclideanNorm_nonneg _), ← ENNReal.ofReal_mul hT.le,
    ENNReal.ofReal_le_ofReal_iff hB] at h2
  rw [le_div_iff₀ hT]
  linarith only [h2]

end IsotropicDrift.Construction.RecordsSeal

end

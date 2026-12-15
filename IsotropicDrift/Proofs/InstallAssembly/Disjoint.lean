/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Merge.Repair

/-!
# Disjoint repair balls: one group at a time

The repair balls of the groups admitted at `t` are disjoint (Section 13, (c)), so they are
countably many, and at a point of the repair ball `W_γ` the product `g_all` and the sum
`h^add_all` of `p.install` reduce to the factor and the term of `γ` (Section 13, (f)).
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem instAsm_isOpen_eBall (z : PDE.Vec d) (r : ℝ) : IsOpen (eBall z r) := by
  have : eBall z r = (fun y => PDE.vecEuclideanNorm (y - z)) ⁻¹' Iio r := rfl
  rw [this]
  exact isOpen_Iio.preimage
    (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- The repair balls of the admitted groups are pairwise disjoint. -/
theorem instAsm_admitted_disjoint (c : RepairCtx d) (n : ℕ) :
    (c.admitted n).PairwiseDisjoint repairBall := by
  intro γ hγ γ' hγ' hne
  exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n hγ.2.1 hγ'.2.1 hne

/-- The admitted groups are countably many (positive radii, disjoint open repair balls). -/
theorem instAsm_admitted_countable (c : RepairCtx d) (n : ℕ)
    (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius) : (c.admitted n).Countable :=
  (instAsm_admitted_disjoint c n).countable_of_isOpen
    (fun γ _ => instAsm_isOpen_eBall γ.center (2 * γ.radius)) (fun γ hγ => by
      refine ⟨γ.center, ?_⟩
      change PDE.vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      linarith only [hR γ hγ])

/-- If the other terms of a finite product over a set equal one, the product is the one term. -/
theorem instAsm_finprod_mem_eq_single {α : Type*} (s : Set α) (f : α → ℝ) {a : α} (ha : a ∈ s)
    (h : ∀ b ∈ s, b ≠ a → f b = 1) : ∏ᶠ b ∈ s, f b = f a := by
  classical
  rw [finprod_eq_single (fun b => ∏ᶠ (_ : b ∈ s), f b) a]
  · simp only [finprod_eq_if, ha, ↓reduceIte]
  · intro b hb
    by_cases hbs : b ∈ s
    · simp only [finprod_eq_if, hbs, ↓reduceIte]
      exact h b hbs hb
    · simp only [finprod_eq_if, hbs, ↓reduceIte]

/-- The additive version. -/
theorem instAsm_finsum_mem_eq_single {α : Type*} {M : Type*} [AddCommMonoid M] (s : Set α)
    (f : α → M) {a : α} (ha : a ∈ s) (h : ∀ b ∈ s, b ≠ a → f b = 0) :
    ∑ᶠ b ∈ s, f b = f a := by
  classical
  rw [finsum_eq_single (fun b => ∑ᶠ (_ : b ∈ s), f b) a]
  · simp only [finsum_eq_if, ha, ↓reduceIte]
  · intro b hb
    by_cases hbs : b ∈ s
    · simp only [finsum_eq_if, hbs, ↓reduceIte]
      exact h b hbs hb
    · simp only [finsum_eq_if, hbs, ↓reduceIte]

/-- Off the repair ball of `γ'` the factor is one. -/
theorem instAsm_gGroup_eq_one_of_notMem (c : RepairCtx d) (n : ℕ) (γ' : GroupBall d)
    (w : InstallWitness d) {x : PDE.Vec d} (hx : x ∉ repairBall γ') : c.gGroup n γ' w x = 1 := by
  classical
  simp only [RepairCtx.gGroup, hx, ↓reduceIte]

/-- Off the repair ball of `γ'` the correction is zero. -/
theorem instAsm_haddGroup_eq_zero_of_notMem (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (γ' : GroupBall d) (w : InstallWitness d) {x : PDE.Vec d} (hx : x ∉ repairBall γ')
    (hR : 0 ≤ γ'.radius) : c.haddGroup kit n γ' w x = 0 := by
  classical
  have : x ∉ eBall γ'.center (1.50 * γ'.radius) := fun h => hx (by
    refine lt_of_lt_of_le (show PDE.vecEuclideanNorm (x - γ'.center) < 1.50 * γ'.radius from h) ?_
    linarith only [hR])
  simp only [RepairCtx.haddGroup, this, ↓reduceIte]

/-- Off the repair ball of `γ'` the cutoff residual is zero. -/
theorem instAsm_rGroup_eq_zero_of_notMem (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (γ' : GroupBall d) (w : InstallWitness d) {x : PDE.Vec d} (hx : x ∉ repairBall γ')
    (hR : 0 ≤ γ'.radius) : c.rGroup kit n γ' w x = 0 := by
  classical
  have : x ∉ eBall γ'.center (1.50 * γ'.radius) := fun h => hx (by
    refine lt_of_lt_of_le (show PDE.vecEuclideanNorm (x - γ'.center) < 1.50 * γ'.radius from h) ?_
    linarith only [hR])
  simp only [RepairCtx.rGroup, this, ↓reduceIte]

/-- At a point of the repair ball of `γ`, `g_all` is the factor of `γ`. -/
theorem instAsm_gAll_eq (c : RepairCtx d) (n : ℕ) (w : GroupBall d → InstallWitness d)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d} (hx : x ∈ repairBall γ) :
    c.gAll n w x = c.gGroup n γ (w γ) x := by
  refine instAsm_finprod_mem_eq_single _ _ hγ fun b hb hne => ?_
  refine instAsm_gGroup_eq_one_of_notMem c n b (w b) fun hxb => ?_
  exact Set.disjoint_left.mp (instAsm_admitted_disjoint c n hb hγ hne) hxb hx

/-- At a point of the repair ball of `γ`, `h^add_all` is the term of `γ`. -/
theorem instAsm_hAddAll_eq (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 ≤ γ.radius)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d} (hx : x ∈ repairBall γ) :
    c.hAddAll kit n w x = c.haddGroup kit n γ (w γ) x := by
  refine instAsm_finsum_mem_eq_single _ _ hγ fun b hb hne => ?_
  refine instAsm_haddGroup_eq_zero_of_notMem c kit n b (w b) (fun hxb => ?_) (hR b hb)
  exact Set.disjoint_left.mp (instAsm_admitted_disjoint c n hb hγ hne) hxb hx

/-- At a point of the repair ball of `γ`, `Σ_γ 𝐫_γ` is the term of `γ`. -/
theorem instAsm_rAll_eq (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 ≤ γ.radius)
    {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d} (hx : x ∈ repairBall γ) :
    c.rAll kit n w x = c.rGroup kit n γ (w γ) x := by
  refine instAsm_finsum_mem_eq_single _ _ hγ fun b hb hne => ?_
  refine instAsm_rGroup_eq_zero_of_notMem c kit n b (w b) (fun hxb => ?_) (hR b hb)
  exact Set.disjoint_left.mp (instAsm_admitted_disjoint c n hb hγ hne) hxb hx

/-- Off every repair ball, `Σ_γ 𝐫_γ` vanishes. -/
theorem instAsm_rAll_eq_zero (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 ≤ γ.radius)
    {x : PDE.Vec d} (hx : ∀ γ ∈ c.admitted n, x ∉ repairBall γ) : c.rAll kit n w x = 0 := by
  unfold RepairCtx.rAll
  exact finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ =>
    instAsm_rGroup_eq_zero_of_notMem c kit n γ (w γ) (hx γ hγ) (hR γ hγ)

end IsotropicDrift.Construction

end

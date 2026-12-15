/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.InstallAssembly.CountBox

/-!
# Counting the groups that meet a cube

One label of generation `n + 1` of each group has its center within `R_rep ≤ T` of the center of
the group, and the groups are `4(R + R')`-separated, so distinct groups give distinct labels
(Section 13, proof of `(iv)`: "one label of each group with `W_γ ∩ Q ≠ ∅`"). At most
`13^d M` groups have a closed ball `B̄_{1.49 R}(x_γ)` meeting a cube of side `T`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Number of groups meeting a cube.** -/
theorem instAsm_group_count (c : RepairCtx d) (n : ℕ) {T : ℝ} (hT : 0 < T) (M : ℕ)
    (hcnt : ∀ y, {β ∈ c.nextLabels n | β.generation = n + 1 ∧ β.center ∈ cube y T}.encard ≤ M)
    (hne : ∀ γ ∈ c.admitted n, γ.ancestry.Nonempty)
    (hαR : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry,
      PDE.vecEuclideanNorm (α.center - γ.center) ≤ γ.radius)
    (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius ∧ γ.radius ≤ T)
    (hsep : ∀ γ ∈ c.admitted n, ∀ γ' ∈ c.admitted n, γ ≠ γ' →
      4 * (γ.radius + γ'.radius) < PDE.vecEuclideanNorm (γ.center - γ'.center))
    (x : PDE.Vec d) :
    {γ ∈ c.admitted n | (closedEBall γ.center (1.49 * γ.radius) ∩ cube x T).Nonempty}.encard ≤
      (((4 * 3 + 1) ^ d * M : ℕ) : ℕ∞) := by
  classical
  set G : Set (GroupBall d) :=
    {γ ∈ c.admitted n | (closedEBall γ.center (1.49 * γ.radius) ∩ cube x T).Nonempty} with hG
  let f : GroupBall d → Label d := fun γ =>
    if h : γ ∈ c.admitted n then
      ⟨(hne γ h).some.center, (hne γ h).some.radius, n + 1⟩ else ⟨0, 0, 0⟩
  have hfa : ∀ γ ∈ c.admitted n, ∃ α ∈ γ.ancestry, f γ = ⟨α.center, α.radius, n + 1⟩ := by
    intro γ hγ
    refine ⟨(hne γ hγ).some, (hne γ hγ).some_mem, ?_⟩
    simp only [f, hγ, ↓reduceDIte]
  have hmaps : ∀ γ ∈ G, f γ ∈ {β ∈ c.nextLabels n | β.generation = n + 1 ∧
      ∀ i, |β.center i - x i| ≤ ((3 : ℕ) : ℝ) * T} := by
    rintro γ ⟨hγ, z, hzB, hzQ⟩
    obtain ⟨α, hα, hfα⟩ := hfa γ hγ
    rw [hfα]
    refine ⟨Or.inr ⟨γ, hγ, α, hα, rfl⟩, rfl, fun i => ?_⟩
    obtain ⟨hR0, hRT⟩ := hR γ hγ
    have h1 : PDE.vecEuclideanNorm (z - γ.center) ≤ 1.49 * γ.radius := hzB
    have h2 := hαR γ hγ α hα
    have h3 : |z i - γ.center i| ≤ PDE.vecEuclideanNorm (z - γ.center) :=
      (norm_le_pi_norm (z - γ.center) i).trans (PDE.norm_le_vecEuclideanNorm _)
    have h4 : |α.center i - γ.center i| ≤ PDE.vecEuclideanNorm (α.center - γ.center) :=
      (norm_le_pi_norm (α.center - γ.center) i).trans (PDE.norm_le_vecEuclideanNorm _)
    have h5 := hzQ i (mem_univ i)
    have h3' := abs_le.mp (h3.trans h1)
    have h4' := abs_le.mp (h4.trans h2)
    show |α.center i - x i| ≤ ((3 : ℕ) : ℝ) * T
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h3'.1, h3'.2, h4'.1, h4'.2, h5.1, h5.2, hRT, hR0]
  have hinj : Set.InjOn f G := by
    intro γ hγ γ' hγ' hff
    by_contra hne'
    obtain ⟨α, hα, hfα⟩ := hfa γ hγ.1
    obtain ⟨α', hα', hfα'⟩ := hfa γ' hγ'.1
    rw [hfα, hfα'] at hff
    have hc : α.center = α'.center := by
      have := congrArg Label.center hff
      exact this
    have h1 := hαR γ hγ.1 α hα
    have h2 := hαR γ' hγ'.1 α' hα'
    have h3 := hsep γ hγ.1 γ' hγ'.1 hne'
    have h4 := PDE.vecEuclideanNorm_add_le (γ.center - α.center) (α'.center - γ'.center)
    have e : γ.center - α.center + (α'.center - γ'.center) = γ.center - γ'.center := by
      rw [← hc]
      abel
    rw [e, PDE.vecEuclideanNorm_sub_comm γ.center α.center] at h4
    have h5 := (hR γ hγ.1).1
    have h6 := (hR γ' hγ'.1).1
    linarith only [h1, h2, h3, h4, h5, h6]
  have himg : f '' G ⊆ {β ∈ c.nextLabels n | β.generation = n + 1 ∧
      ∀ i, |β.center i - x i| ≤ ((3 : ℕ) : ℝ) * T} := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hmaps γ hγ
  calc G.encard = (f '' G).encard := (hinj.encard_image).symm
    _ ≤ _ := Set.encard_le_encard himg
    _ ≤ _ := instAsm_encard_box (c.nextLabels n) (n + 1) M hT hcnt x 3

end IsotropicDrift.Construction

end

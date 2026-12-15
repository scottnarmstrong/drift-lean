/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Cores
public import IsotropicDrift.Proofs.UpdateStep7.Pass
public import IsotropicDrift.Proofs.UpdateStep7.Numerics
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# `p.update`, Step 7: the holes (Section 11)

A selected hole meeting `Q_{34T}` passes (`step7_passing`); a hole meeting the mask lies in it
(the mask is the union of the regions `I_n(B)`).
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

open IsotropicDrift.Construction UpdateRecords

variable {d : ℕ}

/-- **A hole meeting the mask lies in the mask**: the mask is `⋃_q I_n(B_q)` and the region
`I_n(B) = B ∪ ⋃{D : B_{1.85 r_D}(x_D) ∩ B ≠ ∅}` contains every hole it meets. -/
theorem hole_subset_mask_of_meets (c : RepairCtx d) (n : ℕ)
    (hsub : ∀ E ∈ c.holes n, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hdisj : ∀ D₁ ∈ c.holes n, ∀ D₂ ∈ c.holes n, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    {D : Hole d} (hD : D ∈ c.holes n) {x : Vec d} (hxD : x ∈ D.carrier) (hxm : x ∈ c.mask n) :
    D.carrier ⊆ c.mask n := by
  obtain ⟨q, hq, B, hB, hx⟩ := hxm
  have hreg : D.carrier ⊆ c.regionAt n B := by
    change x ∈ region (c.holes n) B at hx
    rcases hx with hxB | hx
    · intro y hy
      refine Or.inr (mem_iUnion₂.mpr ⟨D, hD, mem_iUnion.mpr ⟨⟨x, hsub D hD hxD, hxB⟩, hy⟩⟩)
    · obtain ⟨E, hE, hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨hne, hxE⟩ := mem_iUnion.mp hx'
      obtain rfl := hdisj D hD E hE ⟨x, hxD, hxE⟩
      intro y hy
      exact Or.inr (mem_iUnion₂.mpr ⟨D, hD, mem_iUnion.mpr ⟨hne, hy⟩⟩)
  exact fun y hy => ⟨q, hq, B, hB, hreg hy⟩

/-- The mask is open when the holes are: it is a union of regions `I_n(B)` of open balls `B`. -/
theorem isOpen_mask (c : RepairCtx d) (n : ℕ) (hopen : ∀ D ∈ c.holes n, IsOpen D.carrier) :
    IsOpen (c.mask n) := by
  have : c.mask n = ⋃ q ∈ c.activeAfter n, ⋃ B ∈ {B | c.IsBase q (n + 1) B}, c.regionAt n B := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨q, hq, B, hB, hx⟩ => ⟨q, hq, B, hB, hx⟩, fun ⟨q, hq, B, hB, hx⟩ => ⟨q, hq, B, hB, hx⟩⟩
  rw [this]
  refine isOpen_biUnion fun q _ => isOpen_biUnion fun B hB => ?_
  obtain ⟨y, r, -, rfl⟩ := hB
  refine (eBall_isOpen _ _).union ?_
  exact isOpen_biUnion fun h hh => isOpen_iUnion fun _ => hopen h hh

/-- **A selected hole meeting `Q_{34T}` passes** (Section 11), on `𝒢_{n+1}(z)`: by `ℐ_n(z)`,
`|D| ≥ c r_D^d`, `1 - α ≤ -16τ` and `η ≤ 1`,
`2 r^{2δ₁} r_D ‖ρ_nΔb_n‖_{L̲^{2d}(D)} ≤ 2d C_b η r^{1-α+5δ₁} ≤ 9·10⁻⁶ r^{-1.9τ} ε_n`. -/
theorem step7_passing {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ} (hF : Facts p)
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hball : ∀ (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holes p H,
      eBall D.rootCenter D.rootRadius ⊆ D.carrier)
    (hdrift : 2 * d * p.E.cDrift ≤ 9 / 10 ^ 10 * p.S.r n ^ (12 * p.K.tau p.α))
    (hη0 : 0 ≤ p.η) (hη : p.η ≤ 1) {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    {z : Fin d → ℤ}
    (hG : good p kit run (n + 1) z ω) {D : Hole d}
    (hsel : IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω D)
    (hmeet : (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty) :
    IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D := by
  have hd : 3 ≤ d := hF.dim
  have hd0 : 0 < d := by omega
  have hr3 : 3 ≤ p.S.r n := three_le_r p.S n
  have hr : 0 < p.S.r n := by linarith only [hr3]
  have hrT : p.S.r n ≤ p.S.r (n + 1) := by
    unfold ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) (exponent_mono p.S (Nat.le_succ n))
  have hinc : incrementEvent p n z ω := ((good_succ p kit run n z ω).mp hG).2.1
  have hDf := (holes_at hF hRun hInd ω le_rfl).hole D hsel.1
  obtain ⟨hopen, hroot, hsub1, -, hRle, -⟩ := hDf
  have hR : 0 < D.rootRadius := by
    have h : vecEuclideanNorm (D.rootCenter - D.rootCenter) < 1.01 * D.rootRadius :=
      hsub1 hroot
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
    linarith only [h]
  have hrep := (hRun.state_representative n le_rfl ω).1
  refine ⟨hsel, ?_⟩
  have hb := passing_bound hd0 hω hinc hr hrT hopen.measurableSet hR hRle hsub1
    (hball _ (hInd.h2 ω hω).1 D hsel.1) hmeet
    hη0 hrep (fun x hx => by
      have h := hsel.2.2.2 x hx
      rw [abs_of_pos ((hInd.h3 ω hω).2.2.1 x)]
      exact h.2)
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact pass_numeric hd p n hη hdrift

end IsotropicDrift.Construction.UpdateStep7

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.Calculus
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# One generation of the nonlinear step: the family of corrections

`p.update`, Step 1 (Section 11). The corrections `(w_D, P_D, 𝓔_D)` of the passing holes of one
generation are simultaneous. `NlFamily` collects the clauses of `l.patch`(a) which Step 1 uses
(Section 11) for such a family. Because the balls `B_{1.8 r_D}(x_D)` of one generation are
disjoint, at almost every point at most one `w_D` is nonzero (Section 11), so the product
`∏ (1 + w_D)` of the multipliers equals `1 + Σ w_D` there; the sums are locally finite.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The product of the multipliers `1 + w_D` of a family of holes (Section 11). -/
noncomputable def nlChi (PG : Set (Hole d)) (W : Hole d → PatchOut d) (x : Vec d) : ℝ :=
  ∏ᶠ D ∈ PG, (1 + (W D).w x)

/-- The clauses of `l.patch`(a) used by Step 1 for the simultaneous corrections `(w_D, P_D, 𝓔_D)`
of a family `PG` of holes, for the coefficient `c`, the data `F_D`, `ξ = 0` and the weak gradients
`Dw`, `DP` (Section 11). -/
structure NlFamily (p : ConstructionParams d) (st : State d) (c : Vec d → Mat d)
    (PG : Set (Hole d)) (W : Hole d → PatchOut d) (F : Hole d → Vec d → Vec d)
    (Dw : Hole d → Vec d → Vec d) (DP : Hole d → Fin d → Fin d → Vec d → Vec d) : Prop where
  sub : PG ⊆ holes p st.labels
  disj : ∀ D ∈ PG, ∀ D' ∈ PG, D ≠ D' →
    Disjoint (eBall D.rootCenter (1.8 * D.rootRadius)) (eBall D'.rootCenter (1.8 * D'.rootRadius))
  w_bdd : ∀ D ∈ PG, UpdResBdd (W D).w (Dw D)
  P_bdd : ∀ D ∈ PG, ∀ i j, UpdResBdd (fun x => (W D).P x i j) (DP D i j)
  w_supp : ∀ D ∈ PG, ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (W D).w x = 0
  supp : ∀ D ∈ PG, ∀ᵐ x ∂volume, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
    (W D).w x = 0 ∧ Dw D x = 0 ∧ (W D).P x = 0 ∧ ∀ i j, DP D i j x = 0
  eqn : ∀ D ∈ PG, ∀ᵐ x ∂volume,
    matTVec (c x) (Dw D x) - colDiv (DP D) x = -(vecIndicator D.carrier (F D) x) + (W D).E x
  E_hole : ∀ D ∈ PG, ∀ᵐ x ∂volume,
    (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \ holeUnion p st) ∨ (W D).E x = 0

namespace NlFamily

variable {p : ConstructionParams d} {n : ℕ} {st : State d} {c : Vec d → Mat d}
  {PG : Set (Hole d)} {W : Hole d → PatchOut d} {F : Hole d → Vec d → Vec d}
  {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}

/-- Locally finitely many balls `B̄_{1.65 r_D}(x_D)` of the family meet a compact set. -/
theorem finite_far (hG : UpdResGeom p n st) (hPG : PG ⊆ holes p st.labels) {K : Set (Vec d)}
    (hK : IsCompact K) :
    ∃ s : Finset (Hole d), ↑s ⊆ PG ∧
      ∀ x ∈ K, ∀ D ∈ PG, D ∉ s → x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  have hfin : {D ∈ PG | D.rootCenter ∈ Metric.closedBall (0 : Vec d) (C + 1.65 * p.S.r n)}.Finite :=
    (hG.finite _ Metric.isBounded_closedBall).subset fun D hD => ⟨hPG hD.1, hD.2⟩
  refine ⟨hfin.toFinset, fun D hD => (hfin.mem_toFinset.mp hD).1,
    fun x hx D hD hDs hxD => hDs (hfin.mem_toFinset.mpr ⟨hD, ?_⟩)⟩
  obtain ⟨_, _, hR, hRr, _⟩ := hG.hole D (hPG hD)
  have h₁ : ‖D.rootCenter - x‖ ≤ 1.65 * D.rootRadius :=
    (norm_le_vecEuclideanNorm _).trans
      ((vecEuclideanNorm_sub_comm D.rootCenter x).le.trans hxD)
  have h₂ : ‖x‖ ≤ C := hC x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h₃ := norm_le_norm_sub_add D.rootCenter x
  linarith only [h₁, h₂, h₃, hRr]

/-- Almost everywhere, every correction vanishes with its gradients off its ball. -/
theorem ae_supp (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP) :
    ∀ᵐ x ∂volume, ∀ D ∈ PG, x ∉ closedEBall D.rootCenter (1.65 * D.rootRadius) →
      (W D).w x = 0 ∧ Dw D x = 0 ∧ (W D).P x = 0 ∧ ∀ i j, DP D i j x = 0 :=
  (ae_ball_iff (hG.countable_holes.mono h.sub)).mpr h.supp

/-- At almost every point at most one multiplier `w_D` is nonzero (Section 11). -/
theorem ae_sparse (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP) :
    ∀ᵐ x ∂volume, ∀ D ∈ PG, ∀ D' ∈ PG, D ≠ D' → (W D).w x = 0 ∨ (W D').w x = 0 := by
  filter_upwards [(ae_ball_iff (hG.countable_holes.mono h.sub)).mpr h.w_supp] with x hx D hD D' hD' hne
  by_contra hcon
  rw [not_or] at hcon
  have h₁ : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
    by_contra hn; exact hcon.1 (hx D hD hn)
  have h₂ : x ∈ eBall D'.rootCenter (1.45 * D'.rootRadius) := by
    by_contra hn; exact hcon.2 (hx D' hD' hn)
  have hR := (hG.hole D (h.sub hD)).2.2.1
  have hR' := (hG.hole D' (h.sub hD')).2.2.1
  exact Set.disjoint_left.mp (h.disj D hD D' hD' hne)
    (eBall_mono_radius _ (by nlinarith only [hR]) h₁)
    (eBall_mono_radius _ (by nlinarith only [hR']) h₂)

/-- A finite family with at most one nonzero term: `∏ (1 + f) = 1 + Σ f`. -/
theorem prod_one_add_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a = 0 ∨ f b = 0) :
    ∏ a ∈ s, (1 + f a) = 1 + ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : ∀ b ∈ t, ∀ b' ∈ t, b ≠ b' → f b = 0 ∨ f b' = 0 :=
      fun b hb b' hb' hne => hf b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb') hne
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih ht]
    by_cases h0 : f a = 0
    · rw [h0]; ring
    · have : ∑ b ∈ t, f b = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : a ≠ b := fun e => ha (e ▸ hb)
        exact (hf a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) hne).resolve_left h0
      rw [this]; ring

/-- At almost every point, the product of the multipliers is `1 + Σ w_D`. -/
theorem chi_ae (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP) :
    ∀ᵐ x ∂volume, nlChi PG W x = 1 + ∑ᶠ D ∈ PG, (W D).w x := by
  classical
  filter_upwards [h.ae_supp hG, h.ae_sparse hG] with x hx hsp
  obtain ⟨s, hs, hfar⟩ := finite_far hG h.sub (isCompact_singleton (x := x))
  have h0 (D : Hole d) (hD : D ∈ PG) (hDs : D ∉ s) : (W D).w x = 0 :=
    (hx D hD (hfar x (mem_singleton x) D hD hDs)).1
  unfold nlChi
  rw [finprod_mem_eq_prod_of_subset (fun D => 1 + (W D).w x) (t := s) (fun D hD => by
      by_contra hn
      exact hD.2 (by simp only [h0 D hD.1 hn, add_zero])) hs,
    finsum_mem_eq_sum_of_subset (fun D => (W D).w x) (t := s) (fun D hD => by
      by_contra hn
      exact hD.2 (h0 D hD.1 hn)) hs]
  exact prod_one_add_eq s _ fun a ha b hb hne => hsp a (hs ha) b (hs hb) hne

/-- The product of the multipliers is locally bounded, with weak gradient `Σ ∇w_D`. -/
theorem chi_bdd (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP) :
    UpdResBdd (nlChi PG W) (fun x => ∑ᶠ D ∈ PG, Dw D x) := by
  have hsum : UpdResBdd (fun x => ∑ᶠ D ∈ PG, (W D).w x) (fun x => ∑ᶠ D ∈ PG, Dw D x) := by
    refine UpdResBdd.finsum_mem h.w_bdd fun K hK => ?_
    obtain ⟨s, hs, hfar⟩ := finite_far hG h.sub hK
    refine ⟨s, hs, (h.ae_supp hG).mono fun x hx hxK D hD hDs => ?_⟩
    have := hx D hD (hfar x hxK D hD hDs)
    exact ⟨this.1, this.2.1⟩
  have h1 := (UpdResBdd.const (d := d) 1).add hsum
  simp only [zero_add] at h1
  exact h1.congr_ae (EventuallyEq.symm (h.chi_ae hG))

end NlFamily

end IsotropicDrift.Construction

end

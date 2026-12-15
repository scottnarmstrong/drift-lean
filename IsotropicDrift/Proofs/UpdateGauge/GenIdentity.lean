/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.GenStep
import IsotropicDrift.Proofs.UpdateResidual.Residual
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The drift after one generation of corrections

`p.update`, Step 1 (Section 11). For the product-rule gradients, the drift of
`(χ ρ, χ h + ΣP_D)` for `b` is
`χ · drift(ρ, h; b) + Σ_D (𝓔_D - 1_D F_D)` a.e. (change of gauge, `l.gauge`(ii), with
`b_+ = b_- = b`, together with the identities `a^t ∇w_D - ∇·P_D = -1_D F_D + 𝓔_D`).
On a hole the corrections `𝓔_D` vanish and the holes are disjoint, so on `D₀` the sum is
`-F_{D₀}` if `D₀` is treated and `0` otherwise.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

namespace NlFamily

variable {p : ConstructionParams d} {n : ℕ} {st : State d} {c : Vec d → Mat d}
  {PG : Set (Hole d)} {W : Hole d → PatchOut d} {F : Hole d → Vec d → Vec d}
  {Dw : Hole d → Vec d → Vec d} {DP : Hole d → Fin d → Fin d → Vec d → Vec d}

/-- **The drift after one generation** (Section 11): for the product-rule gradients,
`drift(χρ, χh + ΣP) = χ drift(ρ, h) + Σ_D (𝓔_D - 1_D F_D)` a.e. -/
theorem drift_step (hG : UpdResGeom p n st) {a : Vec d → Mat d} {b : Vec d → Vec d}
    {Fp : FieldPair d} (h : NlFamily p st (gaugedCoeff a Fp.rho Fp.h) PG W F Dw DP) :
    ∀ᵐ x ∂volume,
      gaugedDrift a b (fun y => nlChi PG W y * Fp.rho y)
        (fun y => nlChi PG W y • Fp.drho y + Fp.rho y • ∑ᶠ D ∈ PG, Dw D y)
        (fun i j y => (∑ᶠ D ∈ PG, DP D i j y) + nlChi PG W y • Fp.dh i j y +
          Fp.h y i j • ∑ᶠ D ∈ PG, Dw D y) x =
      nlChi PG W x • gaugedDrift a b Fp.rho Fp.drho Fp.dh x +
        ∑ᶠ D ∈ PG, ((W D).E x - vecIndicator D.carrier (F D) x) := by
  classical
  have hcount := hG.countable_holes.mono h.sub
  filter_upwards [h.ae_supp hG, (ae_ball_iff hcount).mpr h.eqn,
    (ae_ball_iff hcount).mpr h.E_hole] with x hx heq hEh
  obtain ⟨s, hs, hfar⟩ := finite_far hG h.sub (isCompact_singleton (x := x))
  have h0 (D : Hole d) (hD : D ∈ PG) (hDs : D ∉ s) :=
    hx D hD (hfar x (mem_singleton x) D hD hDs)
  have hsum {M : Type} [AddCommMonoid M] (g : Hole d → M)
      (hg : ∀ D ∈ PG, D ∉ s → g D = 0) : (∑ᶠ D ∈ PG, g D) = ∑ D ∈ s, g D :=
    finsum_mem_eq_sum_of_subset g (fun D hD => by
      by_contra hn
      exact hD.2 (hg D hD.1 hn)) hs
  have hEz (D : Hole d) (hD : D ∈ PG) (hDs : D ∉ s) : (W D).E x = 0 := by
    refine (hEh D hD).resolve_left fun h' => ?_
    exact hfar x (mem_singleton x) D hD hDs
      (show vecEuclideanNorm (x - D.rootCenter) < 1.65 * D.rootRadius from h'.1).le
  have hIz (D : Hole d) (hD : D ∈ PG) (hDs : D ∉ s) :
      vecIndicator D.carrier (F D) x = 0 := by
    have hxD : x ∉ D.carrier := by
      intro hxc
      obtain ⟨_, _, hR, _, hsub, _⟩ := hG.hole D (h.sub hD)
      exact hfar x (mem_singleton x) D hD hDs
        ((show vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius from hsub hxc).le.trans
          (by linarith only [hR]))
    unfold vecIndicator
    simp only [hxD, ↓reduceIte]
  have hDw : (∑ᶠ D ∈ PG, Dw D x) = ∑ D ∈ s, Dw D x :=
    hsum _ fun D hD hDs => (h0 D hD hDs).2.1
  have hcol : colDiv (fun i j y => ∑ᶠ D ∈ PG, DP D i j y) x = ∑ D ∈ s, colDiv (DP D) x := by
    funext j
    have h' (i : Fin d) : (∑ᶠ D ∈ PG, DP D i j x) = ∑ D ∈ s, DP D i j x :=
      hsum _ fun D hD hDs => (h0 D hD hDs).2.2.2 i j
    simp only [colDiv, h', Finset.sum_apply]
    rw [Finset.sum_comm]
  have hup := gaugedDrift_update_at (x := x) (a := a) (b₀ := b) (b₁ := b) (F := Fp)
    (χ := nlChi PG W) (Dχ := fun y => ∑ᶠ D ∈ PG, Dw D y)
    (DJ := fun i j y => ∑ᶠ D ∈ PG, DP D i j y)
  rw [hup, sub_self, smul_zero, add_zero, hDw, hcol, updRes_matTVec_sum, ← Finset.sum_sub_distrib,
    hsum _ fun D hD hDs => by rw [hEz D hD hDs, hIz D hD hDs, sub_zero]]
  congr 1
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [heq D (hs hD)]
  abel

/-- On a hole `H₀` of the family, the sum of the errors and forcings is `-F_{H₀}`
(the errors vanish on holes, the other holes are disjoint from `H₀`). -/
theorem sum_on_hole_mem (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP)
    {H₀ : Hole d} (hH₀ : H₀ ∈ PG) :
    ∀ᵐ x ∂volume.restrict H₀.carrier,
      ∑ᶠ D ∈ PG, ((W D).E x - vecIndicator D.carrier (F D) x) = -(F H₀ x) := by
  classical
  have hcount := hG.countable_holes.mono h.sub
  refine (ae_restrict_iff' (hG.hole H₀ (h.sub hH₀)).1.measurableSet).mpr ?_
  filter_upwards [(ae_ball_iff hcount).mpr h.E_hole] with x hEh hx
  have hE0 (D : Hole d) (hD : D ∈ PG) : (W D).E x = 0 :=
    (hEh D hD).resolve_left fun h' => h'.2 (mem_iUnion₂.mpr ⟨H₀, h.sub hH₀, hx⟩)
  have hI (D : Hole d) (hD : D ∈ PG) (hne : D ≠ H₀) : vecIndicator D.carrier (F D) x = 0 := by
    have : x ∉ D.carrier := fun hxD =>
      Set.disjoint_left.mp (hG.disjoint D (h.sub hD) H₀ (h.sub hH₀) hne) hxD hx
    unfold vecIndicator
    simp only [this, ↓reduceIte]
  rw [finsum_mem_eq_sum_of_subset (fun D => (W D).E x - vecIndicator D.carrier (F D) x)
    (t := {H₀}) ?_ (by simpa using hH₀)]
  · rw [Finset.sum_singleton, hE0 H₀ hH₀]
    unfold vecIndicator
    simp only [hx, ↓reduceIte, zero_sub]
  · rintro D ⟨hD, hne⟩
    by_contra hn
    refine hne ?_
    show (W D).E x - vecIndicator D.carrier (F D) x = 0
    rw [hE0 D hD, hI D hD (by simpa using hn), sub_zero]

/-- On a hole outside the family the sum of the errors and forcings is zero. -/
theorem sum_on_hole_not_mem (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP)
    {H₀ : Hole d} (hH₀ : H₀ ∈ holes p st.labels) (hn : H₀ ∉ PG) :
    ∀ᵐ x ∂volume.restrict H₀.carrier,
      ∑ᶠ D ∈ PG, ((W D).E x - vecIndicator D.carrier (F D) x) = 0 := by
  have hcount := hG.countable_holes.mono h.sub
  refine (ae_restrict_iff' (hG.hole H₀ hH₀).1.measurableSet).mpr ?_
  filter_upwards [(ae_ball_iff hcount).mpr h.E_hole] with x hEh hx
  refine finsum_mem_eq_zero_of_forall_eq_zero fun D hD => ?_
  have hE0 : (W D).E x = 0 :=
    (hEh D hD).resolve_left fun h' => h'.2 (mem_iUnion₂.mpr ⟨H₀, hH₀, hx⟩)
  have hne : D ≠ H₀ := fun e => hn (e ▸ hD)
  have : x ∉ D.carrier := fun hxD =>
    Set.disjoint_left.mp (hG.disjoint D (h.sub hD) H₀ hH₀ hne) hxD hx
  unfold vecIndicator
  simp only [this, ↓reduceIte, hE0, sub_zero]

/-- Off the holes the sum of the errors and forcings is the sum of the errors. -/
theorem sum_off_holes (h : NlFamily p st c PG W F Dw DP) :
    ∀ x, x ∉ holeUnion p st → ∑ᶠ D ∈ PG, ((W D).E x - vecIndicator D.carrier (F D) x) =
      ∑ᶠ D ∈ PG, (W D).E x := by
  intro x hx
  refine finsum_mem_congr rfl fun D hD => ?_
  have : x ∉ D.carrier := fun hxD => hx (mem_iUnion₂.mpr ⟨D, h.sub hD, hxD⟩)
  unfold vecIndicator
  simp only [this, ↓reduceIte, sub_zero]

/-- On a hole `H₀` of the family the product of the multipliers is `1 + w_{H₀}`
(the other `w_D` vanish on `B_{1.8 r_{H₀}}(x_{H₀}) ⊇ H₀`; Section 11). -/
theorem chi_on_hole (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP)
    {H₀ : Hole d} (hH₀ : H₀ ∈ PG) :
    ∀ᵐ x ∂volume.restrict H₀.carrier, nlChi PG W x = 1 + (W H₀).w x := by
  classical
  have hcount := hG.countable_holes.mono h.sub
  refine (ae_restrict_iff' (hG.hole H₀ (h.sub hH₀)).1.measurableSet).mpr ?_
  filter_upwards [h.chi_ae hG, (ae_ball_iff hcount).mpr h.w_supp] with x hχ hw hx
  have hz (D : Hole d) (hD : D ∈ PG) (hne : D ≠ H₀) : (W D).w x = 0 := by
    refine hw D hD fun hxD => ?_
    obtain ⟨_, _, hR, _, hsub, _⟩ := hG.hole H₀ (h.sub hH₀)
    have hR' := (hG.hole D (h.sub hD)).2.2.1
    have h₁ : x ∈ eBall H₀.rootCenter (1.8 * H₀.rootRadius) :=
      eBall_mono_radius _ (by nlinarith only [hR]) (hsub hx)
    exact Set.disjoint_left.mp (h.disj H₀ hH₀ D hD (Ne.symm hne)) h₁
      (eBall_mono_radius _ (by nlinarith only [hR']) hxD)
  rw [hχ, finsum_mem_eq_sum_of_subset (fun D => (W D).w x) (t := {H₀}) ?_
    (by simpa using hH₀), Finset.sum_singleton]
  rintro D ⟨hD, hne⟩
  by_contra hn
  exact hne (hz D hD (by simpa using hn))

/-- At almost every point, the entries of the matrix sum are the sums of the entries. -/
theorem P_apply_ae (hG : UpdResGeom p n st) (h : NlFamily p st c PG W F Dw DP) :
    ∀ᵐ x ∂volume, ∀ i j, (∑ᶠ D ∈ PG, (W D).P x) i j = ∑ᶠ D ∈ PG, (W D).P x i j := by
  classical
  filter_upwards [h.ae_supp hG] with x hx i j
  obtain ⟨s, hs, hfar⟩ := finite_far hG h.sub (isCompact_singleton (x := x))
  have h0 (D : Hole d) (hD : D ∈ PG) (hDs : D ∉ s) : (W D).P x = 0 :=
    (hx D hD (hfar x (mem_singleton x) D hD hDs)).2.2.1
  rw [finsum_mem_eq_sum_of_subset (fun D => (W D).P x) (t := s) (fun D hD => by
      by_contra hn
      exact hD.2 (h0 D hD.1 hn)) hs,
    finsum_mem_eq_sum_of_subset (fun D => (W D).P x i j) (t := s) (fun D hD => by
      by_contra hn
      exact hD.2 (by change (W D).P x i j = 0; rw [h0 D hD.1 hn]; rfl)) hs,
    Matrix.sum_apply]

end NlFamily

end IsotropicDrift.Construction

end

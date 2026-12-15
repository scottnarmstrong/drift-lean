/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The filled field equals the minimizer on the unmarked part

The paper, Section 12: the filled field `Ẑ = (𝓛 Z₁, 𝓛* Z₂)` "equals `Z` on `D₀`,
which misses `H(9)`", because `𝓛` is the identity off `closure H(8)` and `𝓛*` the identity off `H(9)`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

theorem filled_eq_on_unmarked (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n I Q)
    (hpos : ∀ β ∈ I, 0 < β.radius) (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤)
    (hmeas : FillMeas L Ls I Q) {F : Set (Vec d)} (hF : MeasurableSet F)
    (hcl : closure (fillBalls I 9) ⊆ F) {p₀ q₀ : Vec d} {u v : H1Function Q}
    {φ ψ : H10Function Q} {g k : Vec d → Vec d} (hg : IsSolZero Q g)
    (hrel : ∀ᵐ x ∂volume.restrict Q, p₀ + φ.grad x = u.grad x + v.grad x)
    (hψ : ∀ᵐ x ∂volume.restrict Q, p₀ + ψ.grad x = L I Q (u + v).grad x)
    (hk : ∀ x, q₀ + k x = Ls I Q (fun y => q₀ + g y) x) :
    ∀ᵐ x ∂volume.restrict (Q \ F), p₀ + ψ.grad x = p₀ + φ.grad x ∧ q₀ + k x = q₀ + g x := by
  have hQF : MeasurableSet (Q \ F) := hQ.diff hF
  have hH9 : fillBalls I 9 ⊆ F := subset_closure.trans hcl
  have hH8 : closure (fillBalls I 8) ⊆ F :=
    (closure_fillBalls_eight_subset_nine hI.1 hpos).trans hH9
  have hY₁ : VecMemLp 2 Q (u + v).grad := (u + v).gradMemL2
  have hY₂ : VecMemLp 2 Q (fun y => q₀ + g y) := fun i => by
    have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin
    exact (memLp_const (q₀ i)).add (hg.1 i)
  obtain ⟨-, hb1, -⟩ := hspec hst n I Q hI
  have e1 : ∀ᵐ x ∂volume, x ∈ Q \ closure (fillBalls I 8) → L I Q (u + v).grad x = (u + v).grad x :=
    hb1 _ (fillDomL_of_two hd hfin hY₁)
  have e2 : ∀ᵐ x ∂volume.restrict (Q \ fillBalls I 9),
      Ls I Q (fun y => q₀ + g y) x = q₀ + g x :=
    fillLs_eq_off_nine hd hspec hst hI hpos hQ hfin hmeas hY₂
  have e2' : ∀ᵐ x ∂volume.restrict (Q \ F), Ls I Q (fun y => q₀ + g y) x = q₀ + g x :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right hH9) e2
  have hrest : volume.restrict (Q \ F) ≤ volume.restrict Q := Measure.restrict_mono sdiff_subset le_rfl
  have e1' := (ae_restrict_iff' hQF).mpr (by
    filter_upwards [e1] with x hx hxQF
    exact hx ⟨hxQF.1, fun h => hxQF.2 (hH8 h)⟩)
  filter_upwards [e1', e2', ae_mono hrest hrel, ae_mono hrest hψ] with x a b c e
  refine ⟨?_, ?_⟩
  · rw [e, a, c]
    simp [H1Function.add_grad]
  · rw [hk x, b]

end IsotropicDrift.Construction

end

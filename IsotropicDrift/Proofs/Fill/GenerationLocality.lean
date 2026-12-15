/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.GenerationAdjoint

/-!
# Locality of generation compositions

Discarding labels whose updates are zero on a set, and replacing
the retained steps by locally equivalent steps, leaves the
composition there unchanged in either generation order.
-/

public section

open Set Filter MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {S : Set (Vec d)}

private theorem fillGeneration_ae_restrict {E : Type*} [AddCommGroup E]
    (I J : Finset (Label d)) (hJI : J ⊆ I)
    (F G : Label d → (Vec d → E) → Vec d → E)
    (hOff : ∀ β ∈ I, β ∉ J → ∀ u, F β u =ᵐ[volumeOn S] u)
    (hIn : ∀ β ∈ J, ∀ {u v}, u =ᵐ[volumeOn S] v → F β u =ᵐ[volumeOn S] G β v)
    {u v : Vec d → E} (he : u =ᵐ[volumeOn S] v) (j : ℕ) :
    fillGeneration I F j u =ᵐ[volumeOn S] fillGeneration J G j v := by
  let I' := I.filter fun β => β.generation = j
  let J' := J.filter fun β => β.generation = j
  have h : J' ⊆ I' := Finset.filter_subset_filter _ hJI
  have hOff' : ∀ᵐ x ∂volumeOn S, ∀ β ∈ I', β ∉ J' → F β u x = u x := by
    apply I'.eventually_all.mpr
    intro β hβ
    have hn (hm : β ∉ J') : β ∉ J :=
      fun hk => hm (Finset.mem_filter.mpr ⟨hk, (Finset.mem_filter.mp hβ).2⟩)
    by_cases hmem : β ∈ J'
    · exact Eventually.of_forall fun _ hfx => (hfx hmem).elim
    · exact (hOff β (Finset.mem_filter.mp hβ).1 (hn hmem) u).mono fun _ e _ => e
  have hIn' : ∀ᵐ x ∂volumeOn S, ∀ β ∈ J', F β u x = G β v x :=
    J'.eventually_all.mpr fun β hβ => hIn β (Finset.mem_filter.mp hβ).1 he
  filter_upwards [hOff', hIn', he] with x ho hh hx
  change u x + ∑ β ∈ I', (F β u x - u x) = v x + ∑ β ∈ J', (G β v x - v x)
  have he' : (∑ β ∈ J', (F β u x - u x)) = ∑ β ∈ I', (F β u x - u x) :=
    Finset.sum_subset h fun β hb hnot => sub_eq_zero.mpr (ho β hb hnot)
  rw [← he', hx]
  exact congrArg (v x + ·) (Finset.sum_congr rfl fun β hβ => by rw [hh β hβ])

/-- Locality for the increasing-generation scalar or forward field fill. -/
theorem fillThrough_ae_restrict {E : Type*} [AddCommGroup E]
    (I J : Finset (Label d)) (hJI : J ⊆ I)
    (F G : Label d → (Vec d → E) → Vec d → E)
    (hOff : ∀ β ∈ I, β ∉ J → ∀ u, F β u =ᵐ[volumeOn S] u)
    (hIn : ∀ β ∈ J, ∀ {u v}, u =ᵐ[volumeOn S] v → F β u =ᵐ[volumeOn S] G β v)
    {u v : Vec d → E} (he : u =ᵐ[volumeOn S] v) (j : ℕ) :
    fillThrough I F j u =ᵐ[volumeOn S] fillThrough J G j v := by
  induction j with
  | zero => exact he
  | succ j ih =>
    exact fillGeneration_ae_restrict I J hJI F G hOff hIn ih j

/-- Locality for a reverse-generation adjoint fill. -/
theorem fillAdjointThrough_ae_restrict
    (I J : Finset (Label d)) (hJI : J ⊆ I)
    (F G : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (hOff : ∀ β ∈ I, β ∉ J → ∀ u, F β u =ᵐ[volumeOn S] u)
    (hIn : ∀ β ∈ J, ∀ {u v}, u =ᵐ[volumeOn S] v → F β u =ᵐ[volumeOn S] G β v)
    {u v : Vec d → Vec d} (he : u =ᵐ[volumeOn S] v) (j : ℕ) :
    fillAdjointThrough I F j u =ᵐ[volumeOn S] fillAdjointThrough J G j v := by
  induction j generalizing u v with
  | zero => exact he
  | succ j ih =>
    exact ih (fillGeneration_ae_restrict I J hJI F G hOff hIn he j)

end IsotropicDrift.Construction

end

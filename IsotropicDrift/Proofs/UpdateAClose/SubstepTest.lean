/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAClose.CellMass

/-!
# The substep test is determined by its inputs on the cells it weighs (Section 11)

Deterministic form of the locality of `𝒯^sub_{n,ν}(z)`: the test is the statement that some
family of cell masses `(Y_W)_W` satisfies `|Σ_W a_W · Y_W| ≤ …` for every weight family `a`. The
weights `a` do not depend on the realization, and a cell `W` with `a_W = 0` for all `a` is not
read. So two data sets whose inputs agree on the cells carrying a nonzero weight, and for which
cell masses exist (Section 11), give the same test.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateAClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- **The substep test follows the inputs of the cells with a nonzero weight** (one direction). -/
theorem aclose_substepTest_of_congr (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ)
    {Pm Pm' : Set (Vec d)} {st st' : State d} {ω ω' : Realization d} {f f' : Vec d → Vec d}
    (z : Fin d → ℤ) (hH : 0 < p.rShifted (n + 1))
    (hex' : ∀ k, ∃ Y, IsCellMass p kit n ν Pm' st' ω' f' (cellCenter p n z k) Y)
    (hcell : ∀ a : (Fin d → ℤ) → Vec d, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
      ∀ k, a k ≠ 0 →
        cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩ Pm =
            cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩ Pm' ∧
          f =ᵐ[volume.restrict (eBall (cellCenter p n z k) (3 * substepScale p n ν))] f' ∧
          f =ᵐ[volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))] f' ∧
          st.coeff ω =ᵐ[volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))]
            st'.coeff ω' ∧
          ∀ j : Fin d,
            freeFill kit st.labels (cellCenter p n z k) (2 * p.rShifted (n + 1)) (fun y => y j) =
              freeFill kit st'.labels (cellCenter p n z k) (2 * p.rShifted (n + 1))
                (fun y => y j)) :
    substepTest p kit n ν Pm st ω f z → substepTest p kit n ν Pm' st' ω' f' z := by
  classical
  rintro ⟨Y, hY, hw⟩
  choose Y₀ hY₀ using hex'
  let rel : (Fin d → ℤ) → Prop := fun k =>
    ∃ a : (Fin d → ℤ) → Vec d, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) ∧ a k ≠ 0
  let Y' : (Fin d → ℤ) → Vec d := fun k => if rel k then Y k else Y₀ k
  have hYrel : ∀ k, rel k → Y' k = Y k := fun k hk => by simp [Y', hk]
  have hY' : ∀ k, IsCellMass p kit n ν Pm' st' ω' f' (cellCenter p n z k) (Y' k) := by
    intro k
    by_cases hk : rel k
    · rw [hYrel k hk]
      obtain ⟨a, ha, hak⟩ := hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcell a ha k hak
      exact (aclose_isCellMass_congr p kit hπ hkit n ν _ hH h1 h2 h3 h4 h5 _).mp (hY k)
    · have h0 : Y' k = Y₀ k := by simp [Y', hk]
      rw [h0]
      exact hY₀ k
  refine ⟨Y', hY', fun a ha => ?_⟩
  have hsum : ∑ᶠ k, vecDot (a k) (Y' k) = ∑ᶠ k, vecDot (a k) (Y k) := by
    refine finsum_congr fun k => ?_
    by_cases hk : a k = 0
    · simp [hk, vecDot]
    · rw [hYrel k ⟨a, ha, hk⟩]
  rw [hsum]
  exact hw a ha


/-- Cell masses exist as soon as the cell solutions do (Section 11). -/
theorem aclose_exists_isCellMass (p : ConstructionParams d) (kit : Kit d) (n ν : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (f : Vec d → Vec d) (xW : Vec d)
    (hsol : ∀ j : Fin d, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsCellSolution p kit n st ω xW j u Du) :
    ∃ Y, IsCellMass p kit n ν Pm st ω f xW Y := by
  classical
  by_cases ht : (Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ∧
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν))
  · choose u Du hu using hsol
    refine ⟨fun j => ∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) *
      vecDot (Du j x) (f x), fun h => absurd ht h, fun _ j => ⟨u j, Du j, hu j, rfl⟩⟩
  · exact ⟨0, fun _ => rfl, fun h => absurd h ht⟩

/-- **The substep test is determined by the inputs on the cells it weighs** (Section 11). -/
theorem aclose_substepTest_congr (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ)
    {Pm Pm' : Set (Vec d)} {st st' : State d} {ω ω' : Realization d} {f f' : Vec d → Vec d}
    (z : Fin d → ℤ) (hH : 0 < p.rShifted (n + 1))
    (hex : ∀ k, ∃ Y, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) Y)
    (hex' : ∀ k, ∃ Y, IsCellMass p kit n ν Pm' st' ω' f' (cellCenter p n z k) Y)
    (hcell : ∀ a : (Fin d → ℤ) → Vec d, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
      ∀ k, a k ≠ 0 →
        cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩ Pm =
            cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ∩ Pm' ∧
          f =ᵐ[volume.restrict (eBall (cellCenter p n z k) (3 * substepScale p n ν))] f' ∧
          f =ᵐ[volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))] f' ∧
          st.coeff ω =ᵐ[volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))]
            st'.coeff ω' ∧
          ∀ j : Fin d,
            freeFill kit st.labels (cellCenter p n z k) (2 * p.rShifted (n + 1)) (fun y => y j) =
              freeFill kit st'.labels (cellCenter p n z k) (2 * p.rShifted (n + 1))
                (fun y => y j)) :
    substepTest p kit n ν Pm st ω f z ↔ substepTest p kit n ν Pm' st' ω' f' z := by
  refine ⟨aclose_substepTest_of_congr p kit hπ hkit n ν z hH hex' hcell,
    aclose_substepTest_of_congr p kit hπ hkit n ν z hH hex fun a ha k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcell a ha k hk
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).symm⟩

end IsotropicDrift.UpdateAClose

end

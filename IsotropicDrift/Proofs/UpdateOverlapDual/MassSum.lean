/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateConcentration.CellHoeffding
public import IsotropicDrift.Proofs.UpdateWeights.Counting

/-!
# The mass of the cells selected by the two centres

Section 11 "by `e.upd.mass`": the cells selected by `z'` or `z₀` (`2W ⊆ B_{6S-4H}`)
lie in a finite set `T` of cells whose centres are within `8.5 S` (sup-distance) of `z₀`, and
`Σ_{k∈T} Σ_j |Y_{k,j}| ≤ C (17 S + s)^d d_ν / s`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE

variable {d : ℕ}

open Classical in
/-- **The mass of the selected cells** (`e.upd.mass`, Section 11, for the two selectors). -/
theorem selected_cells_mass (hd : 3 ≤ d) (κ : KitConstants d) {CE : ℝ} (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (kit : Kit d), kit.partition = κ.partition →
      ∀ (n ν : ℕ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (f : Vec d → Vec d),
        (∀ᵐ x, x ∉ Vext p st.labels → f x = 0) →
        2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν →
      ∀ (z z₀ z' : Fin d → ℤ),
        vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * substepScale p n (ν + 1) →
        (∀ k : Fin d → ℤ, Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
          ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
            IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
            eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p st.labels) Du x)) 2
              (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
            ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ Y : (Fin d → ℤ) → Vec d,
        (∀ k, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k)) →
        ∃ T : Finset (Fin d → ℤ),
          (∀ k, inSelector p n ν (latticePoint z') (cellCenter p n z k) ∨
            inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → k ∈ T) ∧
          ∑ k ∈ T, ∑ j, |Y k j| ≤
            C * (17 * substepScale p n (ν + 1) + substepScale p n ν) ^ d * substepD p n ν /
              substepScale p n ν := by
  obtain ⟨C, hC, hmass⟩ := UpdateConcentration.cell_mass_sum (by omega : 0 < d)
    κ.partition_spec hCE
  refine ⟨C, hC, fun p kit hkit n ν Pm st ω f hfV hscale z z₀ z' hz henergy Y hY => ?_⟩
  obtain ⟨s', hs', -⟩ := cells_in_box p n ν z (latticePoint z')
  obtain ⟨s₀, hs₀, -⟩ := cells_in_box p n ν z (latticePoint z₀)
  set S := substepScale p n (ν + 1) with hS
  have hS0 : 0 ≤ S := (weights_substepScale_pos p n (ν + 1)).le
  set T := (s' ∪ s₀).filter (fun k => inSelector p n ν (latticePoint z') (cellCenter p n z k) ∨
    inSelector p n ν (latticePoint z₀) (cellCenter p n z k)) with hT
  have hTmem : ∀ k, inSelector p n ν (latticePoint z') (cellCenter p n z k) ∨
      inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → k ∈ T := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨?_, hk⟩
    rcases hk with hk | hk
    · exact Finset.mem_union_left _ (Finset.mem_coe.mp (hs' hk))
    · exact Finset.mem_union_right _ (Finset.mem_coe.mp (hs₀ hk))
  refine ⟨T, hTmem, ?_⟩
  have hbox : ∀ k ∈ T, ∀ i, |cellCenter p n z k i - latticePoint z₀ i| ≤ 17 * S / 2 := by
    intro k hk i
    have hz1 : |latticePoint z' i - latticePoint z₀ i| ≤ 2.1 * S := by
      refine (abs_apply_le_vecEuclideanNorm (latticePoint z' - latticePoint z₀) i).trans hz
    have hcc : ∀ c : Vec d, inSelector p n ν c (cellCenter p n z k) →
        |cellCenter p n z k i - c i| < 6 * S := by
      intro c hc
      have h := selected_cell_near p hc i
      have e : cellCenter p n z k i - c i = p.rShifted (n + 1) * k i - (c i - z i) := by
        simp [cellCenter, latticePoint]; ring
      rw [e]; exact h
    rcases (Finset.mem_filter.mp hk).2 with hk' | hk'
    · have h1 := hcc _ hk'
      have h2 : cellCenter p n z k i - latticePoint z₀ i =
          (cellCenter p n z k i - latticePoint z' i) + (latticePoint z' i - latticePoint z₀ i) := by ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      linarith only [h1, hz1, hS0]
    · have h1 := hcc _ hk'
      linarith only [h1, hS0]
  exact hmass p kit hkit n ν Pm st ω f hfV hscale z T (latticePoint z₀) (17 * S)
    (by positivity) (fun k hk i => hbox k hk i) (fun k _ => henergy k) Y (fun k _ => hY k)

end IsotropicDrift.UpdateOverlapDual

end

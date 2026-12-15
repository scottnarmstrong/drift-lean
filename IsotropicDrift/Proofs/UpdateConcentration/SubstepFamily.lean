/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateConcentration.CellHoeffding
public import IsotropicDrift.Proofs.UpdateConcentration.SubstepTail

/-!
# The probability of the substep tests for the cell masses (Section 11)

`substep_family_tail` combines `e.upd.hoeff` for the cell masses with the numeric step: for at
most `T^{3d}` weight families, each with weights bounded by `C_a S^{1-d}` on cells within
`ρ S` of a point, the probability that one of the substep tests fails is at most
`exp(-c₁ r^{1.9 δ₁})`. The energy bound `e.upd.energy`, the symmetry (i), the range statement
(iii), the weight bounds and the count of the families are hypotheses.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

open IsotropicDrift.Construction

universe u v

variable {d : ℕ}

/-- **The substep tests fail with small probability** (Section 11), for the cell masses `Y ω k` of
random data and finitely many weight families `weight w` supported on `support w`. -/
theorem substep_family_tail (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π) {CE C₁ Ca ρ : ℝ} (hCE : 0 ≤ CE)
    (hC₁ : 0 ≤ C₁) (hCa : 0 < Ca) (hρ : 0 ≤ ρ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ mbar : ℕ, ∀ (p : ConstructionParams d) (kit : Kit d),
      kit.partition = π → p.K = K → p.α = α → mbar ≤ p.S.mBase →
      ∀ (n ν : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
        (lam η αenv : ℝ), ScaleDecomposition P lam η αenv a bs →
      ∀ (Pm : Ω → Set (PDE.Vec d)) (st : Ω → State d) (env : Ω → Realization d)
        (f : Ω → PDE.Vec d → PDE.Vec d),
        (∀ ω, ∀ᵐ x, x ∉ Vext p (st ω).labels → f ω x = 0) →
      ∀ (z : Fin d → ℤ) (cells : Finset (Fin d → ℤ)),
        (∀ ω, ∀ k ∈ cells,
          Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Pm ω) →
          ∀ (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
            IsCellSolution p kit n (st ω) (env ω) (cellCenter p n z k) j u Du →
            eLpNorm (fun x => PDE.vecEuclideanNorm
                (vecIndicator (Vext p (st ω).labels) Du x)) 2
              (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
            ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ Y : Ω → (Fin d → ℤ) → PDE.Vec d,
        (∀ ω, ∀ k ∈ cells, IsCellMass p kit n ν (Pm ω) (st ω) (env ω) (f ω)
          (cellCenter p n z k) (Y ω k)) →
        (∀ k ∈ cells, Measurable[fieldSigma a bs (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] (fun ω => Y ω k)) →
        (∀ k ∈ cells, IdentDistrib (fun ω => Y ω k) (fun ω => -Y ω k) P P) →
      ∀ {ι : Type v} (F : Finset ι), (F.card : ℝ) ≤ p.S.r (n + 1) ^ (3 * d) →
      ∀ (support : ι → Finset (Fin d → ℤ)) (center : ι → PDE.Vec d)
        (weight : ι → (Fin d → ℤ) → PDE.Vec d),
        (∀ w ∈ F, support w ⊆ cells) →
        (∀ w ∈ F, ∀ k ∈ support w, ∀ i,
          |cellCenter p n z k i - center w i| ≤ ρ * substepScale p n (ν + 1)) →
        (∀ w ∈ F, ∀ k ∈ support w, ‖weight w k‖ ≤
          Ca * substepScale p n (ν + 1) / substepScale p n (ν + 1) ^ d) →
        P (⋃ w ∈ F, {ω | p.S.r n ^ (0.99 * p.K.delta1 p.α) *
              substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν <
            |∑ k ∈ support w, PDE.vecDot (weight w k) (Y ω k)|}) ≤
          ENNReal.ofReal (Real.exp (-(c₁ * p.S.r n ^ (1.9 * p.K.delta1 p.α)))) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨c, hc, Hhoeff⟩ := cell_hoeffding.{u} hd0 hπ hCE
  have hCden : 0 < (2 * ρ + 2) ^ d * Ca ^ 2 :=
    mul_pos (pow_pos (by linarith only [hρ]) d) (pow_pos hCa 2)
  obtain ⟨c₁, hc₁, M, Htail⟩ :=
    substep_union_tail.{u, v} hd K hα hc hCden hC₁
  obtain ⟨N, Hcell⟩ := eventually_cell_scale K hα
  obtain ⟨Q, Hrange⟩ := eventually_updateRange_le K hd hα hC₁
  refine ⟨c₁, hc₁, max M (max N Q), ?_⟩
  intro p kit hkit hK hpα hS n ν Ω _ P _ a bs lam η αenv hA3 Pm st env f hfV z cells
    henergy Y hY hrange hsymm ι F hF support center weight hsupp hnear hweight
  have hMS : M ≤ p.S.mBase := (le_max_left _ _).trans hS
  have hrest := (le_max_right _ _).trans hS
  have hscale := Hcell p hK hpα ((le_max_left _ _).trans hrest) n ν
  have hDS := Hrange p hK hpα ((le_max_right _ _).trans hrest) n ν
  let D := updateRange p C₁ n ν
  let s := substepScale p n ν
  let S := substepScale p n (ν + 1)
  let x := fun k => cellCenter p n z k
  have hsD : s ≤ D := substepScale_le_updateRange p C₁ n ν
  have hs : 0 < s := substepScale_pos p n ν
  have hS0 : 0 < S := substepScale_pos p n (ν + 1)
  have hD : 0 < D := hs.trans_le hsD
  let den := fun w => (D ^ d * substepD p n ν / s) ^ 2 *
    ∑ _Q ∈ (support w).image (fun k => tileIndex (0 : PDE.Vec d) D (x k)),
      (Ca * S / S ^ d) ^ 2
  refine Htail p hK hpα hMS n ν P F hF
    (fun w ω => ∑ k ∈ support w, PDE.vecDot (weight w k) (Y ω k)) den (fun w hw => ?_)
  rcases (support w).eq_empty_or_nonempty with h0 | hne
  · exact Or.inl fun ω => by rw [h0, sum_empty]
  refine Or.inr ⟨?_, ?_, ?_⟩
  · refine mul_pos (pow_pos (div_pos (mul_pos (pow_pos hD d) (substepD_pos p n ν)) hs) 2) ?_
    exact sum_pos (fun _ _ => pow_pos (div_pos (mul_pos hCa hS0) (pow_pos hS0 d)) 2)
      (hne.image _)
  · exact weight_denominator_le hD hs hDS hρ 0 (center w) (support w) x (hnear w hw)
  · have hu : 0 ≤ p.S.r n ^ (0.99 * p.K.delta1 p.α) *
        substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (radius_pos p n).le _)
        (Real.rpow_nonneg (substepRatio_pos p n ν).le _)) (substepD_pos p n ν).le
    exact Hhoeff p kit hkit n ν P a bs lam η αenv hA3 Pm st env f hfV hscale D hsD
      (three_pow_lt_updateRange p C₁ n ν) z (support w)
      (fun ω k hk => henergy ω k (hsupp w hw hk)) Y
      (fun ω k hk => hY ω k (hsupp w hw hk))
      (fun k hk => hrange k (hsupp w hw hk))
      (fun k hk => hsymm k (hsupp w hw hk)) 0 (weight w)
      (fun _ => Ca * S / S ^ d) (hweight w hw) _ hu

end IsotropicDrift.UpdateConcentration

end

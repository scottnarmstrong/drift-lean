/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.SubstepFamilyAE
public import IsotropicDrift.Proofs.UpdateD.WeightNear

/-!
# The substep test fails with probability at most `exp(-c₁ r^{1.9δ₁})` (Section 11)

For the cell masses `Y_W` of the random data, the event that the substep test
`𝒯^sub_{n,ν}(z)` fails is contained, up to a null set, in the union over the (at most `T^{3d}`)
weight families of the events `|Σ_W a_W · Y_W| > r^{0.99δ₁} l^{-1/2} d_ν`. The union bound and
`e.upd.hoeff` (`substep_family_tail_ae`) bound its probability.
-/

public section

open MeasureTheory ProbabilityTheory Finset PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

private theorem norm_le_vecEuclideanNorm (v : Vec d) : ‖v‖ ≤ vecEuclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg v)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_apply_le_vecEuclideanNorm v i

private theorem finsum_vecDot_eq_sum {a Y : (Fin d → ℤ) → Vec d} (s : Finset (Fin d → ℤ))
    (hs : ∀ k, a k ≠ 0 → k ∈ s) :
    ∑ᶠ k, vecDot (a k) (Y k) = ∑ k ∈ s, vecDot (a k) (Y k) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Function.mem_support] at hk
  refine mem_coe.mpr (hs k fun h0 => hk ?_)
  simp [h0, vecDot]

/-- **The substep tests fail with small probability** (Section 11), for cell masses `Y` of the random
data that are measurable in their windows (Section 11, (iii)) and symmetric in law (Section 11,
(i)). The weight families are those of `IsGreenWeight` and `IsCurrentWeight`; their count, support
and bound are hypotheses (`weightFamilies_card_le_pow`, `weight_support_card`,
`update_weights_bound`). -/
theorem substep_fail_tail (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    {π : Vec d → ℝ} (hπ : PartitionSpec π) {CE C₁ Ca : ℝ} (hCE : 0 ≤ CE) (hC₁ : 0 ≤ C₁)
    (hCa : 0 < Ca) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ mbar : ℕ, ∀ (p : ConstructionParams d) (kit : Kit d),
      kit.partition = π → MollifierSpec kit.mollifier → p.K = K → p.α = α →
      mbar ≤ p.S.mBase → ∀ (n ν : ℕ),
      10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1) →
      ∀ (z : Fin d → ℤ),
      {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}.Finite →
      (({a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}.ncard : ℕ) : ℝ) ≤
        p.S.r (n + 1) ^ (3 * d) →
      (∀ a, (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
        {k | a k ≠ 0}.Finite ∧ ∀ k, vecEuclideanNorm (a k) ≤
          Ca * substepScale p n (ν + 1) / substepScale p n (ν + 1) ^ d) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (lam η αenv : ℝ),
        ScaleDecomposition P lam η αenv a bs →
      ∀ (Pm : Ω → Set (Vec d)) (st : Ω → State d) (env : Ω → Realization d)
        (f : Ω → Vec d → Vec d),
        (∀ᵐ ω ∂P, ∀ᵐ x, x ∉ Vext p (st ω).labels → f ω x = 0) →
        (∀ᵐ ω ∂P, ∀ k : Fin d → ℤ,
          Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Pm ω) →
          ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
            IsCellSolution p kit n (st ω) (env ω) (cellCenter p n z k) j u Du →
            eLpNorm (fun x => vecEuclideanNorm (vecIndicator (Vext p (st ω).labels) Du x)) 2
              (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
            ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ Y : Ω → (Fin d → ℤ) → Vec d,
        (∀ᵐ ω ∂P, ∀ k, IsCellMass p kit n ν (Pm ω) (st ω) (env ω) (f ω)
          (cellCenter p n z k) (Y ω k)) →
        (∀ k, Measurable[fieldSigma a bs (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] (fun ω => Y ω k)) →
        (∀ k, IdentDistrib (fun ω => Y ω k) (fun ω => -Y ω k) P P) →
        P {ω | ¬ substepTest p kit n ν (Pm ω) (st ω) (env ω) (f ω) z} ≤
          ENNReal.ofReal (Real.exp (-(c₁ * p.S.r n ^ (1.9 * p.K.delta1 p.α)))) := by
  classical
  obtain ⟨c₁, hc₁, mbar, Htail⟩ :=
    substep_family_tail_ae.{0, 0} hd K hα hπ hCE hC₁ hCa (ρ := 9) (by norm_num)
  refine ⟨c₁, hc₁, mbar, ?_⟩
  intro p kit hkit hΦ hK hpα hmb n ν hSH z hfin hcard hfam Ω _ P _ a bs lam η αenv hA3 Pm st env f
    hf henergy Y hY hrange hsymm
  let fam : Set ((Fin d → ℤ) → Vec d) :=
    {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}
  let F : Finset ((Fin d → ℤ) → Vec d) := hfin.toFinset
  let supp : ((Fin d → ℤ) → Vec d) → Finset (Fin d → ℤ) := fun w =>
    if h : {k | w k ≠ 0}.Finite then h.toFinset else ∅
  have hsuppmem : ∀ w ∈ F, ∀ k, w k ≠ 0 → k ∈ supp w := by
    intro w hw k hk
    have hwf : w ∈ fam := hfin.mem_toFinset.mp hw
    have h := (hfam w hwf).1
    simp only [supp, h, dite_true, Set.Finite.mem_toFinset]
    exact hk
  have hsuppne : ∀ w ∈ F, ∀ k ∈ supp w, w k ≠ 0 := by
    intro w hw k hk
    have hwf : w ∈ fam := hfin.mem_toFinset.mp hw
    have h := (hfam w hwf).1
    simp only [supp, h, dite_true, Set.Finite.mem_toFinset] at hk
    exact hk
  let cells : Finset (Fin d → ℤ) := F.biUnion supp
  let center : ((Fin d → ℤ) → Vec d) → Vec d := fun w =>
    if h : (IsGreenWeight p n ν z w ∨ IsCurrentWeight p kit n ν z w) then
      Classical.choose (weight_support_near kit hΦ hd p n ν z hSH h) else 0
  have hcenter : ∀ w ∈ F, ∀ k, w k ≠ 0 → ∀ i,
      |cellCenter p n z k i - center w i| ≤ 9 * substepScale p n (ν + 1) := by
    intro w hw
    have hwf : w ∈ fam := hfin.mem_toFinset.mp hw
    have hwf' : IsGreenWeight p n ν z w ∨ IsCurrentWeight p kit n ν z w := hwf
    have := Classical.choose_spec (weight_support_near kit hΦ hd p n ν z hSH hwf')
    simp only [center, hwf', dite_true]
    exact this
  have hFcard : (F.card : ℝ) ≤ p.S.r (n + 1) ^ (3 * d) := by
    have h : F.card = fam.ncard := (Set.ncard_eq_toFinset_card fam hfin).symm
    rw [h]
    exact hcard
  have key := Htail p kit hkit hK hpα hmb n ν P a bs lam η αenv hA3 Pm st env f hf z cells
    (henergy.mono fun ω h k _ => h k) Y (hY.mono fun ω h k _ => h k)
    (fun k _ => hrange k) (fun k _ => hsymm k) F hFcard supp center id
    (fun w hw => Finset.subset_biUnion_of_mem supp hw) ?_ ?_
  · refine le_trans (measure_mono_ae ?_) key
    filter_upwards [hY] with ω hYω hnot
    by_contra hmem
    refine hnot ⟨Y ω, hYω, fun w hw => ?_⟩
    have hwF : w ∈ F := hfin.mem_toFinset.mpr hw
    have hle : ¬ (p.S.r n ^ (0.99 * p.K.delta1 p.α) *
        substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν <
          |∑ k ∈ supp w, vecDot (id w k) (Y ω k)|) := by
      intro hlt
      exact hmem (Set.mem_iUnion₂.mpr ⟨w, hwF, hlt⟩)
    rw [finsum_vecDot_eq_sum (supp w) (hsuppmem w hwF)]
    exact not_lt.mp hle
  · intro w hw k hk i
    exact hcenter w hw k (hsuppne w hw k hk) i
  · intro w hw k hk
    have hwf : w ∈ fam := hfin.mem_toFinset.mp hw
    exact (norm_le_vecEuclideanNorm _).trans ((hfam w hwf).2 k)

end IsotropicDrift.UpdateD

end

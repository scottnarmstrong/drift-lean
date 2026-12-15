/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The formula for the difference of two currents (Section 11)

On `B_{1.1S}(z₀)`, `𝒥𝐪_{z''} - 𝒥𝐪_{z₀} = Π (𝐪_{z''} - 𝐪_{z₀}) - Σ_i (𝐰_{z''i} - 𝐰_{z₀i})`, the
sum over the components `i ∈ I_{z''} ∩ I_{z₀}` whose `A_i⁺` meets the ball: a component whose `A_i⁺`
meets `B_{1.1S}(z₀)` lies in both index sets, and the other lifts vanish on the ball.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The annulus margin for a second centre (Section 11): if `|z'' - z₀| ≤ 2.1 S` and `A_i⁺`
meets `B_{1.1S}(z₀)`, then `i ∈ I_{z''}`. -/
theorem newres_mem_annIndex_of_meets_near (p : ConstructionParams d) (st : State d) {S : ℝ}
    (hS : 0 < S) {z₀ z'' : Fin d → ℤ} (hz : vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤
      2.1 * S) {i : Label d} (hi : i ∈ oldRoots p st) (hsmall : i.radius ≤ S / 1000)
    (hmeets : (clearAplus i.center i.radius ∩ eBall (latticePoint z₀) (1.1 * S)).Nonempty) :
    i ∈ annIndex p st S z'' := by
  obtain ⟨y, hyI, hyz⟩ := hmeets
  refine ⟨hi, ?_⟩
  intro x hx
  have hclosed : IsClosed (closedEBall i.center (1.62 * i.radius)) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hxI : vecEuclideanNorm (x - i.center) ≤ 1.62 * i.radius :=
    show x ∈ closedEBall i.center (1.62 * i.radius) from
      closure_minimal (fun w hw =>
        (show vecEuclideanNorm (w - i.center) < 1.62 * i.radius from hw).le) hclosed hx
  have hyI' : vecEuclideanNorm (y - i.center) < 1.62 * i.radius := hyI.2
  have hyz' : vecEuclideanNorm (y - latticePoint z₀) < 1.1 * S := hyz
  have h₁ := euclidean_dist_triangle x i.center (latticePoint z'')
  have h₂ := euclidean_dist_triangle i.center y (latticePoint z'')
  have h₃ := euclidean_dist_triangle y (latticePoint z₀) (latticePoint z'')
  rw [vecEuclideanNorm_sub_comm i.center y] at h₂
  rw [vecEuclideanNorm_sub_comm (latticePoint z₀) (latticePoint z'')] at h₃
  change vecEuclideanNorm (x - latticePoint z'') < 4 * S
  linarith only [h₁, h₂, h₃, hxI, hyI', hyz', hz, hsmall, hS]

/-- **The difference of two currents on `B_{1.1S}(z₀)`** (Section 11). -/
theorem newres_jQ_sub_ae (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ)
    (z₀ z'' : Fin d → ℤ) (hS : 0 < substepScale p n (ν + 1))
    (hz : vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * substepScale p n (ν + 1))
    (hsmall : ∀ i ∈ oldRoots p st, i.radius ≤ substepScale p n (ν + 1) / 1000)
    (hfin : ∀ z : Fin d → ℤ, (annIndex p st (substepScale p n (ν + 1)) z).Finite)
    (hsupp : ∀ z : Fin d → ℤ, (z = z₀ ∨ z = z'') →
      ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z, ∀ᵐ x ∂volume, x ∉ clearAplus i.center i.radius →
        liftZI p kit dat n σ Pm st ω ν z i x = 0) :
    ∃ t : Finset (Label d),
      (∀ i ∈ t, i ∈ annIndex p st (substepScale p n (ν + 1)) z₀ ∧
        i ∈ annIndex p st (substepScale p n (ν + 1)) z'' ∧
        (clearAplus i.center i.radius ∩
          eBall (latticePoint z₀) (1.1 * substepScale p n (ν + 1))).Nonempty) ∧
      ∀ᵐ x ∂volume.restrict (eBall (latticePoint z₀) (1.1 * substepScale p n (ν + 1))),
        jQ p kit dat n σ Pm st ω ν z'' x - jQ p kit dat n σ Pm st ω ν z₀ x =
          piAnn p st x • (trialQ p dat n σ Pm st ω ν z'' x - trialQ p dat n σ Pm st ω ν z₀ x) -
            ∑ i ∈ t, (liftZI p kit dat n σ Pm st ω ν z'' i x -
              liftZI p kit dat n σ Pm st ω ν z₀ i x) := by
  classical
  set S := substepScale p n (ν + 1) with hSdef
  set B := eBall (latticePoint z₀) (1.1 * S) with hBdef
  let t : Finset (Label d) := ((hfin z₀).toFinset ∩ (hfin z'').toFinset).filter
    (fun i => (clearAplus i.center i.radius ∩ B).Nonempty)
  have hmeets : ∀ z, (z = z₀ ∨ z = z'') → ∀ i ∈ annIndex p st S z,
      (clearAplus i.center i.radius ∩ B).Nonempty → i ∈ t := by
    intro z hz' i hi hne
    have h₀ : i ∈ annIndex p st S z₀ :=
      mem_annIndex_of_clearAplus_meets p st hS z₀ hi.1 (hsmall i hi.1) hne
    have h₁ : i ∈ annIndex p st S z'' :=
      newres_mem_annIndex_of_meets_near p st hS hz hi.1 (hsmall i hi.1) hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
      ⟨(hfin z₀).mem_toFinset.mpr h₀, (hfin z'').mem_toFinset.mpr h₁⟩, hne⟩
  have htmem : ∀ i ∈ t, i ∈ annIndex p st S z₀ ∧ i ∈ annIndex p st S z'' ∧
      (clearAplus i.center i.radius ∩ B).Nonempty := by
    intro i hi
    obtain ⟨hi1, hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨h0, h1⟩ := Finset.mem_inter.mp hi1
    exact ⟨(hfin z₀).mem_toFinset.mp h0, (hfin z'').mem_toFinset.mp h1, hne⟩
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  -- the sum over `I_z` equals the sum over `t` on `B`
  have key : ∀ z, (z = z₀ ∨ z = z'') → ∀ᵐ x ∂volume.restrict B,
      ∑ᶠ i ∈ annIndex p st S z, liftZI p kit dat n σ Pm st ω ν z i x =
        ∑ i ∈ t, liftZI p kit dat n σ Pm st ω ν z i x := by
    intro z hz'
    have hall : ∀ᵐ x ∂volume, ∀ i ∈ (hfin z).toFinset, x ∉ clearAplus i.center i.radius →
        liftZI p kit dat n σ Pm st ω ν z i x = 0 :=
      (Filter.eventually_all_finset _).mpr fun i hi => hsupp z hz' i ((hfin z).mem_toFinset.mp hi)
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hBm]
      with x hx hxB
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin z)]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      obtain ⟨h0, h1, -⟩ := htmem i hi
      rcases hz' with rfl | rfl
      · exact (hfin _).mem_toFinset.mpr h0
      · exact (hfin _).mem_toFinset.mpr h1
    · intro i hi hit
      refine hx i hi fun hxA => hit (hmeets z hz' i ((hfin z).mem_toFinset.mp hi) ⟨x, hxA, hxB⟩)
  refine ⟨t, htmem, ?_⟩
  filter_upwards [key z₀ (Or.inl rfl), key z'' (Or.inr rfl)] with x h0 h1
  unfold jQ
  rw [h0, h1, smul_sub, Finset.sum_sub_distrib]
  abel

end IsotropicDrift.Construction

end

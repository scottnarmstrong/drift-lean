/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarFill
public import IsotropicDrift.Proofs.Fill.CutoffCovariance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Covariance of both scalar fills

Annular averages are invariant under the volume-preserving action.
The generation sums transport by the label embedding, and a cut
decision is preserved because the update ball and window are moved
by the same homeomorphism.
-/

public section

open Set Filter MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

/-- The label embedding used to transport a finite list. -/
@[expose] def fillLabelEmbedding (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    Label d ↪ Label d := ⟨Label.act O z, fillAction_label_injective hO z⟩

/-- Generation filtering commutes with the action on finite label lists. -/
theorem fillLabelEmbedding_filter (I : Finset (Label d)) (j : ℕ) :
    (I.map (fillLabelEmbedding hO z)).filter (fun β => β.generation = j) =
      (I.filter fun β => β.generation = j).map (fillLabelEmbedding hO z) := by
  ext β
  constructor
  · intro hm
    obtain ⟨hβ, hj⟩ := Finset.mem_filter.mp hm
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hβ
    exact Finset.mem_map.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hj⟩, rfl⟩
  · rintro h
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨γ, (Finset.mem_filter.mp hγ).1, rfl⟩,
      (Finset.mem_filter.mp hγ).2⟩

/-- Transporting a set and pulling the field back preserves its average. -/
theorem fillAction_integralAverage (A : Set (Vec d)) {u v : Vec d → ℝ}
    (h : ∀ x, v (fillAction hO z x) = u x) :
    integralAverage (fillAction hO z '' A) v = integralAverage A u := by
  let e := fillAction hO z
  have he := e.toMeasurableEquiv.measurableEmbedding
  have hp := fillAction_measurePreserving hO z
  have hvol : volume (e '' A) = volume A := by
    have h' := hp.measure_preimage_emb he (e '' A)
    rw [e.preimage_image] at h'
    exact h'.symm
  have hInt : (∫ x in e '' A, v x) = ∫ x in A, u x := by
    rw [hp.setIntegral_image_emb he]
    exact integral_congr_ae (Eventually.of_forall h)
  change (volume (e '' A)).toReal⁻¹ * (∫ x in e '' A, v x) =
    (volume A).toReal⁻¹ * (∫ x in A, u x)
  rw [hvol, hInt]

/-- Covariance through any number of scalar generations, provided the
cut flags are transported with the label. -/
theorem fillScalarThrough_act (I : Finset (Label d)) (p₁ p₂ p₃ p₄ : ℝ)
    (keep keep' : Label d → Prop) [DecidablePred keep] [DecidablePred keep']
    (hK : ∀ β ∈ I, keep' (Label.act O z β) ↔ keep β)
    {u u' : Vec d → ℝ} (hu : ∀ x, u' (fillAction hO z x) = u x) (j : ℕ) :
    let J := I.map (fillLabelEmbedding hO z)
    let ξ := fun K : Finset (Label d) => hierarchyFillCutoff (↑K : Set (Label d)) p₁ p₂ p₃ p₄
    let A := fun β : Label d => eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
    let M := fun β v => if keep β then integralAverage (A β) v else 0
    let M' := fun β v => if keep' β then integralAverage (A β) v else 0
    ∀ x, fillScalarThrough J (ξ J) M' j u' (fillAction hO z x) =
      fillScalarThrough I (ξ I) M j u x := by
  intro J ξ A M M'
  let e := fillAction hO z
  let T := fun β (v : Vec d → ℝ) => fillScalarStep (ξ I β) (M β v) v
  let T' := fun β (v : Vec d → ℝ) => fillScalarStep (ξ J β) (M' β v) v
  have hJ : (↑J : Set (Label d)) = Label.act O z '' (↑I : Set (Label d)) := by
    rw [Finset.coe_map]
    rfl
  have hA (β : Label d) : A (Label.act O z β) = e '' A β := by
    have he := fillAction_eAnnulus hO z β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
    rw [fillAction_apply] at he
    exact he.symm
  have hξ (β : Label d) (x : Vec d) : ξ J (Label.act O z β) (e x) = ξ I β x := by
    change hierarchyFillCutoff (↑J : Set (Label d)) p₁ p₂ p₃ p₄ (Label.act O z β) (e x) = _
    rw [hJ]
    exact hierarchyFillCutoff_act hO z (↑I) p₁ p₂ p₃ p₄ β x
  have hM (β : Label d) (hβ : β ∈ I) {v v' : Vec d → ℝ} (hv : ∀ x, v' (e x) = v x) :
      M' (Label.act O z β) v' = M β v := by
    by_cases h : keep β
    · have h' := (hK β hβ).mpr h
      simp only [M, M', h, h', ite_true, hA]
      exact fillAction_integralAverage hO z _ hv
    · have h' : ¬ keep' (Label.act O z β) := fun h' => h ((hK β hβ).mp h')
      simp only [M, M', h, h', ite_false]
  change ∀ x, fillThrough J T' j u' (e x) = fillThrough I T j u x
  induction j with
  | zero => exact hu
  | succ j ih =>
    intro x
    let v := fillThrough I T j u
    let v' := fillThrough J T' j u'
    change fillGeneration J T' j v' (e x) = fillGeneration I T j v x
    have hx : v' (e x) = v x := ih x
    rw [fillGeneration, fillGeneration, fillLabelEmbedding_filter hO z, Finset.sum_map, hx]
    apply congrArg (v x + ·)
    apply Finset.sum_congr rfl
    intro β hβ
    have hbase := (Finset.mem_filter.mp hβ).1
    change fillScalarStep (ξ J (Label.act O z β)) (M' (Label.act O z β) v') v' (e x) - v x =
      fillScalarStep (ξ I β) (M β v) v x - v x
    simp only [fillScalarStep, hξ β x, hM β hbase (v := v) (v' := v') ih, hx]

/-- Covariance of the interior scalar map. -/
theorem hierarchyScalarFill_act (I : Finset (Label d)) (n : ℕ) (u : Vec d → ℝ) :
    hierarchyScalarFill (I.map (fillLabelEmbedding hO z)) 7 7.8 8 9 n (actScalar O z u) =
      actScalar O z (hierarchyScalarFill I 7 7.8 8 9 n u) := by
  funext y
  obtain ⟨x, rfl⟩ := (fillAction hO z).surjective y
  rw [fillAction_actScalar]
  have h := fillScalarThrough_act hO z I 7 7.8 8 9 (fun _ => True) (fun _ => True)
    (fun _ _ => Iff.rfl) (fillAction_actScalar hO z u) (n + 1) x
  simpa only [ite_true, hierarchyScalarFill] using h

/-- Covariance of the whole-component and cut-component scalar map. -/
theorem hierarchyComponentFill_act (I : Finset (Label d)) (n : ℕ)
    (D : Set (Vec d)) (u : Vec d → ℝ) :
    hierarchyComponentFill (I.map (fillLabelEmbedding hO z)) n (actPoint O z '' D) (actScalar O z u) =
      actScalar O z (hierarchyComponentFill I n D u) := by
  classical
  let e := fillAction hO z
  let D' := actPoint O z '' D
  let keep := fun β : Label d => closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D
  let keep' := fun β : Label d => closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D'
  have hD' : D' = e '' D := by
    change actPoint O z '' D = e '' D
    congr 1
    funext x
    exact (fillAction_apply hO z x).symm
  have hK (β : Label d) (_ : β ∈ I) : keep' (Label.act O z β) ↔ keep β := by
    change closedEBall (actPoint O z β.center) (3.50 * (cRad d * β.radius)) ⊆ D' ↔ _
    rw [hD', ← fillAction_apply hO z, ← fillAction_closedEBall hO z]
    exact image_subset_image_iff e.injective
  have hu (x : Vec d) : D'.indicator (actScalar O z u) (e x) = D.indicator u x := by
    by_cases hx : x ∈ D
    · have h : e x ∈ D' := hD' ▸ mem_image_of_mem e hx
      rw [indicator_of_mem h, indicator_of_mem hx]
      exact fillAction_actScalar hO z u x
    · have h : e x ∉ D' := by
        rw [hD']
        rintro ⟨y, hy, he⟩
        exact hx (e.injective he ▸ hy)
      rw [indicator_of_notMem h, indicator_of_notMem hx]
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [fillAction_actScalar]
  exact fillScalarThrough_act hO z I 3.30 3.46 3.50 3.58 keep keep' hK hu (n + 1) x

end IsotropicDrift.Construction

end

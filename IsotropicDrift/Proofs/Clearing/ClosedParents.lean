/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

/-! # Closed tangent parents in the finite removal window -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {p : ConstructionParams d} {Bs : Set (Label d)}

private theorem closed_unions_agree_on {W S T : Set (Vec d)} (hW : IsOpen W)
    (h : W ∩ S = W ∩ T) : W ∩ closure S = W ∩ closure T := by
  apply le_antisymm
  · rintro x ⟨hx, hxs⟩
    have hx' := hW.inter_closure (t := S) (show x ∈ W ∩ closure S from ⟨hx, hxs⟩)
    rw [h] at hx'
    exact ⟨hx, closure_mono inter_subset_right hx'⟩
  · rintro x ⟨hx, hxt⟩
    have hx' := hW.inter_closure (t := T) (show x ∈ W ∩ closure T from ⟨hx, hxt⟩)
    rw [← h] at hx'
    exact ⟨hx, closure_mono inter_subset_right hx'⟩

/-- The closed-ball version of the local parent representation (Section 8). -/
theorem clearing_retained_closed_parents (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1)
    {β : Label d} (hβ : β ∈ Bs) :
    ∃ P : Finset (Label d), P.card ≤ d ∧
      (∀ γ ∈ P, γ ∈ Bs ∧ β.generation < γ.generation ∧ 0 < γ.radius ∧
        β.radius ≤ gHole p.S * γ.radius ∧ vecEuclideanNorm (β.center - γ.center) = γ.radius) ∧
      (↑P : Set (Label d)).Pairwise (fun γ γ' =>
        |vecDot (γ.radius⁻¹ • (β.center - γ.center)) (γ'.radius⁻¹ • (β.center - γ'.center))|
          ≤ Real.sqrt (gHole p.S)) ∧
      eBall β.center (2 * β.radius) ∩ ⋃ γ : {γ ∈ Bs | β.generation < γ.generation},
          euclideanClosedBall γ.val.center γ.val.radius =
        eBall β.center (2 * β.radius) ∩ ⋃ γ : P, euclideanClosedBall γ.val.center γ.val.radius := by
  obtain ⟨P, hcard, hP, hGram, he⟩ := clearing_retained_parents hd hBs hsep hm hg hgs hβ
  have hp := (clearing_retained_spacing hd hBs hsep hm hg hgs).1
  have hloc := locallyFinite_retainedLabels_dilated hd hBs hsep hm hg hgs (θ := 1) zero_le_one
  have hloc' : LocallyFinite (fun γ : Bs => eBall γ.val.center γ.val.radius) := by
    simpa only [one_mul] using hloc
  let T : Set (Label d) := {γ ∈ Bs | β.generation < γ.generation}
  have hT : LocallyFinite (fun γ : T => eBall γ.val.center γ.val.radius) :=
    hloc'.comp_injective (g := fun γ : T => (⟨γ.val, γ.property.1⟩ : Bs))
      (fun _ _ heq => Subtype.ext (congrArg (fun j : Bs => j.val) heq))
  have hT' := obstacleSet_eq_iUnion_closedBall hT (fun γ hγ => (hp γ hγ.1).1)
  have hP' := obstacleSet_eq_iUnion_closedBall (locallyFinite_of_finite
    (fun γ : (↑P : Set (Label d)) => eBall γ.val.center γ.val.radius))
    (fun γ hγ => (hP γ hγ).2.2.1)
  have h := closed_unions_agree_on (isOpen_eBall _ _) he
  change _ ∩ obstacleSet T = _ ∩ obstacleSet (↑P : Set (Label d)) at h
  rw [hT', hP'] at h
  exact ⟨P, hcard, hP, hGram, h⟩

/-- The parent clauses required by R2 on a finite family of retained labels.
The family contains every retained closed ball meeting the processing window. -/
theorem clearing_closed_parents_in_finite_family (hd : 3 ≤ d)
    (hBs : IsFixedObstacleBalls p n Bs)
    (hsep : 100 * (cRad d * cAttach d) ≤ p.K.rSep)
    (hm : 100 ≤ p.K.tau p.α * p.S.mBase)
    (hg : 0 < gHole p.S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1)
    {W : Set (Vec d)} {F : Finset (Label d)} (hF : (↑F : Set (Label d)) ⊆ Bs)
    (hW : ∀ γ ∈ Bs, (euclideanClosedBall γ.center γ.radius ∩ W).Nonempty → γ ∈ F)
    {β : Label d} (hβ : β ∈ F) (hβW : euclideanBall β.center (2 * β.radius) ⊆ W) :
    ∃ (I : Finset (Fin d)) (c : Fin d → Vec d) (r : Fin d → ℝ),
      (∀ i ∈ I, 0 < r i ∧ β.radius ≤ gHole p.S * r i ∧ vecEuclideanNorm (β.center - c i) = r i) ∧
      (Pairwise fun i j : I =>
        |vecDot ((r i.val)⁻¹ • (β.center - c i.val)) ((r j.val)⁻¹ • (β.center - c j.val))|
          ≤ Real.sqrt (gHole p.S)) ∧
      euclideanBall β.center (2 * β.radius) ∩
          (⋃ γ : {γ : F // β.generation < γ.val.generation},
            euclideanClosedBall γ.val.val.center γ.val.val.radius) =
        euclideanBall β.center (2 * β.radius) ∩ ⋃ i : I, euclideanClosedBall (c i) (r i) := by
  classical
  obtain ⟨P, hcard, hP, hGram, he⟩ :=
    clearing_retained_closed_parents hd hBs hsep hm hg hgs (hF hβ)
  have hpos := ((clearing_retained_spacing hd hBs hsep hm hg hgs).1 β (hF hβ)).1
  rw [Foundations.HarnackCore.eBall_eq_euclideanBall _ (mul_pos (by norm_num) hpos)] at he
  let e : P ↪ Fin d := P.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let I := Finset.univ.map e
  have heI (i : I) : ∃ j : P, e j = i.val := by
    simpa only [I, Finset.mem_map, Finset.mem_univ, true_and] using i.property
  let f (i : Fin d) : Label d := if hi : i ∈ I then (heI ⟨i, hi⟩).choose.val else β
  have hf (i : I) : f i.val ∈ P ∧ e ⟨f i.val, by
      exact (show f i.val ∈ P by simp only [f, dite_eq_left i.property]; exact (heI i).choose.property)⟩ = i.val := by
    simp only [f, dite_eq_left i.property]
    exact ⟨(heI i).choose.property, (heI i).choose_spec⟩
  have hf' (j : P) : ∃ i : I, f i.val = j.val := by
    let i : I := ⟨e j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    exact ⟨i, congrArg Subtype.val (e.injective (hf i).2)⟩
  refine ⟨I, fun i => (f i).center, fun i => (f i).radius, ?_, ?_, ?_⟩
  · intro i hi
    exact (hP (f i) (hf ⟨i, hi⟩).1).2.2
  · intro i j hij
    apply hGram (hf i).1 (hf j).1
    intro h
    apply hij
    apply Subtype.ext
    exact (hf i).2.symm.trans ((congrArg e (Subtype.ext h)).trans (hf j).2)
  · have hOlder : euclideanBall β.center (2 * β.radius) ∩
        (⋃ γ : {γ : F // β.generation < γ.val.generation},
          euclideanClosedBall γ.val.val.center γ.val.val.radius) =
      euclideanBall β.center (2 * β.radius) ∩ ⋃ γ : {γ ∈ Bs | β.generation < γ.generation},
          euclideanClosedBall γ.val.center γ.val.radius := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, and_congr_right_iff]
      intro hx
      constructor
      · rintro ⟨⟨⟨γ, hγ⟩, hdg⟩, hxγ⟩
        exact ⟨⟨γ, hF hγ, hdg⟩, hxγ⟩
      · rintro ⟨⟨γ, hγ, hdg⟩, hxγ⟩
        exact ⟨⟨⟨γ, hW γ hγ ⟨x, hxγ, hβW hx⟩⟩, hdg⟩, hxγ⟩
    rw [hOlder, he]
    congr 1
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => by obtain ⟨i, hi⟩ := hf' j; exact ⟨i, hi.symm ▸ hj⟩,
      fun ⟨i, hi⟩ => ⟨⟨f i.val, (hf i).1⟩, hi⟩⟩

end IsotropicDrift.Construction

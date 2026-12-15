/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Motion
public import IsotropicDrift.Construction.KitSweep

/-!
# The canonical active union under a motion (`p.records`(v), Section 13)

If the data of `p.sweep` are moved by `x ↦ O x + z`, and the current is moved up to a null set,
then the canonical active union is the moved active union. Only integrals of `|J|^{2d}` enter, so
a null set does not matter.
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecActive

variable (g : UpdCovMotion d)

theorem act_ball (β : Label d) :
    eBall (Label.act g.O g.z β).center (Label.act g.O g.z β).radius =
      g.T '' eBall β.center β.radius := by
  change eBall (actPoint g.O g.z β.center) β.radius = _
  rw [← g.T_apply, g.image_eBall]

theorem ballsSet_act (Bs : Set (Label d)) :
    ballsSet (Label.act g.O g.z '' Bs) = g.T '' ballsSet Bs := by
  unfold ballsSet
  rw [biUnion_image, image_iUnion₂]
  exact iUnion₂_congr fun β _ => act_ball g β

theorem labelsMeeting_act (S : Set (Vec d)) (Bs : Set (Label d)) :
    labelsMeeting (g.T '' S) (Label.act g.O g.z '' Bs) =
      Label.act g.O g.z '' labelsMeeting S Bs := by
  have hmeet (β : Label d) :
      (eBall (Label.act g.O g.z β).center (Label.act g.O g.z β).radius ∩ g.T '' S).Nonempty ↔
      (eBall β.center β.radius ∩ S).Nonempty := by
    rw [act_ball g, ← image_inter g.T.injective, image_nonempty]
  ext γ
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, h⟩
    exact ⟨β, ⟨hβ, (hmeet β).mp h⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, h⟩, rfl⟩
    exact ⟨⟨β, hβ, rfl⟩, (hmeet β).mpr h⟩

theorem sweepRelevantBalls_act (x₀ : Vec d) (ρ : ℝ) (dom : SweepDomain) (Bs : Set (Label d)) :
    sweepRelevantBalls (actPoint g.O g.z x₀) ρ dom (Label.act g.O g.z '' Bs) =
      Label.act g.O g.z '' sweepRelevantBalls x₀ ρ dom Bs := by
  unfold sweepRelevantBalls
  have h : ∀ r : ℝ, eBall (actPoint g.O g.z x₀) r = g.T '' eBall x₀ r := fun r => by
    rw [← g.T_apply, g.image_eBall]
  cases dom
  · simp only [h]
    exact labelsMeeting_act g _ _
  · simp only [h]
    exact labelsMeeting_act g _ _

theorem sweepBprime_act (x₀ : Vec d) (dom : SweepDomain) :
    sweepBprime (actPoint g.O g.z x₀) dom = g.T '' sweepBprime x₀ dom := by
  cases dom
  · exact g.image_univ.symm
  · show eBall (actPoint g.O g.z x₀) _ = g.T '' eBall x₀ _
    rw [← g.T_apply, g.image_eBall]

theorem lintegral_image_norm {A : Set (Vec d)} {J J' : Vec d → Vec d}
    (hJ : J' =ᵐ[volume] actVec g.O g.z J) :
    (∫⁻ y in g.T '' A, ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)) =
      ∫⁻ y in A, ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d) := by
  have h1 : (∫⁻ y in g.T '' A, ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)) =
      ∫⁻ y in g.T '' A, ENNReal.ofReal (vecEuclideanNorm (actVec g.O g.z J y)) ^ (2 * d) :=
    lintegral_congr_ae ((ae_restrict_of_ae hJ).mono fun y hy => by dsimp only; rw [hy])
  rw [h1, ← (g.measurePreserving_restrict A).lintegral_comp_emb g.T.measurableEmbedding]
  refine lintegral_congr fun y => ?_
  rw [g.actVec_T, g.norm_O]

end RecActive

/-- The canonical active union of the moved data is the moved active union. -/
theorem activeUnion_act (g : UpdCovMotion d) (Us Vs : Set (Label d)) (x₀ : Vec d) (ρ : ℝ)
    (dom : SweepDomain) {J J' : Vec d → Vec d} (hJ : J' =ᵐ[volume] actVec g.O g.z J) :
    activeUnion (Label.act g.O g.z '' Us) (Label.act g.O g.z '' Vs) (actPoint g.O g.z x₀) ρ dom
        J' = g.T '' activeUnion Us Vs x₀ ρ dom J := by
  unfold activeUnion
  simp only [RecActive.sweepRelevantBalls_act, RecActive.ballsSet_act]
  have hcl : closure (eBall (actPoint g.O g.z x₀) ρ) = g.T '' closure (eBall x₀ ρ) := by
    rw [g.image_closure, ← g.T_apply, g.image_eBall]
  have hcc (x : Vec d) (V : Set (Vec d)) :
      connectedComponentIn (g.T '' V) (g.T x) = g.T '' connectedComponentIn V x := by
    by_cases hx : x ∈ V
    · exact (g.T.image_connectedComponentIn hx).symm
    · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty, image_empty]
      rwa [g.T.injective.mem_set_image]
  set V := ballsSet (sweepRelevantBalls x₀ ρ dom Vs) with hV
  have hS : {x ∈ g.T '' V ∩ closure (eBall (actPoint g.O g.z x₀) ρ) | 0 <
      ∫⁻ y in g.T '' ballsSet Us ∩ connectedComponentIn (g.T '' V) x,
        ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)} =
      g.T '' {x ∈ V ∩ closure (eBall x₀ ρ) | 0 < ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)} := by
    ext x'
    obtain ⟨x, rfl⟩ := g.T.surjective x'
    rw [g.T.injective.mem_set_image]
    change (_ ∧ _) ↔ (_ ∧ _)
    have e1 : g.T '' V ∩ closure (eBall (actPoint g.O g.z x₀) ρ) =
        g.T '' (V ∩ closure (eBall x₀ ρ)) := by rw [hcl, image_inter g.T.injective]
    have e2 : g.T '' ballsSet Us ∩ connectedComponentIn (g.T '' V) (g.T x) =
        g.T '' (ballsSet Us ∩ connectedComponentIn V x) := by
      rw [hcc, image_inter g.T.injective]
    rw [e1, e2, RecActive.lintegral_image_norm g hJ, g.T.injective.mem_set_image]
  rw [hS, biUnion_image, image_iUnion₂]
  exact iUnion₂_congr fun x _ => hcc x V

end IsotropicDrift.Construction

end

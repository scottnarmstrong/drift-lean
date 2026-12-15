/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.Final
import IsotropicDrift.Proofs.UpdateGauge.BallsDisjoint
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateResidual.WeakGrad
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# `p.update`(b) at the update data (Section 11)

"It vanishes on `D`": the residual of the output pair vanishes a.e. on every passing hole. This is
the invariant after all `n - 8` generations: every passing hole has root generation in `[9, n]`,
so it is treated.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The gradients of a continuous representative are locally integrable. -/
theorem FieldPair.IsRepresentative.locallyIntegrable_grad (hd : 0 < d) {F : FieldPair d}
    (hF : F.IsRepresentative) :
    (∀ k, LocallyIntegrable (fun x => F.drho x k) volume) ∧
      ∀ i j k, LocallyIntegrable (fun x => F.dh i j x k) volume := by
  have h1 : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have key {f : Vec d → ℝ} (hf : ∀ K : Set (Vec d), Bornology.IsBounded K →
      MemLp f (2 * d : ℕ) (volume.restrict K)) : LocallyIntegrable f volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hf K hK.isBounded).integrable h1
  exact ⟨fun k => key fun K hK => (hF.2.2.2.2 K hK).1 k,
    fun i j k => key fun K hK => (hF.2.2.2.2 K hK).2 i j k⟩

/-- **`p.update`(b) for the update data** (Section 11): if the output pair `upd` is a continuous
representative a.e. equal to the last pair of the generation loop, then its residual for
`b_{m_{n+1}}` vanishes a.e. on every passing hole. -/
theorem update_b_of_data (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (κ : KitConstants d) (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (upd : FieldPair d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      LiftSpec κ p kit.lift → κ.Standing p → MollifierSpec kit.mollifier →
      IsAdmissibleHierarchy T n st.labels → IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (trialQ p dat n σ Pm st ω ν z)) →
      st.fields.IsRepresentative → LinPatchClauses p kit dat n σ Pm st ω →
      (∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D) →
      UpdResLinReg p kit dat n σ Pm st ω →
      upd.IsRepresentative → upd.rho =ᵐ[volume] dat.rhoSeq (n - 8) →
      upd.h =ᵐ[volume] dat.hSeq (n - 8) →
      ∀ D : Hole d, IsPassingHole p n Pm st ω D → ∀ᵐ x ∂volume.restrict D.carrier,
        gaugedDrift ω.a (ω.b (p.S.m (n + 1))) upd.rho upd.drho upd.dh x = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_residual_core hd)
    (update_hole_gen_bounds hd))
  intro K α T ⟨hcore, hgb⟩ κ E η Λ kit dat n σ Pm st ω upd
  dsimp only
  intro hKit hstand hΦ hH hdat hq hrep hlin hnl hreg hupd hρ hh D hD
  obtain ⟨_, _, _, _, hall⟩ := hcore κ E η Λ kit dat n σ Pm st ω hKit hstand hΦ hH hdat hq hrep
    hlin hnl hreg
  obtain ⟨DρN, DhN, hN⟩ := hall (n - 8) le_rfl
  have hDh : D ∈ holes ⟨K, E, α, T, η, Λ⟩ st.labels := hD.1.1
  obtain ⟨h9, hn⟩ := hgb E η Λ n st.labels hH D hDh
  have hT : NlTreated ⟨K, E, α, T, η, Λ⟩ n Pm st ω (n - 8) D := ⟨hD, by omega⟩
  have h0 := hN.treated D hD.1 hT
  obtain ⟨hli1, hli2⟩ := hupd.locallyIntegrable_grad (by omega)
  have hw1 : HasWeakGradientOn univ (dat.rhoSeq (n - 8)) upd.drho := by
    refine SobolevAdapt.hasWeakGradientOn_congr_ae hupd.2.2.1 ?_ EventuallyEq.rfl
    rw [volumeOn, Measure.restrict_univ]
    exact hρ
  have hw2 (i j : Fin d) : HasWeakGradientOn univ (fun x => dat.hSeq (n - 8) x i j) (upd.dh i j) := by
    refine SobolevAdapt.hasWeakGradientOn_congr_ae (hupd.2.2.2.1 i j) ?_ EventuallyEq.rfl
    rw [volumeOn, Measure.restrict_univ]
    filter_upwards [hh] with x hx
    rw [hx]
  have e₁ : upd.drho =ᵐ[volume] DρN :=
    updRes_grad_ae_eq hw1 hN.bdd_rho.1.weak hli1 fun k => hN.bdd_rho.1.locallyIntegrable_grad k
  have e₂ : ∀ i j, upd.dh i j =ᵐ[volume] DhN i j := fun i j =>
    updRes_grad_ae_eq (hw2 i j) (hN.bdd_h i j).1.weak (hli2 i j)
      fun k => (hN.bdd_h i j).1.locallyIntegrable_grad k
  have h1 := gaugedDrift_congr_ae (a := ω.a)
    (b := ω.b ((⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).S.m (n + 1)))
    (Dρ := upd.drho) (Dh := upd.dh) hρ
  have h2 := gaugedDrift_congr_grad_ae (a := ω.a)
    (b := ω.b ((⟨K, E, α, T, η, Λ⟩ : ConstructionParams d).S.m (n + 1)))
    (ρ := dat.rhoSeq (n - 8)) e₁ e₂
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, h0] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

end IsotropicDrift.Construction

end

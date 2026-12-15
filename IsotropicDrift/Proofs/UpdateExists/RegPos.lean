/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.ChiBound
public import IsotropicDrift.Proofs.UpdateExists.RegMain
import IsotropicDrift.Proofs.UpdateBoundsA.Arith
import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `χ_lin ≥ 1/2` and the positivity of the linear density (Section 11)

`|χ_lin - 1| ≤ ¼ Λ_n M` (`linb_chi_bound_of_trialQ`) and `Λ_n M ≤ 2^{-(n+5)}` at large scales
(`eventually_update_numeric`) give `χ_lin ≥ 1/2` a.e.; the continuous representative of
`ρ_lin = χ_lin ρ_n` is positive.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- A continuous function which is nonnegative a.e. is nonnegative. -/
theorem linb_nonneg_of_ae {f : Vec d → ℝ} (hf : Continuous f) (h : ∀ᵐ x ∂(volume : Measure (Vec d)),
    0 ≤ f x) (x : Vec d) : 0 ≤ f x := by
  by_contra hx0
  have hx := not_le.mp hx0
  have hopen : IsOpen {y | f y < 0} := isOpen_lt hf continuous_const
  have hpos : 0 < volume {y | f y < 0} := hopen.measure_pos volume ⟨x, hx⟩
  have hnull : volume {y | f y < 0} = 0 := by
    have := (ae_iff.mp h)
    refine measure_mono_null ?_ this
    intro y hy
    simpa using hy
  exact hpos.ne' hnull

/-- **`χ_lin ≥ 1/2` a.e.** (Section 11). -/
theorem update_linear_chi_ge (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), 1 / 2 ≤ chiLin p dat n σ Pm st ω x := by
  refine forParamsK_of_and_threshold (Γ := Unit) (P := fun _ => True)
    (Ψ₂ := fun _ _ _ _ _ => True) (linb_chi_bound_of_trialQ hd)
    (fun κ => ⟨(), trivial, ForHierarchyScales.mono (updRes_geometry hd) fun _ _ _ _ => trivial⟩) ?_
  intro κ γ C K E α _ hC hα hαd
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_update_numeric K hd hα E.cDepth 1 one_pos
  refine ⟨M, fun S hS η Lam hη hLam hLamη kit hkit h1 _ => ?_⟩
  intro dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  have hq : ∀ ν' < nSub d, ∀ z : Fin d → ℤ, VecMemLp (2 * d : ℕ)
      (eBall (latticePoint z) (4 * substepScale ⟨K, E, α, S, η, Lam⟩ n (ν' + 1)))
      (trialQ ⟨K, E, α, S, η, Lam⟩ dat n σ Pm st ω ν' z) :=
    fun ν' hν' z => trialQ_vecMemLp_ball (p := ⟨K, E, α, S, η, Lam⟩) hω hLam hσpos hPm hrep hρ
      hskew dat n ν' z (hdat.2.1 ν' hν'.le) ((hdat.2.2.2.2 ν' hν').1 z).2
  filter_upwards [h1 dat n σ Pm st ω hH hω hσ hrep hρ hskew hH3 hq hdat] with x hx
  have hnum := (hM S hS n).2.2.1
  have hMraw : E.cDepth ^ (n + 1) * (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n *
      S.bigL n ^ (-(5 / 4 : ℝ))) ≤ 1 * (2 : ℝ) ^ (-((n : ℝ) + 5)) := hnum
  have h2 : (2 : ℝ) ^ (-((n : ℝ) + 5)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [this])
  have hx' := (abs_le.mp hx).1
  linarith only [hx', hMraw, h2]

/-- **The linear pair has a positive continuous skew `W^{1,2d}_loc` representative.** -/
theorem update_linear_regular_pos (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d) (dat : UpdateData d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      ∃ F : FieldPair d, F.IsRepresentative ∧ F.rho =ᵐ[volume] rhoLin p dat n σ Pm st ω ∧
        F.h =ᵐ[volume] hLin p kit dat n σ Pm st ω ∧ (∀ x, IsSkew (F.h x)) ∧
        ∀ x, 0 < F.rho x := by
  refine trialClose_forParamsK_of_hierarchy
    (linb_forParamsK_and_indep (update_linear_regular hd) (update_linear_chi_ge hd))
    (Ψ₂ := fun _ _ _ _ => True) (fun _ => ForHierarchyScales.mono (updRes_geometry hd)
      fun _ _ _ _ => trivial) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit ⟨hreg, hchi⟩ _ n σ Pm st ω dat hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  obtain ⟨F, hF, hρ', hh', hFs⟩ := hreg n σ Pm st ω dat hH hω hσ hPm hrep hρ hskew hH3 hdat
  refine ⟨F, hF, hρ', hh', hFs, fun x => ?_⟩
  have hge := hchi dat n σ Pm st ω hH hω hσ hPm hrep hρ hskew hH3 hdat
  have hcont : Continuous fun x => F.rho x - st.fields.rho x / 2 := hF.1.sub (hrep.1.div_const 2)
  have hnn : ∀ᵐ x ∂(volume : Measure (Vec d)), 0 ≤ F.rho x - st.fields.rho x / 2 := by
    filter_upwards [hρ', hge] with y hy1 hy2
    rw [hy1]
    change 0 ≤ chiLin _ dat n σ Pm st ω y * st.fields.rho y - st.fields.rho y / 2
    nlinarith only [hy2, hρ y]
  have h1 := linb_nonneg_of_ae hcont hnn x
  have h2 := hρ x
  linarith only [h1, h2]

end IsotropicDrift.Construction

end

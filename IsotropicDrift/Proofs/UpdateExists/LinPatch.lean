/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateExists.Block
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# The linear correction exists, from `l.patch`(a) (Section 11)

For a selected hole `D` and any admissible datum `(F, v, Dv, ξ)` (`PatchData`) for the stage
coefficient `a_n`, `l.patch`(a) (the library theorem `patch_a`) gives an output `(w, P, 𝓔F)`
with `IsPatchOut`; its error `𝓔F` is in `L^{2d}(ℝ^d)` and vanishes off `B_{1.65 r_D}(x_D)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem linPatch_vecMemLp_of_norm {q : ℝ≥0∞} {G : Vec d → Vec d}
    (hm : ∀ i, AEStronglyMeasurable (fun x => G x i) volume)
    (hfin : vecLpNorm q univ G < ⊤) : VecMemLp q univ G := by
  have hn : MemLp (fun x => vecEuclideanNorm (G x)) q (volume.restrict univ) := hfin
  intro i
  refine hn.of_le ((hm i).mono_measure (by simp)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  exact abs_apply_le_vecEuclideanNorm (G x) i

private theorem linPatch_matTVec_apply (A : Mat d) (v : Vec d) (i : Fin d) :
    matTVec A v i = ∑ k, A k i * v k := by
  simp [matTVec, matVecMul_apply, Matrix.transpose_apply]

/-- The error `𝓔F` of the correction is a.e. strongly measurable, by the equation
`𝐜ᵗ∇w - ∇·P = -1_D F - ξ + 𝓔F`. -/
theorem linPatch_E_aestronglyMeasurable {c : Vec d → Mat d} {D : Set (Vec d)}
    {F Dw ξ E : Vec d → Vec d} {DP : Fin d → Fin d → Vec d → Vec d}
    (hc : ∀ i j, AEStronglyMeasurable (fun x => c x i j) volume)
    (hDw : ∀ i, AEStronglyMeasurable (fun x => Dw x i) volume)
    (hDP : ∀ i j k, AEStronglyMeasurable (fun x => DP i j x k) volume)
    (hF : ∀ i, AEStronglyMeasurable (fun x => vecIndicator D F x i) volume)
    (hξ : ∀ i, AEStronglyMeasurable (fun x => ξ x i) volume)
    (heq : ∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x = -(vecIndicator D F x) - ξ x + E x)
    (i : Fin d) : AEStronglyMeasurable (fun x => E x i) volume := by
  have hmain : AEStronglyMeasurable (fun x => (∑ k, c x k i * Dw x k) - ∑ k, DP k i x k +
      vecIndicator D F x i + ξ x i) volume := by
    refine (((Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hc k i).mul (hDw k)).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hDP k i k)).add (hF i)).add (hξ i)
  refine hmain.congr ?_
  filter_upwards [heq] with x hx
  have := congrFun hx i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, colDiv, linPatch_matTVec_apply] at this
  linarith only [this]

/-- **Existence of the linear correction** (Section 11): `l.patch`(a) (the library `patch_a`) gives,
on a selected hole `D` and for admissible data `(F, v, Dv, ξ)` of the stage coefficient, an output
with `IsPatchOut`, whose error is in `L^{2d}(ℝ^d)` and vanishes off `B_{1.65 r_D}(x_D)`. -/
theorem linPatch_exists (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ D ∈ selectedHoles p n Pm st ω, ∀ (F : Vec d → Vec d) (v : Vec d → ℝ)
        (Dv ξ : Vec d → Vec d), PatchData D (st.coeff ω) F v Dv ξ →
        ∃ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out ∧
          VecMemLp (2 * d : ℕ) univ out.E ∧
          ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.E x = 0 := by
  refine trialClose_forParamsK_of_hierarchy (patch_a hd)
    (Ψ₂ := fun _ K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun _ => updRes_geometry hd) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hpatch hgeo n Pm st ω hH hω hrep hρ hskew hH3 D hD
    F v Dv ξ hdata
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨hDo, -, hR, -⟩ := (hgeo E η Lam n st hH).hole D hD.1
  have hPH := patchHyp_of_state (p := p) hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hR
    (fun x hx => (hD.2.2.2 x hx).1)
  obtain ⟨⟨out, hout⟩, hrest⟩ := (hpatch n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho
    st.fields.drho st.fields.h st.fields.dh hPH).2 F v Dv ξ hdata
  have hall := hrest out hout
  obtain ⟨_, _, _, Dw, _, DP, _, _, _, _, _, _, _, _, hW, _, hw2, _, heq, hE,
    hnorm, _⟩ := hall
  refine ⟨out, hout, ?_, ?_⟩
  · have hcm : ∀ i j, AEStronglyMeasurable (fun x => st.coeff ω x i j) volume := by
      intro i j
      have h1 : AEStronglyMeasurable (fun x => ω.a x i j) volume :=
        (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hω.1
      have h2 : AEStronglyMeasurable
          (fun x => st.fields.rho x * ω.a x i j - st.fields.h x i j) volume :=
        (hrep.1.aestronglyMeasurable.mul h1).sub (hrep.2.1.matrix_elem i j).aestronglyMeasurable
      simpa [State.coeff, gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply] using h2
    have hres : ∀ {f : Vec d → ℝ}, AEStronglyMeasurable f (volume.restrict univ) →
        AEStronglyMeasurable f volume := fun h => by simpa using h
    have hFm : ∀ i, AEStronglyMeasurable (fun x => vecIndicator D.carrier F x i) volume := by
      intro i
      have : (fun x => vecIndicator D.carrier F x i) = D.carrier.indicator (fun x => F x i) := by
        funext x
        by_cases hx : x ∈ D.carrier <;> simp [vecIndicator, hx]
      rw [this, aestronglyMeasurable_indicator_iff hDo.measurableSet]
      exact (hdata.1 i).aestronglyMeasurable
    have hmeas := linPatch_E_aestronglyMeasurable (D := D.carrier) (F := F) hcm
      (fun i => hres (hw2 i).aestronglyMeasurable)
      (fun i j k => hres ((hW.2.2 i j) k).aestronglyMeasurable) hFm
      (fun i => hres (hdata.2.2.2.2.1 i).aestronglyMeasurable) heq
    refine linPatch_vecMemLp_of_norm hmeas ?_
    have hFlt : vecLpNorm (2 * d : ℕ) D.carrier F < ⊤ :=
      Foundations.RoughGradient.memLp_vecEuclideanNorm hdata.1
    have hlt := lt_of_le_of_lt ((le_add_self).trans hnorm) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFlt)
    by_contra hX
    rw [not_lt, top_le_iff] at hX
    have hc : ENNReal.ofReal ((E.cDepth ^ (n + 1))⁻¹) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      have : 1 ≤ E.cDepth := E.one_le_cDepth
      positivity
    rw [hX, ENNReal.mul_top hc] at hlt
    exact lt_irrefl _ hlt
  · filter_upwards [hE] with x hx hxn
    rcases hx with hx | hx
    · exact absurd hx.1 hxn
    · exact hx

end IsotropicDrift.Construction

end

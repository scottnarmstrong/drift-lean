/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.EnvLaw
public import IsotropicDrift.Frozen.Defs.FieldSigma
public import Mathlib.Probability.IdentDistrib
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm
import Mathlib.MeasureTheory.Function.FactorsThrough
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry

/-!
# From a Borel function of the realization to a random variable with the same law symmetry
(Section 11, (i) and (iii))

A function `Ŷ` of the realization space that is measurable for `F_m(U)` and odd under the
inversion `ω ↦ (ω^{-1})(· - 2w)` is, by the Doob–Dynkin lemma, `G` of the integrals of `ω` over
`U`; the random variable `G ∘ restrict_U ∘ realize a bs` is `F_m(U)`-measurable, equal to `Ŷ` where
the environment lies in the realization space, and, by (A1) and (A4), has a symmetric law.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace IsotropicDrift.UpdateD

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- The inversion `ω ↦ (ω^{-1})(· - 2w)`: `a(2w - x)`, `-b(2w - x)`. -/
def reflectR (w : Fin d → ℤ) (ω : Realization d) : Realization d :=
  (ω.perm (-1)).shift (-(2 • w))

theorem inRealizationSpace_reflectR {Lam : ℝ} {ω : Realization d}
    (h : InRealizationSpace Lam ω) (w : Fin d → ℤ) :
    InRealizationSpace Lam (reflectR w ω) :=
  Cover.inRealizationSpace_shift (existsrun_inRealizationSpace_perm h
    isSignedPermutationMatrix_neg_one) _

theorem restrictField_reflectR (w : Fin d → ℤ) (ω : Realization d) :
    restrictField Set.univ (reflectR w ω).a (fun m => (reflectR w ω).b m) =
      shiftZ (-(2 • w)) (negZ (restrictField Set.univ ω.a (fun m => ω.b m))) :=
  (restrictField_shift _ _ _).trans (congrArg (shiftZ _) (restrictField_neg ω.a ω.b))

/-- **Transfer of a window-measurable odd function of the realization to the probability
space** (Section 11). -/
theorem mass_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {Lam : ℝ}
    (henv : IsRandomEnvironment a bs) (hstat : Stationarity P a bs)
    (hsym : SignedPermutationSymmetry P a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    (m : ℕ) (U : Set (PDE.Vec d)) (w : Fin d → ℤ) (Yh : RealSpace d Lam → PDE.Vec d)
    (hmeas : Measurable[realSigmaOn Lam m U] Yh)
    (hodd : ∀ ω : RealSpace d Lam,
      Yh ⟨reflectR w ω.1, inRealizationSpace_reflectR ω.2 w⟩ = -Yh ω) :
    ∃ Y : Ω → PDE.Vec d,
      (∀ᵐ ω ∂P, ∀ h : InRealizationSpace Lam (realize a bs ω),
        Y ω = Yh ⟨realize a bs ω, h⟩) ∧
      Measurable[fieldSigma a bs m U] Y ∧ IdentDistrib Y (fun ω => -Y ω) P P := by
  classical
  let RU : Realization d → (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) :=
    fun ω E => ((restrictField U ω.a ω.b E).1,
      fun k : Fin (m + 1) => (restrictField U ω.a ω.b E).2 k)
  have hmeas' : Measurable[MeasurableSpace.comap
      (RU ∘ (Subtype.val : RealSpace d Lam → Realization d)) inferInstance] Yh := by
    unfold realSigmaOn realSigma at hmeas
    rwa [MeasurableSpace.comap_comp] at hmeas
  obtain ⟨G, hG, hYG⟩ := hmeas'.exists_eq_measurable_comp
  let E : Ω → EnvSpace d := fun ω => restrictField Set.univ (a ω) (fun m => bs m ω)
  have hE : Measurable E := Foundations.measurable_restrictField henv Set.univ
  let toU : BoundedBorel U → BoundedBorel (Set.univ : Set (PDE.Vec d)) :=
    fun E => ⟨E.1, E.2.1, E.2.2.1, Set.subset_univ _⟩
  let π : EnvSpace d → (BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d)) :=
    fun s E => ((s (toU E)).1, fun j => (s (toU E)).2 j)
  have hπ : Measurable π := by
    refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
    · exact measurable_fst.comp (measurable_pi_apply (toU E))
    · exact Measurable.of_eval fun j =>
        (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply (toU E)))
  let Y : Ω → PDE.Vec d := fun ω => G (RU (realize a bs ω))
  have hRU : ∀ ω, RU (realize a bs ω) = π (E ω) := fun ω => rfl
  have hYE : ∀ ω, Y ω = (G ∘ π) (E ω) := fun ω => by simp only [Y, hRU]; rfl
  have hYmeas : Measurable[fieldSigma a bs m U] Y := by
    have hfs : fieldSigma a bs m U =
        MeasurableSpace.comap (fun ω => RU (realize a bs ω)) inferInstance := rfl
    rw [hfs]
    exact hG.comp (comap_measurable (fun ω => RU (realize a bs ω)))
  have hYm : Measurable Y := by
    have : Y = (G ∘ π) ∘ E := funext hYE
    rw [this]
    exact (hG.comp hπ).comp hE
  have hYat : ∀ ω (h : InRealizationSpace Lam (realize a bs ω)),
      Y ω = Yh ⟨realize a bs ω, h⟩ := fun ω h =>
    (congrFun hYG ⟨realize a bs ω, h⟩).symm
  refine ⟨Y, Eventually.of_forall hYat, hYmeas, ?_⟩
  -- the law
  have hGf : Measurable (G ∘ π) := hG.comp hπ
  have hrefl : Measurable (fun s : EnvSpace d => shiftZ (-(2 • w)) (negZ s)) :=
    (measurable_shiftZ _).comp measurable_negZ
  have hodd' : (fun ω => -Y ω) =ᵐ[P] fun ω => (G ∘ π) (shiftZ (-(2 • w)) (negZ (E ω))) := by
    filter_upwards [hX] with ω hω
    have h2 := inRealizationSpace_reflectR hω w
    have e1 : shiftZ (-(2 • w)) (negZ (E ω)) =
        restrictField Set.univ (reflectR w (realize a bs ω)).a
          (fun m => (reflectR w (realize a bs ω)).b m) :=
      (restrictField_reflectR w (realize a bs ω)).symm
    have e2 : (G ∘ π) (shiftZ (-(2 • w)) (negZ (E ω))) =
        Yh ⟨reflectR w (realize a bs ω), h2⟩ := by
      rw [e1]
      exact (congrFun hYG ⟨reflectR w (realize a bs ω), h2⟩).symm
    rw [e2, hodd ⟨realize a bs ω, hω⟩, hYat ω hω]
  have hlaw := map_env_reflect henv hstat hsym (-(2 • w))
  have h1 : P.map Y = (P.map E).map (G ∘ π) := by
    rw [Measure.map_map hGf hE]
    exact congrArg (fun f => P.map f) (funext hYE)
  have h2 : P.map (fun ω => -Y ω) = (P.map E).map (G ∘ π) := by
    rw [Measure.map_congr hodd']
    have : P.map (fun ω => (G ∘ π) (shiftZ (-(2 • w)) (negZ (E ω)))) =
        ((P.map E).map (fun s : EnvSpace d => shiftZ (-(2 • w)) (negZ s))).map (G ∘ π) := by
      rw [Measure.map_map hGf hrefl, Measure.map_map (hGf.comp hrefl) hE]
      exact congrArg (fun f => P.map f) (funext fun ω => rfl)
    rw [this, hlaw]
  exact ⟨hYm.aemeasurable, hYm.neg.aemeasurable, h1.trans h2.symm⟩

end IsotropicDrift.UpdateD

end

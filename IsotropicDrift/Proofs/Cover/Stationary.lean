/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Moments
public import IsotropicDrift.Frozen.Defs.Stationarity
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.AffineVolume
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Stationarity of the unit-cell integrals of the densities

`E ∫_{w+□₀} ρ_n^k = E ∫_{□₀} ρ_n^k` for `w ∈ ℤ^d`, from (A1) and the translation covariance in
(H1) (Section 15).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The realization space is invariant under integer translations (Section 6). -/
theorem inRealizationSpace_shift {Lam : ℝ} {ω : Realization d}
    (h : InRealizationSpace Lam ω) (z : Fin d → ℤ) : InRealizationSpace Lam (ω.shift z) := by
  let v : PDE.Vec d := latticePoint z
  have hτ : MeasurePreserving (fun x : PDE.Vec d => x + v) volume volume :=
    measurePreserving_add_right volume v
  refine ⟨h.1.comp_measurePreserving hτ, ?_, fun m K hK i => ?_⟩
  · exact hτ.quasiMeasurePreserving.ae h.2.1
  · let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight v
    have hK' : IsCompact (e '' K) := hK.image e.continuous
    have hp := hτ.restrict_preimage hK'.measurableSet
    have hpre : (fun x : PDE.Vec d => x + v) ⁻¹' (e '' K) = K := by
      have : (fun x : PDE.Vec d => x + v) = e := rfl
      rw [this]
      exact e.injective.preimage_image K
    rw [hpre] at hp
    exact (h.2.2 m (e '' K) hK' i).comp_measurePreserving hp

private theorem setIntegral_cube_translate (f : PDE.Vec d → ℝ) (w : Fin d → ℤ) :
    (∫ x in cube (latticePoint (0 : Fin d → ℤ)) 1, f (x + latticePoint w)) =
      ∫ x in cube (latticePoint w) 1, f x := by
  have h := (measurePreserving_add_right (volume : Measure (PDE.Vec d))
    (latticePoint w)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (latticePoint w)).measurableEmbedding f
      (cube (latticePoint w) 1)
  have hpre : (fun x : PDE.Vec d => x + latticePoint w) ⁻¹' (cube (latticePoint w) 1) =
      cube (latticePoint (0 : Fin d → ℤ)) 1 := by
    ext x
    simp only [mem_preimage, cube, mem_univ_pi, mem_Ioo, Pi.add_apply, latticePoint,
      Pi.zero_apply, Int.cast_zero]
    refine forall_congr' fun i => ?_
    constructor
    · intro hx
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    · intro hx
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  rwa [hpre] at h

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The means of the unit-cell integrals do not depend on the cell (Section 15). -/
theorem integral_cellInt_eq (D : IsCoverData p kit P run a bs bad)
    (hstat : Stationarity P a bs) (n k : ℕ) (w : Fin d → ℤ) :
    (∫ ω, cellInt bad run a bs n k w ω ∂P) = ∫ ω, cellInt bad run a bs n k 0 ω ∂P := by
  let V := thicken (12 * p.S.r n) (cube (latticePoint (0 : Fin d → ℤ)) (1 : ℝ))
  let R : Realization d → (BoundedBorel (univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) :=
    fun y => restrictField univ y.a y.b
  let f : RealSpace d p.Lam → ℝ := fun y =>
    ∫ x in cube (latticePoint (0 : Fin d → ℤ)) 1, (run.state n y.1).fields.rho x ^ k
  have hle : realSigmaOn (d := d) p.Lam (p.S.m n) V ≤
      MeasurableSpace.comap (R ∘ (Subtype.val : RealSpace d p.Lam → Realization d))
        inferInstance := by
    let toU : BoundedBorel V → BoundedBorel (univ : Set (PDE.Vec d)) :=
      fun E => ⟨E.1, E.2.1, E.2.2.1, subset_univ _⟩
    let π : (BoundedBorel (univ : Set (PDE.Vec d)) → PDE.Mat d × (ℕ → PDE.Vec d)) →
        (BoundedBorel V → PDE.Mat d × (Fin (p.S.m n + 1) → PDE.Vec d)) :=
      fun s E => ((s (toU E)).1, fun j => (s (toU E)).2 j)
    have hπ : Measurable π := by
      refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
      · exact measurable_fst.comp (measurable_pi_apply (toU E))
      · exact Measurable.of_eval fun j =>
          (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply (toU E)))
    unfold realSigmaOn realSigma
    rw [MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_le_comap_of_eq_comp π hπ ?_
    rfl
  have hf : Measurable[MeasurableSpace.comap
      (R ∘ (Subtype.val : RealSpace d p.Lam → Realization d)) inferInstance] f :=
    (measurable_realCellInt D n k 0).mono hle le_rfl
  obtain ⟨G, hG, hfG⟩ := hf.exists_eq_measurable_comp
  let a' : Ω → PDE.Vec d → PDE.Mat d := fun ω x => a ω (x + latticePoint w)
  let b' : ℕ → Ω → PDE.Vec d → PDE.Vec d := fun m ω x => bs m ω (x + latticePoint w)
  have hp : Measurable (fun q : Ω × PDE.Vec d => (q.1, q.2 + latticePoint w)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have henv' : IsRandomEnvironment a' b' :=
    ⟨D.env.1.comp hp, fun m => (D.env.2 m).comp hp⟩
  have hm := Foundations.measurable_restrictField D.env (univ : Set (PDE.Vec d))
  have hm' := Foundations.measurable_restrictField henv' (univ : Set (PDE.Vec d))
  have hlaw := hstat w
  have hshift : (∫ ω, G (restrictField univ (a' ω) (fun m => b' m ω)) ∂P) =
      ∫ ω, G (restrictField univ (a ω) (fun m => bs m ω)) ∂P := by
    rw [← integral_map hm'.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable,
      ← integral_map hm.aemeasurable hG.stronglyMeasurable.aestronglyMeasurable]
    exact congrArg (fun μ => ∫ s, G s ∂μ) hlaw
  have h0 : (fun ω => cellInt bad run a bs n k 0 ω) =ᵐ[P]
      fun ω => G (restrictField univ (a ω) (fun m => bs m ω)) := by
    filter_upwards [D.ae_notMem] with ω hω
    have h := congrFun hfG ⟨realize a bs ω, D.good_space ω hω⟩
    refine Eq.trans ?_ h
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change regRho bad run a bs n ω x ^ k = _
    rw [regRho_of_notMem hω]
  have hw : (fun ω => cellInt bad run a bs n k w ω) =ᵐ[P]
      fun ω => G (restrictField univ (a' ω) (fun m => b' m ω)) := by
    filter_upwards [D.ae_notMem] with ω hω
    have hsp := inRealizationSpace_shift (D.good_space ω hω) w
    have h := congrFun hfG ⟨(realize a bs ω).shift w, hsp⟩
    refine Eq.trans ?_ h
    have hcov := ((D.induction_spec n).h1_state.2.1 w (realize a bs ω)).1
    change cellInt bad run a bs n k w ω =
      ∫ x in cube (latticePoint (0 : Fin d → ℤ)) 1,
        (run.state n ((realize a bs ω).shift w)).fields.rho x ^ k
    rw [hcov]
    change _ = ∫ x in cube (latticePoint (0 : Fin d → ℤ)) 1,
      (run.state n (realize a bs ω)).fields.rho (x + latticePoint w) ^ k
    rw [setIntegral_cube_translate
      (fun x => (run.state n (realize a bs ω)).fields.rho x ^ k) w]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change regRho bad run a bs n ω x ^ k = _
    rw [regRho_of_notMem hω]
  rw [integral_congr_ae hw, integral_congr_ae h0]
  exact hshift

end IsotropicDrift.Cover

end

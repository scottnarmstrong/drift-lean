/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
import IsotropicDrift.Foundations.MainDeduction.Data
import IsotropicDrift.Foundations.MainDeduction.Deduction
import IsotropicDrift.Foundations.MainDeduction.Realization
import IsotropicDrift.Foundations.MainDeduction.Tails
import IsotropicDrift.Foundations.RoughDrift.WellPosed

/-!
# The deduction of Theorem A at fixed scale parameters

The paper, Section 5 with `λ = 1`, and the explicit rate and
the `H¹` source variant of Section 1.  For one choice of the dimensional
constants and of the scales, the output of the internal Theorem B (the reference scalars `σ_n`,
the mean density `ρ̄`, the stage fields, the two random scales and the almost-sure stage bounds)
gives the conclusion of Theorem A: the Dirichlet comparison theorem is applied at stage `n(m)`,
the comparison solution for `-σ_n Δ w = ρ̄ f` is replaced by the solution for `-ā Δ u = f`, and
both random scales are enlarged by one deterministic threshold.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

universe u

namespace IsotropicDrift.HomogInternal

open IsotropicDrift.Construction IsotropicDrift.MainDeduction

variable {d : ℕ}

/-- Solvability and uniqueness of the physical Dirichlet problem with an `L²` source on a
realization of the environment (Section 6, Lemma `l.rough`(i)). -/
private theorem homog_physical_uniquelySolvable (hd : 3 ≤ d) (m : ℕ) {Lam : ℝ} (hLam : 1 ≤ Lam)
    {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d}
    (hReal : InRealizationSpace Lam ⟨a, fun _ => b⟩)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (g : PDE.W1pFunction (triadicCube d m) p) {f : PDE.Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d m))) :
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution (triadicCube d m) a b f u) := by
  refine rough_dirichlet_uniquelySolvable m hLam hReal hp g hf ?_
  intro U ha hM hell hb f' hf' g'
  have hell' : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      1 * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a x) ξ) :=
    hell.mono fun x hx ξ => by simpa only [one_mul] using hx ξ
  have h := Foundations.existsUnique_weakSol (U := U) (c := a) (e := b) (M := Lam) (κ := 1) hd
    (triadicCube_isOpen m) (triadicCube_isBounded m) ha one_pos hM hell' hb hf'
    (F := 0) (fun _ => MemLp.zero) g'
  exact ⟨h.1, fun u v hu hu' hv hv' => (h.2 u v hu hu' hv hv').1⟩

/-- Theorem A with `λ = 1` at fixed scale parameters `S`, from the used outputs of the internal
Theorem B (Section 3): the two random scales with their tails, the stage fields,
the identification of the limit of `σ_n / ρ̄`, and the almost-sure bounds (ii) and (iii).  The
hypothesis `hDir` is the used part of the Dirichlet comparison theorem
(Section 4) at these scales, with the constant `CB` of those bounds.  The
constants `C₁` and `C'` are chosen before the contrast, the probability space and the data. -/
theorem homogenization_at_scales (d : ℕ) (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (CB c C₀ RD : ℝ) (hc : 0 < c) (C : ℝ → ℝ → ℝ)
    (hDir : ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ (Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d),
        InRealizationSpace Lam ⟨a, fun _ => b⟩ →
      ∀ m : ℕ, 1 ≤ m → RD ≤ (3 : ℝ) ^ m →
      ∀ (σ ρbar : ℝ) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d)
        (H : Set (Label d)),
      IsStageData S (S.stage m) σ ρ Dρ h Dh H → 1 / 2 ≤ ρbar → ρbar ≤ 2 →
      StructureBoundsAt S CB a b σ ρ Dρ h Dh H m →
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : PDE.H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
      let stageSol := fun (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh)
          (fun x => ρ x * f x) u
      let compSol := fun (f : PDE.Vec d → ℝ) (w : PDE.H1Function U) =>
        HasBoundaryValues w g ∧
          IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w
      (∀ f : PDE.Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        ((∃ x ∈ closure U, f x ≠ 0) →
          StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f w) ∧ ∀ u w : PDE.H1Function U, stageSol f u → compSol f w →
          lhs u w ≤ ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
              ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)) ∧
      ∀ f : PDE.H1Function U,
        (¬ f.toFun =ᵐ[volume.restrict U] 0 →
          StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f.toFun w) ∧
          ∀ u w : PDE.H1Function U, stageSol f.toFun u → compSol f.toFun w →
          lhs u w ≤ ENNReal.ofReal (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x)))) :
    ∃ C₁ : ℝ, ∃ C' : ℝ → ℝ → ℝ,
    ∀ η : ℝ, 0 < η → η ≤ K.c0 → ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Ellipticity P 1 Lam a →
      ScaleDecomposition P 1 η α a bs → IsDriftLimit P bs b →
    ∀ ρbar ahom : ℝ, 1 / 2 ≤ ρbar → ρbar ≤ 2 → 1 / 4 ≤ ahom →
    ∀ Xbd X : Ω → ℝ, Measurable Xbd → Measurable X → (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) →
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) →
    ∀ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : ℕ → Ω → Set (Label d)),
      (∀ n ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) →
      (∀ n, |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) →
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
        StructureBoundsAt S CB (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
          (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m) →
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureSourceBoundsAt S CB (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
          (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) ρbar m) →
    ∃ Ybd Y : Ω → ℝ, Measurable Ybd ∧ Measurable Y ∧ (∀ ω, 1 ≤ Ybd ω ∧ Ybd ω ≤ Y ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Ybd ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < Y ω} ≤ ENNReal.ofReal (C₁ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        let U := triadicCube d m
        let lhs := fun u w : PDE.H1Function U =>
          ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
        let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
        let SolA := fun (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) =>
          HasBoundaryValues u g ∧ IsWeakSolution U (a ω) (b ω) f u
        let SolH := fun (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) =>
          HasBoundaryValues u g ∧
            IsWeakSolution U (fun _ => ahom • (1 : PDE.Mat d)) 0 f u
        (∀ f : PDE.Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
          UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
          ∀ u w : PDE.H1Function U, SolA f u → SolH f w →
            (Ybd ω ≤ 3 ^ m → (∀ x ∈ closure U, f x = 0) →
              lhs u w ≤ ENNReal.ofReal
                (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
            (Y ω ≤ 3 ^ m →
              lhs u w ≤ ENNReal.ofReal
                  (C' p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
                (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
                  ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
        ∀ f : PDE.H1Function U, Y ω ≤ 3 ^ m →
          UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
          ∀ u w : PDE.H1Function U, SolA f.toFun u → SolH f.toFun w →
            lhs u w ≤ ENNReal.ofReal
                (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
              (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
                ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                  avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x))) := by
  obtain ⟨R₀, C', hDed⟩ := main_deduction_at_realization d hd S CB RD C hDir
  obtain ⟨C₁, hTail⟩ := enlarge_minimal_scales.{u} d R₀ c C₀ hc
  refine ⟨C₁, C', ?_⟩
  intro η hη hηc Lam hL hLη Ω _ P _ a bs b hEnv hEll hScale hLim ρbar ahom hρ₁ hρ₂ ha₁
    Xbd X hmb hmX hord htail σ ρ Dρ h Dh H hStage hRef hBounds hSource
  have hLc : Lam ≤ 1 + K.c0 := hLη.trans (add_le_add_right hηc 1)
  obtain ⟨hmYb, hmY, hordY, htailY⟩ := hTail Ω P Xbd X hmb hmX hord htail
  refine ⟨fun ω => max R₀ (Xbd ω), fun ω => max R₀ (X ω), hmYb, hmY, hordY, htailY, ?_⟩
  intro p s hp hs hs₁
  filter_upwards [ae_limiting_realization hd S.one_lt_alpha hη hEnv hEll hScale hLim,
    hBounds, hSource] with ω hReal hBω hSω
  intro m hm g U lhs dg SolA SolH
  have hp₂ : 2 ≤ ENNReal.ofReal p := by
    have hdd : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith only [hdd, hp])
  obtain ⟨hHolder, hSob⟩ :=
    hDed Lam hL hLc (a ω) (b ω) hReal ρbar ahom (Xbd ω) (X ω) hρ₁ hρ₂ ha₁
      (hord ω).1 (hord ω).2 σ (fun n => ρ n ω) (fun n => Dρ n ω)
      (fun n => h n ω) (fun n => Dh n ω) (fun n => H n ω) (fun n => hStage n ω)
      hRef hBω hSω p s hp hs hs₁ m hm g
      (fun f hf => homog_physical_uniquelySolvable hd m hL hReal hp₂ g hf)
  refine ⟨hHolder, fun f hscale => ?_⟩
  obtain ⟨hA, hH, hEst⟩ := hSob f
  exact ⟨hA, hH, fun u w hu hw => hEst u w hu hw hscale⟩

end IsotropicDrift.HomogInternal

end

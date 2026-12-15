/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MainDeduction.Deduction
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.MainDeduction.EnvironmentScale
import IsotropicDrift.Foundations.MainDeduction.Restoration
import IsotropicDrift.Foundations.MainDeduction.Tails
import IsotropicDrift.Foundations.MainDeduction.Realization
import IsotropicDrift.Foundations.MainDeduction.Data
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import IsotropicDrift.Foundations.Params.Exponents

/-! Deduction of Theorem A, including the explicit rate and the H¹ source
variant (Section 5 and Section 1). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Construction Foundations

universe u

/-- Positivity of the rate in Section 1. -/
theorem mainRate_pos {d : ℕ} (hd : 3 ≤ d) {K : DimensionalConstants d} {α p s : ℝ}
    (hα : 1 < α) (hp : (d : ℝ) < p) (hs : 0 < s) :
    0 < mainRate d (K.tau α) p s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht := K.tau_pos hα
  have hpp := hd'.trans hp
  have h : 0 < 1 - (d : ℝ) / p := sub_pos.mpr ((div_lt_iff₀ hpp).mpr (by rwa [one_mul]))
  refine lt_min (div_pos (mul_pos hs (pow_pos ht _)) (by norm_num)) ?_
  exact div_pos (mul_pos ht h) (mul_pos (by norm_num) hd')

/-- The rate for Hölder exponent s ≤ 1 also works in the zero-source estimate
(Section 1). -/
theorem mainRate_le_at_one (d : ℕ) (τ p s : ℝ) (hs : s ≤ 1) :
    mainRate d τ p s ≤ mainRate d τ p 1 := by
  apply min_le_min_right
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg τ)) (by norm_num)

/-- Theorem A from the internal Theorem B and the finite-stage Dirichlet
comparison at common parameters (Section 5).
The input hB is Theorem B's used output (Section 3).
The input hDir is the used conclusion of Section 4.
The input hRough is the Dirichlet clause of Section 6. -/
theorem main_deduction (d : ℕ) (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (η₀ CB c C₀ RD : ℝ) (hc : 0 < c) (hη₀ : η₀ ≤ K.c0)
    (C : ℝ → ℝ → ℝ)
    (hDir : ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ (Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ (a : Vec d → Mat d) (b : Vec d → Vec d), InRealizationSpace Lam ⟨a, fun _ => b⟩ →
      ∀ m : ℕ, 1 ≤ m → RD ≤ (3 : ℝ) ^ m →
      ∀ (σ ρbar : ℝ) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d) (H : Set (Label d)),
      IsStageData S (S.stage m) σ ρ Dρ h Dh H → 1 / 2 ≤ ρbar → ρbar ≤ 2 →
      StructureBoundsAt S CB a b σ ρ Dρ h Dh H m →
      ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let stageSol := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh)
          (fun x => ρ x * f x) u
      let compSol := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧ IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        ((∃ x ∈ closure U, f x ≠ 0) → StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f w) ∧ ∀ u w : H1Function U, stageSol f u → compSol f w →
          lhs u w ≤ ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
              ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)) ∧
      ∀ f : H1Function U,
        (¬ f.toFun =ᵐ[volume.restrict U] 0 → StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f.toFun w) ∧ ∀ u w : H1Function U, stageSol f.toFun u → compSol f.toFun w →
          lhs u w ≤ ENNReal.ofReal (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))))
    (hB : ∀ Lam η : ℝ, 1 ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ 1 + η →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
        ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs → IsDriftLimit P bs b →
      ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧
        (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → Vec d → ℝ) (Dρ : ℕ → Ω → Vec d → Vec d)
        (h : ℕ → Ω → Vec d → Mat d) (Dh : ℕ → Ω → Fin d → Fin d → Vec d → Vec d)
        (H : ℕ → Ω → Set (Label d)),
        (∀ n ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) ∧
        (∀ n, |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
          let n := S.stage m
          StructureBoundsAt S CB (a ω) (b ω) (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω) m) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
          let n := S.stage m
          StructureSourceBoundsAt S CB (a ω) (b ω) (σ n) (ρ n ω) (Dρ n ω)
            (h n ω) (Dh n ω) (H n ω) ρbar m))
    (hRough : ∀ (m : ℕ) {a : Vec d → Mat d} {b : Vec d → Vec d} {M : ℝ},
      let U := triadicCube d m
      AEStronglyMeasurable a (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d, vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      (∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) →
      ∀ (f : Vec d → ℝ), MemLp f 2 (volume.restrict U) → ∀ g : H1Function U,
      (∃ u : H1Function U, SameTrace u g ∧ IsWeakSol U a b f 0 u) ∧
      ∀ u v : H1Function U, SameTrace u g → IsWeakSol U a b f 0 u →
        SameTrace v g → IsWeakSol U a b f 0 v →
        u.toFun =ᵐ[volume.restrict U] v.toFun) :
    ∃ C₁ : ℝ, ∃ C' : ℝ → ℝ → ℝ,
      ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
        ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs → IsDriftLimit P bs b →
      ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧
        (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₁ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let SolA := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (a ω) (b ω) f u
      let SolH := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧ IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f w
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
        ∀ u uhom : H1Function U, SolA f u → SolH f uhom →
          (Xbd ω ≤ (3 : ℝ) ^ m → (∀ x ∈ closure U, f x = 0) →
            lhs u uhom ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
          (X ω ≤ (3 : ℝ) ^ m →
            lhs u uhom ≤ ENNReal.ofReal (C' p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
              (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f +
                ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
      ∀ f : H1Function U, UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
        ∀ u uhom : H1Function U, SolA f.toFun u → SolH f.toFun uhom →
        X ω ≤ (3 : ℝ) ^ m →
          lhs u uhom ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))) := by
  obtain ⟨R₀, C', hDed⟩ := main_deduction_at_realization d hd S CB RD C hDir
  obtain ⟨C₁, hTail⟩ := enlarge_minimal_scales.{u} d R₀ c C₀ hc
  refine ⟨C₁, C', ?_⟩
  intro lam Lam η hlam hlamLam hη hη' hLam Ω _ P _ a bs b hEnv hStat hEll hScale hSymm hLim
  let A := fun ω x => lam⁻¹ • a ω x
  let B := fun m ω x => lam⁻¹ • bs m ω x
  let b' := fun ω x => lam⁻¹ • b ω x
  have hL : 1 ≤ Lam / lam := (le_div_iff₀ hlam).mpr (by rwa [one_mul])
  have hL' : Lam / lam ≤ 1 + η := (div_le_iff₀ hlam).mpr hLam
  have hL₀ : Lam / lam ≤ 1 + K.c0 := hL'.trans (add_le_add_right (hη'.trans hη₀) 1)
  obtain ⟨hEnv', hStat', hEll', hScale', hSymm', hLim'⟩ :=
    environment_normalized hlam hlamLam hEnv hStat hEll hScale hSymm hLim
  obtain ⟨rbar, ā, hr₁, hr₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
    σ, ρ, Dρ, h, Dh, H, hS, hRef, hBounds, hSrc⟩ :=
      hB (Lam / lam) η hL hη hη' hL' Ω P A B b' hEnv' hStat' hEll' hScale' hSymm' hLim'
  have ha₁' : lam / 4 ≤ lam * ā := by
    simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ha₁ hlam.le
  have ha₂' : lam * ā ≤ 4 * Lam :=
    (mul_le_mul_of_nonneg_left ha₂ hlam.le).trans (by
      rw [mul_comm lam 4]
      exact mul_le_mul_of_nonneg_left hlamLam (by norm_num))
  obtain ⟨hmYb, hmY, hordY, htailY⟩ := hTail Ω P Xbd X hmb hmX hord htail
  refine ⟨lam * ā, ha₁', ha₂', (fun ω => max R₀ (Xbd ω)), (fun ω => max R₀ (X ω)),
    hmYb, hmY, hordY, htailY, ?_⟩
  intro p s hp hs hs₁
  filter_upwards [ae_limiting_realization hd S.one_lt_alpha hη hEnv' hEll' hScale' hLim',
    hBounds, hSrc] with ω hReal hBω hSrcω
  intro m hm g U lhs dg SolA SolH
  have hp₂ : 2 ≤ ENNReal.ofReal p := by
    have hdd : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith only [hdd, hp])
  have hR (f : Vec d → ℝ) (hf : MemLp f 2 (volume.restrict U)) :=
    rough_dirichlet_uniquelySolvable m hL hReal hp₂ g hf (hRough m)
  obtain ⟨hHolder, hSob⟩ :=
    hDed (Lam / lam) hL hL₀ (A ω) (b' ω) hReal rbar ā (Xbd ω) (X ω) hr₁ hr₂ ha₁
      (hord ω).1 (hord ω).2 σ (fun n => ρ n ω) (fun n => Dρ n ω)
      (fun n => h n ω) (fun n => Dh n ω) (fun n => H n ω) (fun n => hS n ω)
      hRef hBω hSrcω p s hp hs hs₁ m hm g hR
  have hfac : 0 ≤ lam⁻¹ := (inv_pos.mpr hlam).le
  have hn (V : Set (Vec d)) (f : Vec d → ℝ) :
      avgLpNorm 2 V (fun x => lam⁻¹ * f x) = ENNReal.ofReal lam⁻¹ * avgLpNorm 2 V f := by
    rw [avgLpNorm_const_mul, abs_of_nonneg hfac]
  have hsemin (V : Set (Vec d)) (f : Vec d → ℝ) :
      holderSeminorm V s (fun x => lam⁻¹ * f x) =
        ENNReal.ofReal lam⁻¹ * holderSeminorm V s f := by
    rw [holderSeminorm_const_mul, abs_of_nonneg hfac]
  have hcombine (v : ℝ) (F : ℝ≥0∞) :
      ENNReal.ofReal v * (ENNReal.ofReal lam⁻¹ * F) = ENNReal.ofReal (lam⁻¹ * v) * F := by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal v), ← ENNReal.ofReal_mul hfac]
  constructor
  · intro f hf
    let f' := fun x => lam⁻¹ * f x
    have hf' : holderSeminorm (closure U) s f' < ⊤ := by
      change holderSeminorm (closure U) s (fun x => lam⁻¹ * f x) < ⊤
      rw [hsemin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
    obtain ⟨_, _, eA, eH, esA, esH⟩ := dirichlet_normalized hlam hlamLam ha₁ ha₂ (a ω) (b ω) g f
    obtain ⟨hsA, hsH, hEst⟩ := hHolder f' hf'
    refine ⟨esA.mpr hsA, esH.mpr hsH, fun u v hu hv => ?_⟩
    obtain ⟨hbd, hsrc⟩ := hEst u v ((eA u).mp hu) ((eH v).mp hv)
    refine ⟨fun hsc hzero => hbd hsc (fun x hx => by simp only [f', hzero x hx, mul_zero]),
      fun hsc => ?_⟩
    have he := hsrc hsc
    simpa only [f', hn, hsemin, hcombine] using he
  · intro f
    let F : H1Function U := lam⁻¹ • f
    obtain ⟨_, _, eA, eH, esA, esH⟩ := dirichlet_normalized hlam hlamLam ha₁ ha₂ (a ω) (b ω) g f.toFun
    obtain ⟨hsA, hsH, hEst⟩ := hSob F
    refine ⟨esA.mpr hsA, esH.mpr hsH, fun u v hu hv hsc => ?_⟩
    have he := hEst u v ((eA u).mp hu) ((eH v).mp hv) hsc
    obtain ⟨_, _, hF, hgrad⟩ := source_norms_normalized hlam U 1 f.toFun f
    change F.toFun = _ at hF
    change avgLpNorm 2 U (fun x => vecEuclideanNorm (F.grad x)) = _ at hgrad
    change lhs u v ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
      (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U F.toFun +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
          avgLpNorm 2 U (fun x => vecEuclideanNorm (F.grad x))) at he
    simpa only [hF, hgrad, hn, hcombine] using he

end IsotropicDrift.MainDeduction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.MainDeduction.Stage
import IsotropicDrift.Foundations.MainDeduction.Comparison
import IsotropicDrift.Foundations.MainDeduction.Correction
import IsotropicDrift.Foundations.MainDeduction.Solvability
import IsotropicDrift.Foundations.MainDeduction.Gauge
import IsotropicDrift.Foundations.MainDeduction.Data
import Mathlib.MeasureTheory.Measure.Module

/-! The normalized deduction on each realization (Section 5).
Theorem B and the finite-stage comparison supply the stage bounds and the
comparison estimates at the same scale parameters. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE Construction

variable {d : ℕ}

private theorem scalar_source_zero {U : Set (Vec d)} {s : ℝ} {f : Vec d → ℝ}
    (hf : ∀ x ∈ closure U, f x = 0) :
    holderSeminorm U s f = 0 := by
  unfold holderSeminorm
  refine le_antisymm (iSup_le fun x => iSup_le fun hx => iSup_le fun y =>
    iSup_le fun hy => iSup_le fun _ => ?_) bot_le
  rw [hf x (subset_closure hx), hf y (subset_closure hy), sub_self, abs_zero, zero_div,
    ENNReal.ofReal_zero]

private theorem avg_zero_of_ae_zero {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : f =ᵐ[volume.restrict U] 0) :
    avgLpNorm 2 U f = 0 := by
  rw [show avgLpNorm 2 U f = avgLpNorm 2 U 0 from
    eLpNorm_congr_ae (Measure.ae_smul_measure hf (volume U)⁻¹)]
  exact eLpNorm_zero

/-- Realization-wise deduction of the normalized estimates and solvability of
Theorem A, including the H¹ source variant. The inputs named hStage, hRef,
hBounds and hSourceBounds are Theorem B (Section 3). The input
hDir is the portion of Dirichlet comparison used here (Section 4);
hRough is the rough Dirichlet solvability conclusion (Section 6).
The deterministic threshold R₀ is applied to both original minimal scales. -/
theorem main_deduction_at_realization (d : ℕ) (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (CB RD : ℝ) (C : ℝ → ℝ → ℝ)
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
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x)))) :
    ∃ R₀ : ℝ, ∃ C' : ℝ → ℝ → ℝ,
      ∀ (Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ (a : Vec d → Mat d) (b : Vec d → Vec d), InRealizationSpace Lam ⟨a, fun _ => b⟩ →
      ∀ (ρbar ahom Xbd X : ℝ), 1 / 2 ≤ ρbar → ρbar ≤ 2 → 1 / 4 ≤ ahom →
      1 ≤ Xbd → Xbd ≤ X →
      ∀ (σ : ℕ → ℝ) (ρ : ℕ → Vec d → ℝ) (Dρ : ℕ → Vec d → Vec d)
        (h : ℕ → Vec d → Mat d) (Dh : ℕ → Fin d → Fin d → Vec d → Vec d) (H : ℕ → Set (Label d)),
      (∀ n, IsStageData S n (σ n) (ρ n) (Dρ n) (h n) (Dh n) (H n)) →
      (∀ n, |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) →
      (∀ m : ℕ, 1 ≤ m → Xbd ≤ (3 : ℝ) ^ m →
        let n := S.stage m
        StructureBoundsAt S CB a b (σ n) (ρ n) (Dρ n) (h n) (Dh n) (H n) m) →
      (∀ m : ℕ, 1 ≤ m → X ≤ (3 : ℝ) ^ m →
        let n := S.stage m
        StructureSourceBoundsAt S CB a b (σ n) (ρ n) (Dρ n) (h n) (Dh n) (H n) ρbar m) →
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ m : ℕ, 1 ≤ m → ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let SolA := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U a b f u
      let SolH := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧ IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f w
      (∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) → UniquelySolvable (SolA f)) →
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
        ∀ u uhom : H1Function U, SolA f u → SolH f uhom →
          (max R₀ Xbd ≤ (3 : ℝ) ^ m → (∀ x ∈ closure U, f x = 0) →
            lhs u uhom ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
          (max R₀ X ≤ (3 : ℝ) ^ m →
            lhs u uhom ≤ ENNReal.ofReal (C' p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
              (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
                ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
      ∀ f : H1Function U, UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
        ∀ u uhom : H1Function U, SolA f.toFun u → SolH f.toFun uhom →
        max R₀ X ≤ (3 : ℝ) ^ m →
          lhs u uhom ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))) := by
  obtain ⟨Rstage, hstage⟩ := stage_bounds S
  obtain ⟨D, hD, hCorr⟩ := correction_bound d (by omega)
  refine ⟨max RD Rstage, fun p s => max (C p s) 0 + D, ?_⟩
  intro Lam hLam hLam' a b hReal ρbar ahom Xbd X hρ₁ hρ₂ hahom _ hXX σ ρ Dρ h Dh H hStage hRef hBounds
    hSourceBounds p s hp hs hs₁ m hm g U lhs dg SolA SolH hRough
  let n := S.stage m
  let R : ℝ := 3 ^ m
  have hU := triadicCube_isOpen (d := d) m
  have hUB := triadicCube_isBounded (d := d) m
  have hV := (triadicCube_lt_top (d := d) m).ne
  have hp₂ : 2 ≤ ENNReal.ofReal p := by
    have hdd : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith only [hdd, hp])
  have hpos : 0 < ahom := by linarith only [hahom]
  have hσ : 1 / 2 ≤ σ n := (hStage n).1
  have hσpos : 0 < σ n := by linarith only [hσ]
  have hρ := (hStage n).2.2.2.2.1
  have hskew := (hStage n).2.2.2.2.2.1
  have hh := (hStage n).2.2.2.2.2.2.1
  have hμ : volume.restrict U ≤ volume.restrict (closure U) :=
    Measure.restrict_mono_set _ subset_closure
  have hG {f : Vec d → ℝ} {u : H1Function U} (hu : SolA f u) :
      IsWeakSolution U (gaugedCoeff a (ρ n) (h n)) (gaugedDrift a b (ρ n) (Dρ n) (Dh n))
        (fun x => ρ n x * f x) u :=
    weakSolution_gauge hd hU hUB.isCompact_closure hV hLam
      (hReal.1.mono_measure Measure.restrict_le_self)
      (ae_restrict_of_ae hReal.2.1) (fun i =>
        (hReal.2.2 0 _ hUB.isCompact_closure i).mono_measure hμ)
      hρ hh hskew hu.2
  have hH {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) : UniquelySolvable (SolH f) :=
    constant_dirichlet_uniquelySolvable hd hU hUB hV hp₂ g hf hpos
  have happly (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
      (hRD : RD ≤ R) (hb : Xbd ≤ R) :=
    hDir p t hp ht ht₁ Lam hLam hLam' a b hReal m hm hRD
      (σ n) ρbar (ρ n) (Dρ n) (h n) (Dh n) (H n)
      (hStage n) hρ₁ hρ₂ (hBounds m hm hb) g
  have bound (t : ℝ) (ht : t ≤ 1) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U))
      {u w uhom : H1Function U} (hhu : SolH f uhom) (hw : HasBoundaryValues w g)
      (hws : IsWeakSolution U (fun _ => σ n • (1 : Mat d)) 0 (fun x => ρbar * f x) w)
      (hmin : Rstage ≤ R) (B : ℝ≥0∞)
      (hest : lhs u w ≤ ENNReal.ofReal (C p t * (3 : ℝ) ^ (-(mainRate d (K.tau α) p t * m))) *
        (B + ENNReal.ofReal R * avgLpNorm 2 U f)) :
      lhs u uhom ≤ ENNReal.ofReal ((max (C p t) 0 + D) *
          (3 : ℝ) ^ (-(mainRate d (K.tau α) p t * m))) *
        (B + ENNReal.ofReal R * avgLpNorm 2 U f) := by
    apply comparison_add_correction (mainRate_le_quarter S.one_lt_alpha ht) (le_max_right _ _)
      hD.le u w uhom f B _ (hCorr S m (hstage m hmin).2.2.1
        hσ hρ₁ hρ₂ hahom (hRef n) hf hw hhu.1 hws hhu.2)
    exact hest.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) _)
  constructor
  · intro f hf
    have hf₂ := memLp_of_holder_cube m hs hf
    refine ⟨hRough f hf₂, hH hf₂, fun u uhom hu hhu => ⟨?_, ?_⟩⟩
    · intro hscale hz
      have hscale' := max_le_iff.mp hscale
      have hzU : f =ᵐ[volume.restrict U] 0 := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        exact hz x (subset_closure hx)
      have hzero : holderSeminorm (closure U) 1 (0 : Vec d → ℝ) < ⊤ := by
        simp [holderSeminorm]
      obtain ⟨⟨w, hw, hws⟩, hest⟩ :=
        (happly 1 one_pos le_rfl (le_max_left RD Rstage |>.trans hscale'.1) hscale'.2).1 0 hzero
          (by simp)
      have hzGauge : (fun x => ρ n x * f x) =ᵐ[volume.restrict U] (fun x => ρ n x * (0 : Vec d → ℝ) x) :=
        hzU.mono fun x hx => congrArg (fun z => ρ n x * z) hx
      have h1 := hest u w ⟨hu.1, weakSolution_source_congr hzGauge (hG hu)⟩ ⟨hw, hws⟩
      have hsrc₀ : (fun x => ρbar * (0 : Vec d → ℝ) x) =ᵐ[volume.restrict U]
          (fun x => ρbar * f x) := hzU.symm.mono fun x hx => congrArg (fun z => ρbar * z) hx
      have he := comparison_eq_of_source_zero hd hU hUB hV hp₂ hzU hσpos hpos hw hhu.1
        (weakSolution_source_congr hsrc₀ hws) hhu.2
      have hl : lhs u w = lhs u uhom := by
        change ENNReal.ofReal R⁻¹ * _ = ENNReal.ofReal R⁻¹ * _
        apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal R⁻¹ * z)
        exact eLpNorm_congr_ae (Measure.ae_smul_measure
          (he.mono fun x hx => congrArg (fun v => u.toFun x - v) hx) (volume U)⁻¹)
      have hnorm := avg_zero_of_ae_zero (EventuallyEq.rfl : (0 : Vec d → ℝ) =ᵐ[volume.restrict U] 0)
      have hsemin : holderSeminorm U 1 (0 : Vec d → ℝ) = 0 := scalar_source_zero (by simp)
      change lhs u w ≤ ENNReal.ofReal (C p 1 * (3 : ℝ) ^
        (-(mainRate d (K.tau α) p 1 * m))) *
        (dg + ENNReal.ofReal R * avgLpNorm 2 U 0 +
          ENNReal.ofReal ((3 : ℝ) ^ ((1 + 1) * (m : ℝ))) * holderSeminorm U 1 0) at h1
      rw [hl, hnorm, hsemin, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
          (le_add_of_nonneg_right hD.le)) (by positivity))) _)
    · intro hscale
      have hscale' := max_le_iff.mp hscale
      obtain ⟨⟨w, hw, hws⟩, hest⟩ :=
        (happly s hs hs₁ (le_max_left RD Rstage |>.trans hscale'.1) (hXX.trans hscale'.2)).1
          f hf (fun _ => hSourceBounds m hm hscale'.2)
      have h1 := hest u w ⟨hu.1, hG hu⟩ ⟨hw, hws⟩
      simpa only [add_right_comm] using
        bound s hs₁ hf₂ (u := u) hhu hw hws (le_max_right RD Rstage |>.trans hscale'.1)
          (dg + ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)
          (by simpa only [add_right_comm] using h1)
  · intro f
    refine ⟨hRough f.toFun f.memL2, hH f.memL2, fun u uhom hu huH hscale => ?_⟩
    have hscale' := max_le_iff.mp hscale
    obtain ⟨⟨w, hw, hws⟩, hest⟩ :=
      (happly 1 one_pos le_rfl (le_max_left RD Rstage |>.trans hscale'.1) (hXX.trans hscale'.2)).2
        f (fun _ => hSourceBounds m hm hscale'.2)
    have h1 := hest u w ⟨hu.1, hG hu⟩ ⟨hw, hws⟩
    simpa only [add_right_comm] using
      bound 1 le_rfl f.memL2 (u := u) huH hw hws (le_max_right RD Rstage |>.trans hscale'.1)
        (dg + ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
          avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x)))
        (by simpa only [add_right_comm] using h1)

end IsotropicDrift.MainDeduction

end

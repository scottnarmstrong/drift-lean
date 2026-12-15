/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.DirichletCore.CoefficientBounds
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Stage structure bounds on the comparison cube

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem cube_subset_double (R : ℝ) (hR : 0 < R) :
    cube (0 : Vec d) R ⊆ cube (0 : Vec d) (2 * R) := by
  intro x hx i hi
  obtain ⟨hl, hh⟩ := hx i hi
  exact ⟨by linarith only [hl, hR], by linarith only [hh, hR]⟩

private theorem raw_balls_subset_plateaux {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) : ballUnion 1.60 H ⊆ fillBalls H 3.20 := by
  intro x hx
  obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hx
  have hr := (hH.1.1 β hβ).1
  have hc : 1 ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
  have hB := mul_le_mul_of_nonneg_right hc hr.le
  change vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius)
  have he : vecEuclideanNorm (x - β.center) < 1.60 * β.radius := hb
  linarith only [he, hr, hB]

/-- The coefficient comparisons needed for the cut fill, and the constitutive
hypotheses for the translated-grid estimate, follow from t.structure(ii) at
the comparison cube. The excess is tested only on cubes avoiding the cover. -/
theorem constitutiveHyp_of_structureBounds (p : ConstructionParams d)
    {C σ : ℝ} {a h : Vec d → Mat d} {b Dρ : Vec d → Vec d} {ρ : Vec d → ℝ}
    {Dh : Fin d → Fin d → Vec d → Vec d} {H : Set (Label d)} {B : Set (Vec d)} (m : ℕ)
    (hH : IsAdmissibleHierarchy p.S (p.S.stage m) H)
    (hσ : 1 / 2 ≤ σ) (hσ₂ : σ ≤ 2)
    (hρ₀ : ∀ x, 0 < ρ x) (hBmeas : MeasurableSet B)
    (hStruct : StructureBounds p.S C a b (p.S.stage m) σ ρ Dρ h Dh H m B)
    {κ M : ℝ} (hκ : 0 < κ) :
    let N := p.S.stage m
    let R : ℝ := 3 ^ m
    let U := triadicCube d m
    let l := p.S.r N
    let c := gaugedCoeff a ρ h
    let lam := (3 : ℝ) ^ (-(p.K.delta p.α * m))
    let ε := (3 : ℝ) ^ (-(p.K.tau p.α * m / 2))
    AEStronglyMeasurable c (volume.restrict U) →
    RoughDrift.IsBoundedCoercive c U κ M →
    (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      ρ x * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v)) →
    8 * l ≤ R → 22 * uStar H U < l →
    ConstitutiveHyp p N H 0 R l σ lam ε c (U ∩ closure B) ∧
    (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * Real.sqrt (vecDot v (matVecMul (symmPart (c x)) v))) ∧ OpNormLe (symmPart (c x)) 2) ∧
    (∀ᵐ x ∂volume.restrict (U \ B), ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v)) := by
  intro N R U l c lam ε hc hC hFloor hl hup
  obtain ⟨hOff, hρ, hExcess, _⟩ := hStruct
  have hR : 0 < R := by dsimp only [R]; positivity
  have hUU : U ⊆ cube (0 : Vec d) (2 * R) := cube_subset_double R hR
  have hOffU : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H),
      OpNormLe (c x - 1) p.K.cEff := by
    filter_upwards [ae_restrict_of_ae hOff,
      ae_restrict_mem ((PoincareForms.isOpen_cube (0 : Vec d) R).measurableSet.diff
        (isOpen_biUnion (fun β (_ : β ∈ H) => isOpen_eBall β.center _)).measurableSet)]
      with x hx hU
    exact hx ⟨hUU hU.1, hU.2⟩
  have hfU : ∀ᵐ x ∂volume.restrict (U \ B), ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v) := by
    have hB (x : Vec d) (hx : x ∈ U \ B) : lam ≤ ρ x := by
      have hh := inv_le_density_of_add_inv_le (hρ₀ x) (hρ x ⟨hUU hx.1, hx.2⟩)
      simpa only [lam, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] using hh
    have hP : ∀ᵐ x ∂volume.restrict (U \ B), x ∈ U \ B :=
      ae_restrict_mem ((PoincareForms.isOpen_cube (0 : Vec d) R).measurableSet.diff hBmeas)
    filter_upwards [hP, ae_mono (Measure.restrict_mono_set volume sdiff_subset) hFloor] with x hx hfx v
    exact (mul_le_mul_of_nonneg_right (hB x hx) (vecNormSq_nonneg _)).trans (hfx v)
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hδ : 0 ≤ p.K.delta p.α := by rw [p.K.delta_eq]; positivity
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hlam₁ : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (mul_nonneg hδ (Nat.cast_nonneg _)))
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (div_nonneg (mul_nonneg hτ.le (Nat.cast_nonneg _)) (by norm_num)))
  refine ⟨?_, ?_, hfU⟩
  · refine ⟨⟨p.S.m N, rfl⟩, hl, hσ, hσ₂, hlam, hlam₁, hε, hε₁, hH, hup, hc,
      ⟨M, hC.bound⟩, ⟨κ, hκ, hC.coercive.mono fun _ hx v => (hx v).trans_eq
        (vecDot_symmPart_matVecMul _ _).symm⟩, ?_, ⟨closure B, isClosed_closure, rfl⟩, ?_⟩
    · exact hOffU.mono fun x hx v => (hx v).trans
        (mul_le_mul_of_nonneg_right (by linarith only [p.K.cEff_pos]) (vecEuclideanNorm_nonneg _))
    · intro y hQU hQZ _
      have hQUB : cube (latticePoint y) l ⊆ U \ B := by
        intro x hx
        refine ⟨hQU hx, fun hb => disjoint_left.mp hQZ hx ⟨hQU hx, subset_closure hb⟩⟩
      exact ⟨ae_mono (Measure.restrict_mono_set volume hQUB) hfU,
        hExcess y (fun x hx => ⟨hUU (hQUB hx).1, (hQUB hx).2⟩)⟩
  · have hsub : U \ fillBalls H 3.20 ⊆ U \ ballUnion 1.60 H :=
      fun x hx => ⟨hx.1, fun h => hx.2 (raw_balls_subset_plateaux hH h)⟩
    have ho : ∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20), OpNormLe (c x - 1) p.K.cEff :=
      ae_mono (Measure.restrict_mono_set volume hsub) hOffU
    exact ho.mono fun _ h => coefficient_off_plateaux h

end IsotropicDrift.Foundations.DirichletCore

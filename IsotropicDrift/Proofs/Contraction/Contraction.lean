/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Contraction.Step
import IsotropicDrift.Proofs.Contraction.Iteration
import IsotropicDrift.Proofs.Contraction.Representative
import IsotropicDrift.Proofs.Contraction.Subadditivity
import IsotropicDrift.Proofs.Contraction.ChildLaws
import IsotropicDrift.Proofs.Contraction.Balanced
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Contraction for the coefficient field

The deficit decreases along each triadic residue class. The reference
scalar is set at the larger index as in Section 10.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder

universe u

namespace IsotropicDrift.Construction

open Foundations
open IsotropicDrift.Proofs.Contraction

/-- Theorem `t.contraction` (Section 4), with the threshold `c₀ ≤ c(d)`
(Section 10). "Stationary, invariant in law, unit range" for `a`
alone is (A1), (A4) and the independence part of (A3) at `m = 0` with all `b_m = 0`. -/
theorem contraction (d : ℕ) (hd : 3 ≤ d) :
    ∃ γA C cthr : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ 0 < cthr ∧
    ∀ c0 : ℝ, 0 ≤ c0 → c0 ≤ cthr →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d),
      Measurable (Function.uncurry a) →
      Stationarity P a (fun _ _ _ => 0) →
      SignedPermutationSymmetry P a (fun _ _ _ => 0) →
      (∀ U V : Set (PDE.Vec d), IsOpen U → IsOpen V →
        (∃ r : ℝ, 1 < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) →
        Indep (fieldSigma a (fun _ _ _ => 0) 0 U) (fieldSigma a (fun _ _ _ => 0) 0 V) P) →
      Ellipticity P 1 (1 + c0) a →
    ∀ m m' : ℕ, m ≤ m' →
      ∃ (X : Mat2 d) (σ : ℝ), IsMeanCoarseGrained P (triadicCube d m) a X ∧
        IsMeanReferenceScalar P (triadicCube d m') a σ ∧
        matrixExcess X σ ≤ C * (3 : ℝ) ^ (-(γA * m)) * Real.sqrt c0 := by
  have hd' : 0 < d := by omega
  obtain ⟨C₁, k, cthr, hC₁, hk, hthr, hthr₁, hthr₀, hstep⟩ :=
    exists_unperforated_deficit_step d hd
  let ν := 1 / (4 * C₁)
  have hCpos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hνpos : 0 < ν := by positivity
  have hνle : ν ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity : 0 < 4 * C₁)).mpr (by linarith only [hC₁])
  obtain ⟨γA, hγpos, hγle, hdecay⟩ :=
    exists_deficit_decay_rate k hk (q := 1 - ν)
      (by linarith only [hνle]) (by linarith only [hνpos])
  refine ⟨γA, 4, cthr, hγpos, hγle, hthr, ?_⟩
  intro c0 hc₀ hct Ω _ P _ a ham hstat hsym hind hell m m' hmm'
  have hc₁ : c0 ≤ 1 := hct.trans (hthr₁.trans (by norm_num))
  obtain ⟨c, hcm, hac, he⟩ := exists_elliptic_representative hc₀ ham hell
  have hstat' := stationarity_congr hstat hac
  have hsym' := signedPermutationSymmetry_congr hsym hac
  let hc (j : ℕ) := cube_cgData hcm he 0 ((3 : ℝ) ^ j)
  let A (j : ℕ) (ω : Ω) := coarseGrainedMatrix (triadicCube d j) (c ω) (hc j ω)
  let M (j : ℕ) := expectedMatrix (A j) P
  have hint (j : ℕ) : ∀ i l, Integrable (fun ω => A j ω i l) P :=
    integrable_coarseGrainedMatrix_cube hcm hc₀ hc₁ he 0 (by positivity) (hc j)
  have hmean (j : ℕ) : IsMeanCoarseGrained P (triadicCube d j) a (M j) := by
    refine ⟨A j, hac.mono fun ω hω => ?_, hint j, rfl⟩
    rw [← hω]
    exact (coarseGrainedMatrix_spec (hc j ω)).1
  have hmono : Antitone M := expected_triadic_antitone hcm hstat' hc₀ hc₁ he
  have hblocks (j : ℕ) : ∃ α β μ : ℝ, M j = scalarBlocks α β μ :=
    expected_cube_scalarBlocks hcm hsym' (3 ^ j) (hc j)
  choose α β μ hM using hblocks
  have hMb (j : ℕ) : (scalarBlocks (d := d) (α j) (β j) (μ j)).PosDef ∧
      SwapBound (scalarBlocks (d := d) (α j) (β j) (μ j)) ∧ α j ≤ 1 + c0 ∧ β j ≤ 1 :=
    expected_cube_bounds hd' hc₀ he (by positivity) (hc j) (hint j) (hM j)
  let σ := Real.sqrt (α m' / β m')
  obtain ⟨href, hσlo, hσhi, hNorm⟩ := reference_scalar_normalized_one_le hd'
    (hMb m').1 (hMb m').2.1 (hMb m').2.2.1 (hMb m').2.2.2
  have hRef : IsMeanReferenceScalar P (triadicCube d m') a σ :=
    ⟨M m', hmean m', (hM m').symm ▸ href⟩
  have hσ : σ ∈ Icc (1 / 2 : ℝ) 2 := ⟨(by norm_num : (1 / 2 : ℝ) ≤ 1).trans hσlo,
    hσhi.trans (by linarith only [hc₁])⟩
  let D (t : Bool) (j : ℕ) := deficit (α j) (β j) (μ j) σ (deficitSign t)
  let F (j : ℕ) := D false j + D true j
  have hdef (j : ℕ) (hj : j ≤ m') :
      0 ≤ D false j ∧ 0 ≤ D true j ∧ F j ≤ 2 * c0 ∧
        deficitT (α j) (β j) σ ^ 2 ≤ D false j * D true j ∧ matrixExcess (M j) σ ≤ F j := by
    have hN := normalized_mono (σ := σ) (hmono hj)
    rw [hM m', hM j] at hN
    rw [hM j]
    exact deficit_bounds hd' hσlo hσhi (hMb j).2.2.1 (hMb j).2.2.2 (hMb j).1
      (hNorm.trans hN)
  refine ⟨M m, σ, hmean m, hRef, ?_⟩
  rcases hc₀.eq_or_lt with hc | hc
  · have hEx := (hdef m hmm').2.2.2.2.trans (hdef m hmm').2.2.1
    rw [← hc, mul_zero] at hEx
    simpa only [← hc, Real.sqrt_zero, mul_zero] using hEx
  have h8 : 8 * c0 ≤ ν := by
    have h32 : 0 < 32 * C₁ := by positivity
    have hx : c0 * (32 * C₁) ≤ 1 :=
      (le_div_iff₀ h32).mp (by simpa only [one_div] using hct.trans hthr₀)
    exact (le_div_iff₀ (by positivity : 0 < 4 * C₁)).mpr (by linarith only [hx])
  have hrec (t : Bool) (j : ℕ) (hj : j + k ≤ m') :
      D t (j + k) ≤ (1 - ν) * D t j := by
    have hraw := hstep c0 hc hct P a c hac hstat' hsym' hind he hcm j σ t hσ
      (α j) (β j) (μ j) (α (j + k)) (β (j + k)) (μ (j + k)) (hM j) (hM (j + k))
    obtain ⟨hp, hn, hsum, hT, _⟩ := hdef j (by omega)
    cases t
    · exact deficit_step_le hp hT hsum h8 hraw
    · exact deficit_step_le hn (by rwa [mul_comm]) (by rwa [add_comm]) h8 hraw
  have hF (j : ℕ) (hj : j + k ≤ m') : F (j + k) ≤ (1 - ν) * F j := by
    dsimp only [F]
    rw [mul_add]
    exact add_le_add (hrec false j hj) (hrec true j hj)
  have hrate := hdecay F (2 * c0) (by positivity) m'
    (fun j hj => (hdef j hj).2.2.1) hF m hmm'
  have hsqrt : c0 ≤ Real.sqrt c0 := by
    have h := Real.sqrt_le_sqrt hc₁
    rw [Real.sqrt_one] at h
    calc
      c0 = (Real.sqrt c0) ^ 2 := (Real.sq_sqrt hc₀).symm
      _ ≤ Real.sqrt c0 := by
        rw [sq]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h
  calc
    matrixExcess (M m) σ ≤ F m := (hdef m hmm').2.2.2.2
    _ ≤ 2 * (3 : ℝ) ^ (-(γA * m)) * (2 * c0) := hrate
    _ = 4 * (3 : ℝ) ^ (-(γA * m)) * c0 := by ring
    _ ≤ 4 * (3 : ℝ) ^ (-(γA * m)) * Real.sqrt c0 :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)

end IsotropicDrift.Construction

end

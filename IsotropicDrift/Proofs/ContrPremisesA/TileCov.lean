/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.CubeCoeff
import IsotropicDrift.Foundations.RunObligations.HoleCovariance
import IsotropicDrift.Proofs.RunExists.MatrixData

/-!
# Covariance of the stage tile coefficient

`p.contraction.step`, Step 3(a) (Section 10): the coefficient `a_n^{∂Q}` of a cube `Q`
is covariant under integer translations and signed permutations of the realization, which move the
cube together with it (Section 10, (H1) and the covariance in Definition `d.face`).
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The stage coefficient `a_n^{∂Q}` on the cube `Q` of side `R` centred at `x`. -/
@[expose] noncomputable def tileCoeff (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (x : PDE.Vec d) (R : ℝ) (ω : Realization d) : PDE.Vec d → PDE.Mat d :=
  cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)

private theorem tileCov_mem_cube_iff (x y : PDE.Vec d) (r : ℝ) :
    x ∈ cube y r ↔ x - y ∈ cube (0 : PDE.Vec d) r := by
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.sub_apply,
    Pi.zero_apply]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
    fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

/-- Under the induction hypothesis every label of a realization of the realization space has
generation at most `n`. -/
theorem tileCov_generation_le {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) : ∀ β ∈ (run.state n ω).labels, β.generation ≤ n :=
  fun β hβ => ((hInd.h2 ω hω).1.1.1 β hβ).2.2

private theorem tileCov_congr_sameValues (K : DimensionalConstants d) (D : Set (Hole d))
    {st st' : State d} (h : st.SameValues st') (ω : Realization d) (σ : ℝ)
    (Q : Set (PDE.Vec d)) : cubeCoeff K D st ω σ Q = cubeCoeff K D st' ω σ Q := by
  obtain ⟨hρ, hh, hl, hp⟩ := h
  unfold cubeCoeff State.coeff
  rw [hρ, hh, hl, hp]

private theorem tileCov_cube_shift_image (x : PDE.Vec d) (R : ℝ) (z : Fin d → ℤ) :
    (fun u : PDE.Vec d => u - latticePoint z) '' cube (x + latticePoint z) R = cube x R := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [tileCov_mem_cube_iff] at hv ⊢
    rwa [show v - latticePoint z - x = v - (x + latticePoint z) by abel]
  · intro hu
    refine ⟨u + latticePoint z, ?_, add_sub_cancel_right u _⟩
    rw [tileCov_mem_cube_iff, add_sub_add_right_eq_sub]
    exact (tileCov_mem_cube_iff _ _ _).mp hu

/-- Integer translations move the realization and the cube of the stage coefficient together. -/
theorem tileCoeff_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ) (x : PDE.Vec d) (R : ℝ) :
    tileCoeff p run n x R (ω.shift z) =
      fun u => tileCoeff p run n (x + latticePoint z) R ω (u + latticePoint z) := by
  have hS := hInd.h1_state.2.1 z ω
  let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight (-latticePoint z)
  have he (u v : PDE.Vec d) :
      PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) :=
    congrArg PDE.vecEuclideanNorm (add_sub_add_right_eq_sub u v (-latticePoint z))
  have hholes : holes p (run.state n (ω.shift z)).labels =
      (fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
        h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) ''
        holes p (run.state n ω).labels := by
    have hl : (run.state n (ω.shift z)).labels =
        mapLabel e '' (run.state n ω).labels := hS.2.2.1
    have heq : (fun u : PDE.Vec d => u - latticePoint z) = e :=
      funext fun u => sub_eq_add_neg _ _
    have hroot (h : Hole d) : h.rootCenter - latticePoint z = e h.rootCenter :=
      sub_eq_add_neg _ _
    unfold holes
    rw [hl, holeSet_image e he _ n (tileCov_generation_le hInd hω), heq]
    simp only [hroot]
  have h := cubeCoeff_shift p.K (holes p (run.state n ω).labels) (run.state n ω) ω
    (run.sigma n) (cube (x + latticePoint z) R) z
  rw [← hholes, tileCov_cube_shift_image, ← tileCov_congr_sameValues _ _ hS] at h
  exact h

/-- A signed permutation moves cubes to cubes. -/
theorem tileCov_image_cube {O : PDE.Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (y : PDE.Vec d) (R : ℝ) :
    (fun x => Oᵀ *ᵥ x) '' cube y R = cube (Oᵀ *ᵥ y) R := by
  have hc := existsrun_mulVec_image_centredCube hO R
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [tileCov_mem_cube_iff] at hx ⊢
    rw [← Matrix.mulVec_sub]
    exact ⟨x - y, hx, rfl⟩ |> fun h => hc ▸ h
  · intro hu
    rw [tileCov_mem_cube_iff] at hu
    rw [← hc] at hu
    obtain ⟨v, hv, hvu⟩ := hu
    refine ⟨v + y, ?_, ?_⟩
    · rw [tileCov_mem_cube_iff, add_sub_cancel_right]
      exact hv
    · change Oᵀ *ᵥ (v + y) = u
      rw [Matrix.mulVec_add]
      change Oᵀ *ᵥ v + Oᵀ *ᵥ y = u
      rw [show Oᵀ *ᵥ v = u - Oᵀ *ᵥ y from hvu.symm ▸ rfl]
      abel

/-- Signed permutations move the realization and the cube of the stage coefficient together. -/
theorem tileCoeff_perm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {O : PDE.Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (y : PDE.Vec d) (R : ℝ) :
    tileCoeff p run n (Oᵀ *ᵥ y) R (ω.perm O) =
      fun x => Oᵀ * tileCoeff p run n y R ω (O *ᵥ x) * O := by
  have hRR' : O * Oᵀ = 1 := hO.mul_transpose_self
  have hS := hInd.h1_state.2.2 O hO ω
  let e := (Homogenization.signedPermutationHomeomorph O hO).symm
  have he (u v : PDE.Vec d) :
      PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) := by
    change Real.sqrt (dotProduct (Oᵀ *ᵥ u - Oᵀ *ᵥ v) (Oᵀ *ᵥ u - Oᵀ *ᵥ v)) =
      Real.sqrt (dotProduct (u - v) (u - v))
    rw [← Matrix.mulVec_sub, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
  have hholes : holes p (run.state n (ω.perm O)).labels =
      (fun h : Hole d => (⟨PDE.matVecMul Oᵀ '' h.carrier,
        PDE.matVecMul Oᵀ h.rootCenter, h.rootRadius⟩ : Hole d)) ''
        holes p (run.state n ω).labels := by
    have hl : (run.state n (ω.perm O)).labels = mapLabel e '' (run.state n ω).labels :=
      hS.2.2.1
    unfold holes
    rw [hl, holeSet_image e he _ n (tileCov_generation_le hInd hω)]
    rfl
  have h := cubeCoeff_perm p.K (holes p (run.state n ω).labels) (run.state n ω) ω
    (run.sigma n) (cube y R) O hO
  rw [← hholes, show PDE.matVecMul Oᵀ '' cube y R = cube (Oᵀ *ᵥ y) R from
    tileCov_image_cube hO y R, ← tileCov_congr_sameValues _ _ hS] at h
  exact h

end IsotropicDrift.Construction

end

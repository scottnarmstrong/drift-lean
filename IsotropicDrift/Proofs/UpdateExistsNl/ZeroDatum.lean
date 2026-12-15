/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.PatchA.Geometry
import IsotropicDrift.Foundations.PatchA.Defs
import IsotropicDrift.Foundations.PatchA.Existence

/-!
# The two problems of the nonlinear step with zero datum

For the datum `u 𝐯` with `𝐯 = 0` the nonlinear Dirichlet problem of `d.update` (Section 11) is
solved by `u = 1`, and the compact correction of the zero datum exists for **every** coefficient `c`
(`d_F = 0`; the cutoffs have bounded weak gradients by the geometry of the hole).
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations.PatchA

variable {d : ℕ}

/-- A matrix applied to the zero vector. -/
private theorem nlx_matVecMul_zero (A : Mat d) : matVecMul A 0 = 0 := by
  funext i
  simp [matVecMul]

/-- The zero function lies in `W^{1,2}_0(B)`. -/
private theorem nlx_isW10pIn_zero (B : Set (Vec d)) :
    IsW10pIn 2 B (fun _ => 0) (fun _ => 0) := by
  refine ⟨0, ⟨⟨fun _ => 0, fun _ => contDiff_const, fun _ => HasCompactSupport.zero,
    fun _ => by simp [tsupport], ?_, fun i => ?_⟩⟩, Filter.EventuallyEq.rfl,
    Filter.EventuallyEq.rfl⟩
  · have e : (fun x : Vec d => (0 : ℝ) - (0 : W1pFunction B 2).toFun x) = fun _ => 0 := by
      funext x
      exact sub_zero _
    have h : ∀ n : ℕ, eLpNorm ((fun _ : Vec d => (0 : ℝ)) - (0 : W1pFunction B 2).toFun) 2
        (volumeOn B) = 0 := by
      intro _
      rw [show ((fun _ : Vec d => (0 : ℝ)) - (0 : W1pFunction B 2).toFun) = fun _ => 0 from e]
      exact eLpNorm_zero
    exact tendsto_const_nhds.congr fun n => (h n).symm
  · have h : ∀ n : ℕ, eLpNorm (fun x : Vec d =>
        (fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x) (basisVec i) -
          (0 : W1pFunction B 2).grad x i) 2 (volumeOn B) = 0 := by
      intro _
      have e : (fun x : Vec d => (fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x) (basisVec i) -
          (0 : W1pFunction B 2).grad x i) = fun _ => 0 := by
        funext x
        rw [fderiv_fun_const]
        change (0 : ℝ) - 0 = 0
        exact sub_zero _
      rw [e]
      exact eLpNorm_zero
    exact tendsto_const_nhds.congr fun n => (h n).symm

/-- `u = g`, constant, solves the Dirichlet problem with zero datum and zero source, whatever the
coefficient. -/
theorem nlx_isDirichletSolution_const {B : Set (Vec d)} (hB : volume B ≠ ⊤) (A : Vec d → Mat d)
    {F : Vec d → Vec d} (hF : ∀ x, F x = 0) (c : ℝ) :
    IsDirichletSolution B A F (fun _ => 0) (fun _ => c) (fun _ => 0) (fun _ => c) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB
  have hg : MemLp (fun _ : Vec d => c) 2 (volume.restrict B) := memLp_const _
  have h0 : VecMemLp 2 B (fun _ : Vec d => (0 : Vec d)) := fun _ => MemLp.zero
  have hw : HasWeakGradientOn B (fun _ : Vec d => c) (fun _ => 0) := by
    have h := HasWeakGradientOn.of_contDiff (U := B) (f := fun _ : Vec d => c) contDiff_const
    have e : (fun (x : Vec d) (i : Fin d) =>
        (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i)) = fun _ => 0 := by
      funext x i
      rw [fderiv_fun_const]
      rfl
    rwa [e] at h
  refine ⟨hg, h0, hw, hg, h0, hw, ?_, fun ψ => ?_⟩
  · have := nlx_isW10pIn_zero B
    have e1 : (fun _ : Vec d => c - c) = fun _ => 0 := by
      funext x
      exact sub_self c
    have e2 : (fun _ : Vec d => (0 : Vec d) - 0) = fun _ => 0 := by
      funext x
      exact sub_zero _
    rw [e1, e2]
    exact this
  · have e : (fun x => vecDot (matVecMul (A x) ((fun _ => 0) x) + F x) (ψ.grad x)) =
        fun _ => 0 := by
      funext x
      rw [hF x]
      simp [nlx_matVecMul_zero, vecDot]
    have e' : (fun x => (fun _ : Vec d => (0 : ℝ)) x * ψ x) = fun _ => 0 := by
      funext x
      exact zero_mul _
    rw [e, e']
    exact ⟨integrableOn_zero, integrableOn_zero, rfl⟩

/-- A datum `(F, 0, 0, 0)` with `F ∈ L^{2d}(D)` satisfies the hypotheses of `l.patch`(a) for every
coefficient. -/
theorem nlx_patchData_of_memLp (D : Hole d) (c : Vec d → Mat d) {F : Vec d → Vec d}
    (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    PatchData D c F (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  have h0 (S : Set (Vec d)) : VecMemLp (2 * d : ℕ) S (fun _ : Vec d => (0 : Vec d)) :=
    fun _ => MemLp.zero
  have hz : (fun x => matTVec (c x) ((fun _ => 0) x) + (fun _ : Vec d => (0 : Vec d)) x) =
      fun _ => 0 := by
    funext x
    simp [matTVec, nlx_matVecMul_zero]
  refine ⟨hF, MemLp.zero, HasWeakGradientOn.zero, h0 _, h0 _,
    ⟨∅, isCompact_empty, empty_subset _, Eventually.of_forall fun x _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  rw [hz]
  refine ⟨?_, fun φ _ _ _ => ?_⟩
  · exact (locallyIntegrable_const (0 : Vec d)).locallyIntegrableOn _
  · have : (fun x => vecDot ((fun _ : Vec d => (0 : Vec d)) x)
        (fun i => fderiv ℝ φ x (basisVec i))) = fun _ => 0 := by
      funext x
      simp [vecDot]
    rw [this]
    simp

/-- A compact correction of the zero datum exists for every coefficient, given the geometry of the
hole. -/
theorem nlx_exists_patchOut_zero {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    {n tr : ℕ} {H : Set (Label d)} {D : Hole d} (G : PatchGeom κ p n H tr D)
    (c : Vec d → Mat d) {F : Vec d → Vec d} (hF : ∀ x, F x = 0)
    (hB : volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤) :
    ∃ out : PatchOut d, IsPatchOut p kit n H tr D c F (fun _ => 0) (fun _ => 0) (fun _ => 0)
      out := by
  have hind : ∀ x, vecIndicator D.carrier F x = 0 := fun x => by
    unfold vecIndicator
    split_ifs
    · exact hF x
    · rfl
  have hsol := nlx_isDirichletSolution_const hB (fun x => (c x).transpose) hind 0
  obtain ⟨Dχ, Dω, W⟩ := G.exists_witness hsol
  let a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F (fun _ => 0) (fun _ => 0)
    (fun _ => 0)))
  exact ⟨⟨patchW p H D (fun _ => 0) (fun _ => 0),
      (eBall D.rootCenter (1.65 * D.rootRadius)).indicator
        (patchTheta p kit n H tr D (patchJ p H D (patchY c D F (fun _ => 0) (fun _ => 0)
          (fun _ => 0)) a)),
      patchE p H D c (fun _ => 0) Dχ Dω a⟩,
    (isPatchOut_iff p kit n H tr D c F _ _ _ _).mpr
      ⟨nlx_patchData_of_memLp D c (by
        rw [funext hF]
        exact fun _ => MemLp.zero), _, _, Dχ, Dω, W, Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩⟩

end IsotropicDrift.Construction

end

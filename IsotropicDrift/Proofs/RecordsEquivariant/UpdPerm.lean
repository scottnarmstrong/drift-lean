/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Moved
public import IsotropicDrift.Proofs.RecordsEquivariant.FieldPerm
public import IsotropicDrift.Proofs.RecordsEquivariant.FieldShift
import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.RecordsEquivariant.PermAlgebra

/-!
# The incoming residual under a signed permutation (`p.records`(v), Section 13)

If the updated pair at `ω^R` has the permuted values and both pairs are representatives, their weak
gradients agree almost everywhere, and the incoming residual of step `n` at `ω^R` is `Rᵗ` of the
residual at `ω`, composed with `R`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem fieldPair_perm_gradients (hd : 1 ≤ d) {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) {F Fz : FieldPair d}
    (hF : F.IsRepresentative) (hFz : Fz.IsRepresentative) (hρ : Fz.rho = (F.perm R).rho)
    (hh : Fz.h = (F.perm R).h) :
    Fz.drho =ᵐ[volume] (F.perm R).drho ∧
      ∀ i j, Fz.dh i j =ᵐ[volume] (F.perm R).dh i j := by
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hloc (g : Vec d → ℝ) (hg : ∀ K : Set (Vec d), Bornology.IsBounded K →
      MemLp g ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict K)) : LocallyIntegrable g volume :=
    locallyIntegrable_of_memLp_bounded hq hg
  refine ⟨?_, fun i j => ?_⟩
  · refine hasWeakGradient_ae_unique_loc (u := Fz.rho) (fun i => ?_) (fun i => ?_) hFz.2.2.1 ?_
    · exact hloc _ fun K hK => (hFz.2.2.2.2 K hK).1 i
    · exact locallyIntegrable_permGradient hR hq (fun K hK m => (hF.2.2.2.2 K hK).1 m) i
    · rw [hρ]
      exact hasWeakGradientOn_permField hR hF.2.2.1 hF.1.locallyIntegrable
        fun j => hloc _ fun K hK => (hF.2.2.2.2 K hK).1 j
  · have hent (M : Mat d) :
        (R.transpose * M * R) i j = ∑ k, ∑ l, (R k i * R l j) * M k l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hcont (k l : Fin d) : Continuous (fun x => F.h x k l) :=
      (continuous_apply l).comp ((continuous_apply k).comp hF.2.1)
    -- the weak gradient of each term
    have hterm (k l : Fin d) : HasWeakGradientOn Set.univ
        (fun x => (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => (R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      HasWeakGradientOn.smul_univ _ (hasWeakGradientOn_permField hR (hF.2.2.2.1 k l)
        (hcont k l).locallyIntegrable
        fun m => hloc _ fun K hK => (hF.2.2.2.2 K hK).2 k l m)
    have hcm : Continuous fun x : Vec d => matVecMul R x :=
      Homogenization.continuous_matVecMul_signedPerm R
    have hgrad (k l m : Fin d) (t : ℝ) : LocallyIntegrable
        (fun x => ((t • matVecMul R.transpose (F.dh k l (matVecMul R x))) m)) volume := by
      have := (locallyIntegrable_permGradient hR hq (g := F.dh k l)
        (fun K hK m' => (hF.2.2.2.2 K hK).2 k l m') m).smul t
      exact this
    have hinner (k : Fin d) : HasWeakGradientOn Set.univ
        (fun x => ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => ∑ l, (R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      hasWeakGradientOn_finset_sum Finset.univ _ _ (fun l _ => hterm k l)
        (fun l _ => (continuous_const.mul ((hcont k l).comp hcm)).locallyIntegrable)
        (fun l _ m => hgrad k l m _)
    have hcomp (m : Fin d) : LocallyIntegrable (fun x => ((∑ k, ∑ l, (R k i * R l j) •
        matVecMul R.transpose (F.dh k l (matVecMul R x))) m)) volume := by
      have := locallyIntegrable_finsetSum (μ := volume) (Finset.univ : Finset (Fin d))
        (f := fun k x => ∑ l, ((R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) m)
        fun k _ => locallyIntegrable_finsetSum _ fun l _ => hgrad k l m _
      simpa [Finset.sum_apply] using this
    have hfull : HasWeakGradientOn Set.univ
        (fun x => ∑ k, ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => ∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      hasWeakGradientOn_finset_sum Finset.univ _ _ (fun k _ => hinner k)
        (fun k _ => (continuous_finsetSum _ fun l _ =>
          continuous_const.mul ((hcont k l).comp hcm)).locallyIntegrable)
        (fun k _ m => by
          have := locallyIntegrable_finsetSum (μ := volume) (Finset.univ : Finset (Fin d))
            (f := fun l x => ((R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) m)
            fun l _ => hgrad k l m _
          simpa [Finset.sum_apply] using this)
    refine hasWeakGradient_ae_unique_loc (u := fun x => Fz.h x i j) (fun k => ?_) hcomp
      (hFz.2.2.2.1 i j) ?_
    · exact hloc _ fun K hK => (hFz.2.2.2.2 K hK).2 i j k
    · have : (fun x => Fz.h x i j) =
          fun x => ∑ k, ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l := by
        funext x
        rw [hh]
        exact hent _
      rw [this]
      exact hfull

/-- The incoming residual of the updated pair at `ω^R` is `Rᵗ` of that at `ω`, composed with `R`. -/
theorem normMoved_perm (hd : 1 ≤ d) {p : ConstructionParams d}
    {good : ℕ → (Fin d → ℤ) → Realization d → Prop} {run : Run d} {ω : Realization d}
    {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R) (h : ℕ)
    (hF : (run.upd h ω).IsRepresentative) (hFz : (run.upd h (ω.perm R)).IsRepresentative)
    (hρ : (run.upd h (ω.perm R)).rho = ((run.upd h ω).perm R).rho)
    (hh : (run.upd h (ω.perm R)).h = ((run.upd h ω).perm R).h) :
    RepairCtx.NormMoved (Motion.perm R hR) (RepairCtx.ofRun p good run ω)
      (RepairCtx.ofRun p good run (ω.perm R)) h := by
  obtain ⟨hdr, hdh⟩ := fieldPair_perm_gradients hd hR hF hFz hρ hh
  have hmp := (Homogenization.measurePreserving_matVecMul_signedPermutation
    hR.transpose).quasiMeasurePreserving
  have h1 := hmp.ae hdr
  have h2 := hmp.ae (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hdh i j)
  filter_upwards [h1, h2] with x hx1 hx2
  change (run.upd h (ω.perm R)).drho (matVecMul R.transpose x) =
    ((run.upd h ω).perm R).drho (matVecMul R.transpose x) at hx1
  change ∀ i j, (run.upd h (ω.perm R)).dh i j (matVecMul R.transpose x) =
    ((run.upd h ω).perm R).dh i j (matVecMul R.transpose x) at hx2
  have hRR : R * R.transpose = 1 := hR.mul_transpose_self
  have hRy : matVecMul R (matVecMul R.transpose x) = x := matVecMul_transpose_self hR x
  have key : (RepairCtx.ofRun p good run (ω.perm R)).eNew h (matVecMul R.transpose x) =
      matVecMul R.transpose ((RepairCtx.ofRun p good run ω).eNew h x) := by
    funext j
    have ha : (ω.perm R).a (matVecMul R.transpose x) = R.transpose * ω.a x * R := by
      change R.transpose * ω.a (matVecMul R (matVecMul R.transpose x)) * R = _
      rw [hRy]
    have hb : ∀ m, (ω.perm R).b m (matVecMul R.transpose x) =
        matVecMul R.transpose (ω.b m x) := by
      intro m
      change matVecMul R.transpose (ω.b m (matVecMul R (matVecMul R.transpose x))) = _
      rw [hRy]
    have hr : (run.upd h (ω.perm R)).rho (matVecMul R.transpose x) = (run.upd h ω).rho x := by
      rw [hρ]
      change (run.upd h ω).rho (matVecMul R (matVecMul R.transpose x)) = _
      rw [hRy]
    have hg : (run.upd h (ω.perm R)).drho (matVecMul R.transpose x) =
        matVecMul R.transpose ((run.upd h ω).drho x) := by
      rw [hx1]
      change matVecMul R.transpose ((run.upd h ω).drho (matVecMul R (matVecMul R.transpose x))) = _
      rw [hRy]
    have hw : ∀ i j, (run.upd h (ω.perm R)).dh i j (matVecMul R.transpose x) =
        ∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose ((run.upd h ω).dh k l x) := by
      intro i j
      rw [hx2 i j]
      change ∑ k, ∑ l, (R k i * R l j) •
        matVecMul R.transpose ((run.upd h ω).dh k l (matVecMul R (matVecMul R.transpose x))) = _
      rw [hRy]
    simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift, RepairCtx.ofRun]
    rw [ha, hb, hr, hg]
    simp only [hw]
    exact perm_residual_eq hRR (ω.a x) ((run.upd h ω).drho x) (ω.b (p.S.m (h + 1)) x)
      ((run.upd h ω).rho x) (fun k l => (run.upd h ω).dh k l x) j
  change PDE.vecEuclideanNorm (RepairCtx.eNew _ h (matVecMul R.transpose x)) = _
  rw [key]
  exact fillAction_norm hR.transpose _

end IsotropicDrift.Construction

end

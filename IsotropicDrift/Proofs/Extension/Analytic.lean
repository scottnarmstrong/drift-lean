/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Foundations.ExtensionCore.Covariance
import IsotropicDrift.Foundations.Extension.ExteriorLinear
import IsotropicDrift.Proofs.FixedObstacle.Decision
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import PDEFoundation.Sobolev.W1p.Algebra

/-!
# Sobolev readouts of the fixed-obstacle extension

Convert the local and global Sobolev witnesses into estimates for the same
ambient weak gradient. This also supplies the higher integrability of the
ambient gradient in the mixed-exponent case.
-/

public section

open MeasureTheory hiding extend
open PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.ExtensionCore Foundations.Extension

variable {d : ℕ}

private theorem one_le_ext_exponent (hd : 3 ≤ d) {q : ℝ≥0∞} (hq : q ∈ extExponents d) :
    1 ≤ q := by
  simp only [extExponents, mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact_mod_cast (show 1 ≤ 2 * d by omega)
  · exact_mod_cast (show 1 ≤ 4 * d by omega)

private theorem gradient_ae_eq {V : Set (Vec d)} (hV : IsOpen V)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : W1pFunction V q) (h : u.toFun = v.toFun) :
    u.grad =ᵐ[volume.restrict V] v.grad := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hc (i : Fin d) : (fun x => u.grad x i) =ᵐ[volume.restrict V] fun x => v.grad x i :=
    HasWeakPartialDerivOn.ae_eq_of_ae_eq_value hV
      (locallyIntegrableOn_of_locallyIntegrable_restrict u.locallyIntegrable_toFun)
      (locallyIntegrableOn_of_locallyIntegrable_restrict v.locallyIntegrable_toFun)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (u.locallyIntegrable_grad i))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (v.locallyIntegrable_grad i))
      (EventuallyEq.of_eq h) (u.hasWeakGradient i) (v.hasWeakGradient i)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  exact funext hx

private theorem vecMemLp_of_norm_bound {q : ℝ≥0∞} {E : Set (Vec d)}
    {G F : Vec d → Vec d} {C : ℝ} (hG : VecMemLp 2 univ G) (hF : VecMemLp q E F)
    (h : vecLpNorm q univ G ≤ ENNReal.ofReal C * vecLpNorm q E F) : VecMemLp q univ G := by
  have hF' : GradMemLpOn E q F := hF
  have hn : MemLp (fun x => vecEuclideanNorm (G x)) q (volume.restrict univ) := by
    change vecLpNorm q univ G < ⊤
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      hF'.memLp_vecEuclideanNorm.eLpNorm_lt_top)
  intro i
  exact hn.of_le (hG i).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm (G x) i)

/-- The kernel formula respects changes on null sets of exterior data. -/
theorem extend_ae_eq_of_exterior_ae_eq {Bs : Set (Label d)}
    (hne : (obstacleSet Bs)ᶜ.Nonempty) (hwall : volume (frontier (obstacleSet Bs)) = 0)
    {u v : Vec d → ℝ} (h : u =ᵐ[volume.restrict (obstacleSet Bs)ᶜ] v) :
    extend Bs u =ᵐ[volume] extend Bs v := by
  unfold extend
  simpa only [volumeOn, Measure.restrict_univ, univ_inter] using
    (exteriorFill_ae_eq_of_ae_eq (U := univ) (V := univ) hne isClosed_closure.isOpen_compl
      MeasurableSet.univ MeasurableSet.univ Subset.rfl
      (by rwa [frontier_compl]) cutoff_eq_zero (fun _ _ => subset_univ _) (by rwa [univ_inter]))

/-- The affine change of variables used by the kernel is the action in the kit. -/
theorem extend_actScalar (Bs : Set (Label d)) (u : Vec d → ℝ)
    {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ) :
    extend (Label.act O z '' Bs) (actScalar O z u) = actScalar O z (extend Bs u) := by
  let e := (Homogenization.signedPermutationHomeomorph O hO).trans
    (Homeomorph.addRight (latticePoint z))
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change extend (Label.act O z '' Bs) (actScalar O z u) (e x) = extend Bs u (e.symm (e x))
  rw [e.symm_apply_apply]
  exact extend_covariant Bs u hO (latticePoint z) x

/-- Global higher integrability from an ambient `H¹` extension with the
mixed-exponent gradient bound. -/
theorem extension_mixed_memLp {Bs : Set (Label d)} {q : ℝ≥0∞}
    {u : H1Function (obstacleSet Bs)ᶜ} (hu : VecMemLp q (obstacleSet Bs)ᶜ u.grad)
    {C : ℝ} (w : H1Function (univ : Set (Vec d))) (hw : w.toFun = extend Bs u)
    (hD : vecLpNorm q univ w.grad ≤ ENNReal.ofReal C * vecLpNorm q (obstacleSet Bs)ᶜ u.grad) :
    ∃ DT : Vec d → Vec d, HasWeakGradientOn univ (extend Bs u) DT ∧
      MemLp (extend Bs u) 2 volume ∧ VecMemLp 2 univ DT ∧ VecMemLp q univ DT ∧
      vecLpNorm q univ DT ≤ ENNReal.ofReal C * vecLpNorm q (obstacleSet Bs)ᶜ u.grad := by
  have hG : VecMemLp 2 univ w.grad := w.gradMemL2
  refine ⟨w.grad, hw ▸ w.hasWeakGradient, ?_, hG, vecMemLp_of_norm_bound hG hu hD, hD⟩
  rw [← hw, ← Measure.restrict_univ (μ := volume)]
  exact w.memL2

/-- The local Sobolev witness has the same gradient as the global witness on
the target ball, so its estimate also holds for the global witness. -/
theorem extension_local_readout (hd : 3 ≤ d) {Bs : Set (Label d)} {q : ℝ≥0∞}
    (hq : q ∈ extExponents d) {z : Vec d} {R : ℝ} {C : ℝ}
    (u : W1pFunction (obstacleSet Bs)ᶜ q)
    (w : W1pFunction (univ : Set (Vec d)) q) (hw : w.toFun = extend Bs u)
    (v : W1pFunction (eBall z R) q) (hv : v.toFun = extend Bs u)
    (hD : vecLpNorm q (eBall z R) v.grad ≤
      ENNReal.ofReal C * vecLpNorm q (eBall z (1.05 * R) \ obstacleSet Bs) u.grad)
    (hL : eLpNorm v q (volume.restrict (eBall z R)) ≤
      ENNReal.ofReal C * eLpNorm u q (volume.restrict (eBall z (1.05 * R) \ obstacleSet Bs))) :
    ∃ DT : Vec d → Vec d, HasWeakGradientOn univ (extend Bs u) DT ∧
      MemLp (extend Bs u) q volume ∧ VecMemLp q univ DT ∧
      vecLpNorm q (eBall z R) DT ≤
        ENNReal.ofReal C * vecLpNorm q (eBall z (1.05 * R) \ obstacleSet Bs) u.grad ∧
      eLpNorm (extend Bs u) q (volume.restrict (eBall z R)) ≤
        ENNReal.ofReal C * eLpNorm u q (volume.restrict (eBall z (1.05 * R) \ obstacleSet Bs)) := by
  let w' := w.restrict (isOpen_eBall z R) (subset_univ _)
  have heq : w'.grad =ᵐ[volume.restrict (eBall z R)] v.grad :=
    gradient_ae_eq (isOpen_eBall z R) (one_le_ext_exponent hd hq) w' v (hw.trans hv.symm)
  refine ⟨w.grad, hw ▸ w.hasWeakGradient, ?_, w.gradMemLp, ?_, hv ▸ hL⟩
  · rw [← hw, ← Measure.restrict_univ (μ := volume)]
    exact w.memLp
  · change eLpNorm (fun x => vecEuclideanNorm (w'.grad x)) q _ ≤ _
    rw [eLpNorm_congr_ae (heq.mono fun _ hx => congrArg vecEuclideanNorm hx)]
    exact hD

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ReflectionApproximants
public import IsotropicDrift.Foundations.Gluing.LevelInterface
import PDEFoundation.Sobolev.W1p.Closure
import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-!
# Sobolev reflection across the unit sphere

The rough exterior function inherits the weak gradient
by completion, then matching compact smooth approximants glue the
two sides across the null sphere.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The strict inner side of the enlarged ball is the unit ball. -/
theorem levelSide_reflection_true {d : ℕ} {b : ℝ} (hb : 1 < b) :
    Gluing.levelSide (euclideanBall (0 : Vec d) (Real.sqrt b)) vecNormSq 1 true =
      euclideanBall (0 : Vec d) 1 := by
  have hbp := zero_lt_one.trans hb
  have hsq := Real.sq_sqrt hbp.le
  ext x
  change (euclideanSqDist x 0 < Real.sqrt b ^ 2 ∧ vecNormSq x < 1) ↔ euclideanSqDist x 0 < (1 : ℝ) ^ 2
  simp only [euclideanSqDist, sub_zero, hsq, one_pow]
  exact ⟨And.right, fun h => ⟨h.trans hb, h⟩⟩

/-- The strict outer side is the exterior collar. -/
theorem levelSide_reflection_false {d : ℕ} {b : ℝ} (hb : 1 < b) :
    Gluing.levelSide (euclideanBall (0 : Vec d) (Real.sqrt b)) vecNormSq 1 false =
      outerSphereCollar b := by
  have hbp := zero_lt_one.trans hb
  have hsq := Real.sq_sqrt hbp.le
  ext x
  change (euclideanSqDist x 0 < Real.sqrt b ^ 2 ∧ 1 < vecNormSq x) ↔ (1 < vecNormSq x ∧ vecNormSq x < b)
  simp only [euclideanSqDist, sub_zero, hsq, and_comm]

private theorem tendsto_gradCoord_of_euclidean {d : ℕ} {μ : Measure (Vec d)} {p : ℝ≥0∞}
    {g : ℕ → Vec d → Vec d}
    (hm : ∀ n i, AEStronglyMeasurable (fun x => g n x i) μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm (g n x)) p μ) atTop (𝓝 0))
    (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => g n x i) p μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) fun n => ?_
  apply eLpNorm_mono (hm n i)
  intro x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  exact abs_apply_le_vecEuclideanNorm _ _

/-- Even inversion reflection takes (W^{1,p}) of the unit ball to
(W^{1,p}) on the enlarged ball. Its native weak gradient agrees on
each open side with the original or reflected gradient. -/
theorem exists_w1p_reflected_unitBall {d : ℕ} {b : ℝ} (hb : 1 < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : W1pFunction (euclideanBall (0 : Vec d) 1) p) :
    ∃ v : W1pFunction (euclideanBall (0 : Vec d) (Real.sqrt b)) p,
      EqOn v.toFun u.toFun (euclideanBall (0 : Vec d) 1) ∧
      EqOn v.grad u.grad (euclideanBall (0 : Vec d) 1) ∧
      EqOn v.toFun (u.toFun ∘ sphereInversion) (outerSphereCollar b) ∧
      EqOn v.grad (inversionGradient u.grad) (outerSphereCollar b) := by
  let I := euclideanBall (0 : Vec d) 1
  let O := outerSphereCollar (d := d) b
  let V := euclideanBall (0 : Vec d) (Real.sqrt b)
  have hp : 1 ≤ p := Fact.out
  have hO := isOpen_outerSphereCollar (d := d) b
  have hμ := Measure.restrict_mono_set (volume : Measure (Vec d))
    (innerSphereCollar_subset_unitBall (b := b))
  have hVal := memLp_comp_sphereInversion_outer hb (u.memLp.mono_measure hμ)
  have hDer := gradMemLpOn_inversionGradient_outer hb (fun i => (u.gradMemLp i).mono_measure hμ)
  let F := u.toFun ∘ sphereInversion
  let G := inversionGradient u.grad
  obtain ⟨φ, ψ, hsm, hcs, hEq, htφ, htDφ, htψ, htDψ⟩ :=
    exists_reflectedSmoothDensity hb hp hpt u
  have hi (n i) : AEStronglyMeasurable (fun x => (classicalGradient (φ n) x - u.grad x) i) (volumeOn I) :=
    (continuous_classicalGradient_coordinate ((hsm n).1.of_le (by simp)) i).aestronglyMeasurable.sub
      (u.gradMemLp i).aestronglyMeasurable
  have ho (n i) : AEStronglyMeasurable (fun x => (classicalGradient (ψ n) x - G x) i) (volumeOn O) :=
    (continuous_classicalGradient_coordinate ((hsm n).2.of_le (by simp)) i).aestronglyMeasurable.sub
      (hDer i).aestronglyMeasurable
  have hinGrad (i : Fin d) := tendsto_gradCoord_of_euclidean hi htDφ i
  have houtGrad (i : Fin d) := tendsto_gradCoord_of_euclidean ho htDψ i
  let w (n : ℕ) := W1pFunction.ofContDiff hO ((hsm n).2.of_le (by simp)) (hcs n).2 p
  let u' : W1pFunction O p :=
    ⟨F, G, hVal, hDer, HasWeakGradientOn.of_tendsto_eLpNorm hVal hDer
      (fun n => (w n).memLp) (fun n => (w n).gradMemLp) (fun n => (w n).hasWeakGradient)
      htψ houtGrad⟩
  have eI : Gluing.levelSide V vecNormSq 1 true = I := levelSide_reflection_true hb
  have eO : Gluing.levelSide V vecNormSq 1 false = O := levelSide_reflection_false hb
  let a : (s : Bool) → W1pFunction (Gluing.levelSide V vecNormSq 1 s) p
    | true => u.congrSet eI.symm
    | false => u'.congrSet eO.symm
  let z (n : ℕ) : Bool → Vec d → ℝ
    | true => φ n
    | false => ψ n
  have hV := isOpen_euclideanBall (0 : Vec d) (Real.sqrt b)
  have hq : Continuous (vecNormSq (d := d)) := by unfold vecNormSq vecDot; fun_prop
  have hNull : volume {x : Vec d | vecNormSq x = 1} = 0 := by
    simpa only [euclideanSphere, euclideanSqDist, sub_zero, one_pow] using
      Gluing.volume_euclideanSphere (0 : Vec d) zero_lt_one
  have hsm' (n s) : ContDiff ℝ 1 (z n s) := by
    cases s
    · exact (hsm n).2.of_le (by simp)
    · exact (hsm n).1.of_le (by simp)
  have hcs' (n s) : HasCompactSupport (z n s) := by
    cases s
    · exact (hcs n).2
    · exact (hcs n).1
  have hEq' (n : ℕ) : EqOn (z n true) (z n false) (V ∩ {x | vecNormSq x = 1}) :=
    fun x hx => hEq n x hx.2
  have htv (s : Bool) :
      Tendsto (fun n => eLpNorm (fun x => z n s x - (a s).toFun x) p
        (volumeOn (Gluing.levelSide V vecNormSq 1 s))) atTop (𝓝 0) := by
    cases s
    · simpa only [z, a, W1pFunction.congrSet_toFun, eO, u', F, Function.comp_apply] using htψ
    · simpa only [z, a, W1pFunction.congrSet_toFun, eI] using htφ
  have htg (s : Bool) (i : Fin d) :
      Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (z n s) x) (basisVec i) - (a s).grad x i)
        p (volumeOn (Gluing.levelSide V vecNormSq 1 s))) atTop (𝓝 0) := by
    cases s
    · simpa only [z, a, W1pFunction.congrSet_grad, eO, Pi.sub_apply, classicalGradient_apply]
        using houtGrad i
    · simpa only [z, a, W1pFunction.congrSet_grad, eI, Pi.sub_apply, classicalGradient_apply]
        using hinGrad i
  obtain ⟨v, hv⟩ := Gluing.exists_w1p_glued_across_level_of_matching_smooth_approx hpt hV hq 1
    hNull a z hsm' hcs' hEq' htv htg
  have hI := hv true
  have hO' := hv false
  simp only [a, W1pFunction.congrSet_toFun, W1pFunction.congrSet_grad, V, levelSide_reflection_true hb] at hI
  simp only [a, W1pFunction.congrSet_toFun, W1pFunction.congrSet_grad, V, levelSide_reflection_false hb, u', F, G] at hO'
  exact ⟨v, hI.1, hI.2, hO'.1, hO'.2⟩

end IsotropicDrift.Foundations.Bogovskii

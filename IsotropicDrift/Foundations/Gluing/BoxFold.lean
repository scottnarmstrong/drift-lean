/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
public import Homogenization.Sobolev.CubeEmbedding.FoldNorm
import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
import Homogenization.Sobolev.CubeEmbedding.Extension

/-!
# An even trace lift for the cube reflection argument

CoarseGraining's even fold gives a common trace lift
on the entire tripled box. Transport it to the library's EllipticRegularityLean carrier
and restore the original value and gradient representatives under the
fold. The difference between odd and even data supplies a zero-trace
correction on the odd tiles.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Gluing

open PDE

private theorem ae_eq_comp_fold {d : ℕ} {E : Type*}
    (lo hi : Vec d) (hlt : ∀ i, lo i < hi i) {v w : Vec d → E}
    (h : v =ᵐ[volumeOn (Homogenization.Box lo hi)] w) :
    (fun x => v (Homogenization.Fold lo hi x)) =ᵐ[volumeOn (Homogenization.Box3 lo hi)]
      (fun x => w (Homogenization.Fold lo hi x)) := by
  apply ae_eq_comp
    (Homogenization.continuous_Fold lo hi (fun i => (hlt i).le)).measurable.aemeasurable
  change v =ᵐ[(volume.restrict (Homogenization.Box3 lo hi)).map (Homogenization.Fold lo hi)] w
  rw [Homogenization.map_Fold_restrict lo hi hlt]
  exact Measure.ae_smul_measure_le _ h

/-- The even fold on an arbitrary open axis box is an H¹ lift to the
tripled box. Its gradient has the sign of the corresponding coordinate
reflection. This gives the common lift for the parity-dependent fields in
the reflected-patch construction. -/
theorem exists_h1_even_fold {m : ℕ} (lo hi : Vec (m + 1))
    (hlt : ∀ i, lo i < hi i) (u : H1Function (Homogenization.Box lo hi)) :
    ∃ v : H1Function (Homogenization.Box3 lo hi),
      v.toFun = (fun x => u.toFun (Homogenization.Fold lo hi x)) ∧
      v.grad = (fun x i => u.grad (Homogenization.Fold lo hi x) i *
        Homogenization.foldSign (lo i) (hi i) (x i)) := by
  let uCG : Homogenization.H1Function (Homogenization.Box lo hi) :=
    ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩
  let vCG := (Homogenization.foldExtension lo hi hlt uCG).Eu
  let v₀ : H1Function (Homogenization.Box3 lo hi) :=
    ⟨vCG.toFun, vCG.grad, vCG.memL2, vCG.gradMemL2, vCG.hasWeakGradient⟩
  let v (x : Vec (m + 1)) := u.toFun (Homogenization.Fold lo hi x)
  let g (x : Vec (m + 1)) (i : Fin (m + 1)) :=
    u.grad (Homogenization.Fold lo hi x) i * Homogenization.foldSign (lo i) (hi i) (x i)
  have hv : v₀.toFun =ᵐ[volumeOn (Homogenization.Box3 lo hi)] v :=
    ae_eq_comp_fold lo hi hlt u.memL2.aestronglyMeasurable.ae_eq_mk.symm
  have hg (i : Fin (m + 1)) :
      ∀ᵐ x ∂volumeOn (Homogenization.Box3 lo hi), v₀.grad x i = g x i := by
    have h := ae_eq_comp_fold lo hi hlt (u.gradMemL2 i).aestronglyMeasurable.ae_eq_mk.symm
    filter_upwards [h] with x hx
    exact congrArg (· * Homogenization.foldSign (lo i) (hi i) (x i)) hx
  have hga : v₀.grad =ᵐ[volumeOn (Homogenization.Box3 lo hi)] g := by
    filter_upwards [ae_all_iff.mpr hg] with x hx
    exact funext hx
  exact ⟨⟨v, g, v₀.memL2.ae_eq hv, fun i => (v₀.gradMemL2 i).ae_eq (hg i),
    hasWeakGradientOn_congr v₀.hasWeakGradient hv hga⟩, rfl, rfl⟩

end IsotropicDrift.Foundations.Gluing

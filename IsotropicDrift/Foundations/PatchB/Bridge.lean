/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Measure.LpSpace
import IsotropicDrift.Foundations.RoughGradient.Embedding
import PDEFoundation.Ambient.HilbertVec

/-!
# Native vector fields and `L^p` classes of the internal Hilbert realization

The operator `F ↦ 𝐯 d_F` of Section 11 acts on the quotient space `L^{2d}(D; ℝ^d)`; this file
moves between the native fields `Vec d → Vec d` with `VecMemLp p D F` and the elements of
`HilbertVectorLp D p`, preserving the norm `vecLpNorm`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ} {D : Set (Vec d)} {p : ℝ≥0∞}

/-- The native representative of an element of `L^p(D; ℝ^d)`. -/
@[expose] noncomputable def lpRep (f : HilbertVectorLp D p) : Vec d → Vec d := fun x => (f x).toVec

theorem vecMemLp_lpRep (f : HilbertVectorLp D p) : VecMemLp p D (lpRep f) := by
  intro i
  have hf : MemLp f p (volume.restrict D) := Lp.memLp f
  have hm : AEStronglyMeasurable (fun x => lpRep f x i) (volume.restrict D) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
      ).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine hf.norm.of_le (g := fun x => ‖f x‖) hm (Filter.Eventually.of_forall fun x => ?_)
  calc ‖lpRep f x i‖ ≤ ‖f x‖ := PiLp.norm_apply_le (f x) i
    _ = ‖‖f x‖‖ := (norm_norm _).symm

theorem vecLpNorm_lpRep (f : HilbertVectorLp D p) :
    vecLpNorm p D (lpRep f) = eLpNorm f p (volume.restrict D) := by
  unfold vecLpNorm
  rw [← eLpNorm_norm f (Lp.aestronglyMeasurable f)]
  congr 1
  funext x
  exact (HilbertVec.norm_eq_vecEuclideanNorm (f x)).symm

variable {F : Vec d → Vec d}

private theorem aestronglyMeasurable_toHilbertVec (hF : VecMemLp p D F) :
    AEStronglyMeasurable (fun x => (F x).toHilbertVec) (volume.restrict D) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable
    (aemeasurable_pi_iff.mpr fun i => (hF i).aemeasurable).aestronglyMeasurable

theorem memLp_toHilbertVec (hF : VecMemLp p D F) :
    MemLp (fun x => (F x).toHilbertVec) p (volume.restrict D) := by
  refine (memLp_norm_iff (aestronglyMeasurable_toHilbertVec hF)).mp ?_
  convert RoughGradient.memLp_vecEuclideanNorm hF using 2 with x
  exact (Vec.vecEuclideanNorm_eq_norm_toHilbertVec (F x)).symm

/-- The class in `L^p(D; ℝ^d)` of a native field. -/
@[expose] noncomputable def vecToLp (hF : VecMemLp p D F) : HilbertVectorLp D p :=
  (memLp_toHilbertVec hF).toLp _

theorem coeFn_vecToLp (hF : VecMemLp p D F) :
    vecToLp hF =ᵐ[volume.restrict D] fun x => (F x).toHilbertVec :=
  (memLp_toHilbertVec hF).coeFn_toLp

theorem lpRep_vecToLp (hF : VecMemLp p D F) :
    lpRep (vecToLp hF) =ᵐ[volume.restrict D] F := by
  filter_upwards [coeFn_vecToLp hF] with x hx
  simp only [lpRep, hx]
  rfl

theorem enorm_vecToLp (hF : VecMemLp p D F) : ‖vecToLp hF‖ₑ = vecLpNorm p D F := by
  rw [Lp.enorm_def, vecToLp, eLpNorm_congr_ae (memLp_toHilbertVec hF).coeFn_toLp]
  unfold vecLpNorm
  rw [← eLpNorm_norm _ (aestronglyMeasurable_toHilbertVec hF)]
  congr 1
  funext x
  exact (Vec.vecEuclideanNorm_eq_norm_toHilbertVec (F x)).symm

end IsotropicDrift.Foundations.PatchB

end

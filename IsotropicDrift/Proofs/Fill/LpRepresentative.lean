/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.LpExtension
public import IsotropicDrift.Construction.KitNotation
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Native representatives of the extended field operators

The Hilbert-valued quotient handles linearity and completion. These
lemmas identify the native fields and the norms of their classes.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}

/-- Read a Hilbert-valued class in native vector coordinates. -/
@[expose] noncomputable def fillNative (u : HilbertVectorLp U p) : Vec d → Vec d :=
  fun x => (u x).toVec

/-- The native representative belongs to the corresponding coordinate spaces. -/
theorem fillNative_memLp (u : HilbertVectorLp U p) : GradMemLpOn U p (fillNative u) := by
  apply gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  rw [show toHilbertVecField (fillNative u) = ⇑u from funext fun _ => Vec.toHilbertVec_toVec _]
  exact Lp.memLp u

/-- The canonical class formed from the native representative is the original class. -/
theorem fillNative_toHilbertVectorLp (u : HilbertVectorLp U p) :
    (fillNative_memLp u).toHilbertVectorLp = u := by
  apply Lp.ext
  exact (fillNative_memLp u).coeFn_toHilbertVectorLp.trans
    (Eventually.of_forall fun _ => Vec.toHilbertVec_toVec _)

/-- The native representative agrees with a source field when read from its class. -/
theorem fillNative_ae_eq {Y : Vec d → Vec d} (hY : GradMemLpOn U p Y) :
    fillNative hY.toHilbertVectorLp =ᵐ[volumeOn U] Y := by
  filter_upwards [hY.coeFn_toHilbertVectorLp] with x hx
  exact (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_toHilbertVec (Y x))

/-- The real class norm and the extended native norm agree by conversion. -/
theorem fillNative_norm_eq (u : HilbertVectorLp U p) :
    (vecLpNorm p U (fillNative u)).toReal = ‖u‖ := by
  change (eLpNorm (fun x => vecEuclideanNorm (fillNative u x)) p (volumeOn U)).toReal = ‖u‖
  rw [← (fillNative_memLp u).norm_toHilbertVectorLp_eq_eLpNorm, fillNative_toHilbertVectorLp]

/-- Class identification from a native representative equality. -/
theorem fillClass_ae_eq {Y Z : Vec d → Vec d} (hY : GradMemLpOn U p Y)
    (hZ : GradMemLpOn U p Z) (h : Y =ᵐ[volumeOn U] Z) :
    hY.toHilbertVectorLp = hZ.toHilbertVectorLp := by
  apply Lp.ext
  have hh : toHilbertVecField Y =ᵐ[volumeOn U] toHilbertVecField Z :=
    h.mono fun _ hx => congrArg Vec.toHilbertVec hx
  exact hY.coeFn_toHilbertVectorLp.trans (hh.trans hZ.coeFn_toHilbertVectorLp.symm)

/-- Class conversion commutes with the finite-volume inclusion. -/
theorem fillLpInclusion_class [IsFiniteMeasure (volumeOn U)] (hqp : q ≤ p)
    {Y : Vec d → Vec d} (hY : GradMemLpOn U p Y) (hYq : GradMemLpOn U q Y) :
    fillLpInclusion hqp hY.toHilbertVectorLp = hYq.toHilbertVectorLp := by
  apply Lp.ext
  exact (fillLpInclusion_coeFn hqp _).trans
    (hY.coeFn_toHilbertVectorLp.trans hYq.coeFn_toHilbertVectorLp.symm)

/-- The native field output of a Hilbert-valued class operator. -/
@[expose] noncomputable def fillLpApply [Fact (1 ≤ p)]
    (B : HilbertVectorLp U p →L[ℝ] HilbertVectorLp U p)
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  open scoped Classical in
  if hY : GradMemLpOn U p Y then fillNative (B hY.toHilbertVectorLp) else 0

/-- Realize the class norm estimate on native field representatives. -/
theorem fillLpApply_bound [Fact (1 ≤ p)]
    (B : HilbertVectorLp U p →L[ℝ] HilbertVectorLp U p)
    {C : ℝ} (hC : ‖B‖ ≤ C) {Y : Vec d → Vec d} (hY : GradMemLpOn U p Y) :
    VecMemLp p U (fillLpApply B Y) ∧
      vecLpNorm p U (fillLpApply B Y) ≤ ENNReal.ofReal C * vecLpNorm p U Y := by
  rw [fillLpApply, dite_eq_left hY]
  let Z := B hY.toHilbertVectorLp
  have hm := fillNative_memLp Z
  refine ⟨hm, ?_⟩
  apply (ENNReal.toReal_le_toReal hm.memLp_vecEuclideanNorm.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY.memLp_vecEuclideanNorm.ne)).mp
  change (vecLpNorm p U (fillNative Z)).toReal ≤ _
  rw [fillNative_norm_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg B).trans hC)]
  rw [← hY.norm_toHilbertVectorLp_eq_eLpNorm]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Compatibility at a higher exponent where the lower extension agrees
with a known representative. -/
theorem fillLpApply_ae_eq_of_extension [IsFiniteMeasure (volumeOn U)] [Fact (1 ≤ q)]
    (hq2 : q ≤ 2) (T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2)
    (B : HilbertVectorLp U q →L[ℝ] HilbertVectorLp U q)
    (hB : ∀ u, B (fillLpInclusion hq2 u) = fillLpInclusion hq2 (T u))
    {Y Z : Vec d → Vec d} (hY : GradMemLpOn U 2 Y)
    (hTZ : ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField Z) :
    fillLpApply B Y =ᵐ[volumeOn U] Z := by
  have hYq : GradMemLpOn U q Y := fun i => (hY i).mono_exponent hq2
  rw [fillLpApply, dite_eq_left hYq, ← fillLpInclusion_class hq2 hY hYq, hB]
  filter_upwards [(fillLpInclusion_coeFn hq2 (T hY.toHilbertVectorLp)).trans hTZ] with x hx
  exact (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_toHilbertVec (Z x))

/-- A class operator with a conjugate bound on its native (L²) output
has the corresponding bound in the norms of the included classes. -/
theorem fillLpInclusion_operator_bound [IsFiniteMeasure (volumeOn U)] [Fact (1 ≤ q)]
    (hq2 : q ≤ 2) (T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2)
    (L : (Vec d → Vec d) → Vec d → Vec d)
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ Y, GradMemLpOn U 2 Y → vecLpNorm q U (L Y) ≤ ENNReal.ofReal C * vecLpNorm q U Y)
    (u : HilbertVectorLp U 2) :
    ‖fillLpInclusion hq2 (T u)‖ ≤ C * ‖fillLpInclusion hq2 u‖ := by
  have hNative (v : HilbertVectorLp U 2) :
      fillNative (fillLpInclusion hq2 v) =ᵐ[volumeOn U] fillNative v :=
    (fillLpInclusion_coeFn hq2 v).mono fun _ he => congrArg HilbertVec.toVec he
  have hOut : fillNative (fillLpInclusion hq2 (T u)) =ᵐ[volumeOn U] L (fillNative u) := by
    refine (hNative (T u)).trans ?_
    have h := hT (fillNative u) (fillNative_memLp u)
    rw [fillNative_toHilbertVectorLp] at h
    filter_upwards [h] with x hx
    exact (congrArg HilbertVec.toVec hx).trans (HilbertVec.toVec_toHilbertVec _)
  have he {A B : Vec d → Vec d} (h : A =ᵐ[volumeOn U] B) :
      vecLpNorm q U A = vecLpNorm q U B :=
    eLpNorm_congr_ae (h.mono fun _ e => congrArg vecEuclideanNorm e)
  rw [← fillNative_norm_eq (fillLpInclusion hq2 (T u)), he hOut,
    ← fillNative_norm_eq (fillLpInclusion hq2 u), he (hNative u)]
  have htop : vecLpNorm q U (fillNative u) ≠ ⊤ :=
    ((fillNative_memLp u).memLp_vecEuclideanNorm.mono_exponent hq2).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
    (hL (fillNative u) (fillNative_memLp u))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h

end IsotropicDrift.Construction

end

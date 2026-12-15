/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Rellich.CompactLp
public import PDEFoundation.Sobolev.H1.HilbertGraph

/-!
# Compact embeddings on the zero-trace Hilbert graph

The Hilbert realization uses the same closed zero-trace submodule as the PDE library. It
provides the inclusion for the Fredholm argument of Lemma `l.rough`(i).
-/

public section

open MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

noncomputable section

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} {W : Set (Vec d)}

/-- Continuous realization of EllipticRegularityLean’s Hilbert-to-maximum-norm graph map. -/
def h1HilbertToGraph : H1HilbertGraph W →L[ℝ] H1Graph W :=
  ((h1HilbertAmbientEquiv W).toContinuousLinearMap.comp
    (h1HilbertSubmodule W).subtypeL).codRestrict
      (weakGradientGraph W 2).toSubmodule fun z => z.property

/-- Zero-trace submodule of the Hilbert realization of the Sobolev graph. -/
@[expose] def h10HilbertClosedSubmodule (hW : IsOpen W) :
    ClosedSubmodule ℝ (H1HilbertGraph W) :=
  (h10GraphClosedSubmodule hW).comap h1HilbertToGraph

/-- The same zero-trace graph with its Hilbert product norm. -/
abbrev H10HilbertGraph (hW : IsOpen W) := (h10HilbertClosedSubmodule hW).toSubmodule

/-- The zero-trace Hilbert graph is complete because its defining submodule is closed. -/
instance instCompleteSpaceH10HilbertGraph (hW : IsOpen W) :
    CompleteSpace (H10HilbertGraph hW) :=
  (h10HilbertClosedSubmodule hW).isClosed.completeSpace_coe

/-- Forget the Hilbert product norm while retaining the same value and gradient. -/
def h10HilbertToGraph (hW : IsOpen W) : H10HilbertGraph hW →L[ℝ] H10Graph hW :=
  (h1HilbertToGraph.comp (h10HilbertClosedSubmodule hW).toSubmodule.subtypeL).codRestrict
    (h10GraphClosedSubmodule hW).toSubmodule fun z => z.property

/-- The inclusion from the zero-trace Hilbert graph into `L²(W)`. -/
def h10HilbertToL2 (hW : IsOpen W) : H10HilbertGraph hW →L[ℝ] ScalarLp W 2 :=
  (h10ToL2 hW).comp (h10HilbertToGraph hW)

/-- The inclusion from the zero-trace Hilbert graph into `L²(W)` is compact. -/
theorem isCompactOperator_h10HilbertToL2 (hW : IsOpen W) (hWB : Bornology.IsBounded W) :
    IsCompactOperator (h10HilbertToL2 hW) :=
  (isCompactOperator_h10ToL2 hW hWB).comp_clm (h10HilbertToGraph hW)

/-- The inclusion from the zero-trace Hilbert graph into subcritical `L^q(W)`. -/
def h10HilbertToLp (hd : 3 ≤ d) (hW : IsOpen W) (hWB : Bornology.IsBounded W)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    H10HilbertGraph hW →L[ℝ] ScalarLp W q :=
  (h10ToLp hd hW hWB hq).comp (h10HilbertToGraph hW)

/-- The inclusion from the zero-trace Hilbert graph into subcritical `L^q(W)` is compact. -/
theorem isCompactOperator_h10HilbertToLp (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator (h10HilbertToLp hd hW hWB hq) :=
  (isCompactOperator_h10ToLp hd hW hWB hq).comp_clm (h10HilbertToGraph hW)

/-- The drift's Hölder pairing is compact into the dual of the zero-trace
Hilbert graph. -/
theorem isCompactOperator_dualPairing_h10HilbertToLp (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q < sobolevTwoStar d) :
    IsCompactOperator
      ((ContinuousLinearMap.precomp ℝ (h10HilbertToLp hd hW hWB hq)).comp
        (scalarLpDualPairing W q).flip) :=
  (isCompactOperator_precomp_dual (isCompactOperator_h10HilbertToLp hd hW hWB hq)).comp_clm
    (scalarLpDualPairing W q).flip

end

end IsotropicDrift.Foundations.RoughDrift.Rellich

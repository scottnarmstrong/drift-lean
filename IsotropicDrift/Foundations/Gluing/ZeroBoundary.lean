/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
public import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# Compactly supported approximations imply relative zero trace

This applies to the zero-boundary difference on the original cube in
the parity reflection argument, and to the localized
zero-boundary differences in the Dirichlet scalar fill (Section 16 of an earlier version).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Gluing

open PDE

/-- A compactly supported smooth approximation on a piece provides a
relative zero-trace witness for any ambient target. -/
theorem hasRelativeZeroTrace_of_supportedSmoothApproximation
    {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞} (hV : IsOpen V)
    {u : W1pFunction V p} (a : W1pFunction.SupportedSmoothApproximation u) :
    HasRelativeZeroTrace U u := by
  refine ⟨fun n => W1pFunction.ofContDiff hV ((a.approx_smooth n).of_le (by simp))
    (a.approx_hasCompactSupport n) p, ?_, ?_, ?_⟩
  · intro n
    exact Set.disjoint_left.mpr fun x hx hs => hx.2 (a.approx_tsupport_subset n hs)
  · exact a.tendsto_value
  · exact a.tendsto_grad

/-- An H¹₀ representative has zero trace on every interior interface of its
domain. This lets H¹₀ discrepancies be used directly with finite gluing. -/
theorem hasRelativeZeroTrace_of_h10 {d : ℕ} {U V : Set (Vec d)} (hV : IsOpen V)
    (u : H10Function V) :
    HasRelativeZeroTrace U u.toH1Function.toW1pFunction :=
  hasRelativeZeroTrace_of_supportedSmoothApproximation hV u.supportedSmoothApproximation

end IsotropicDrift.Foundations.Gluing

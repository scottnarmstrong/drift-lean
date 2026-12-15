/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift

/-! # Gauge coefficient and drift

The gauged coefficient `ρ a - h` and drift `aᵀ ∇ρ + ρ b - ∇·h` of `e.gauge.def` are the
definitions `IsotropicDrift.gaugedCoeff` and `IsotropicDrift.gaugedDrift`. This module only
re-exports them, so that the names resolve inside `IsotropicDrift.Foundations`.
-/

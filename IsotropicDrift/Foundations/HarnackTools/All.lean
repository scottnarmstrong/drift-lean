/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.BombieriGiusti
public import IsotropicDrift.Foundations.HarnackTools.MoserIteration
public import IsotropicDrift.Foundations.HarnackTools.MoserMean
public import IsotropicDrift.Foundations.HarnackTools.MoserPower
public import IsotropicDrift.Foundations.HarnackTools.Ramp
public import IsotropicDrift.Foundations.HarnackTools.CapacityCutoff
public import IsotropicDrift.Foundations.HarnackTools.Absorption
public import IsotropicDrift.Foundations.HarnackTools.Constants
public import IsotropicDrift.Foundations.HarnackTools.Step4Exponents
public import IsotropicDrift.Foundations.HarnackTools.RecCoefficient
public import IsotropicDrift.Foundations.HarnackTools.ConstantCompare
public import IsotropicDrift.Foundations.HarnackTools.TestFunctions

/-! # Tools for sections 9 and 13

Entry point of `Foundations/HarnackTools`: the Bombieri–Giusti lemma in the form used at
Section 9, Moser's iteration as an abstract lemma (`e.harnack.sup`), the ramp and
capacity cutoffs, the absorption inequalities and constants of Step 3, the choice of exponents in
Step 4, the test functions `G`, `Z` of Step 3, and the comparison of constants of Step 5.
-/

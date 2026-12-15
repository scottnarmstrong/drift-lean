/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Targets
public import IsotropicDrift.Proofs.Moments6.Tree
import Mathlib.Tactic.Linarith

/-! # What is required of the new points and of the root (Section 14)

* `RootOK`: `Q_top` is a cube of level `I` with odd side `L_U` in `[10^4√d, L_{I-1}]`, and its
  incoming points `x_A`, `p_obs` lie in `2.4 Q_top` (Section 14, "each `U ∈ 𝒬_i` carries a finite set of
  incoming points in `2.4U`; those of `Q_top` are `x_A` and `p_obs`");
* `Admissible`: "Every new point is taken in `Ω_h`, different from `x_A` and `p_obs`, and in `G_u`
  for each sparse child `u` receiving it" (Section 14), in the regions printed at Section 14: a
  transition point lies in `u' ∩ 2.4u`, the common point of a dense target in `y`, a terminal point
  in `e ∩ 2.4u`. That such points exist is the volume argument of Section 14 (not part of this file).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- The root data of the tree: `Q_top`, `x_A`, `p_obs`. -/
structure RootOK (E : Env d) (R : Root d) : Prop where
  one_le_d : 1 ≤ d
  lev : R.top.lev = R.I
  I_pos : 1 ≤ R.I
  n_odd : Odd R.top.n
  n_ge : 10 ^ 4 * Real.sqrt d ≤ (R.top.n : ℝ)
  n_le : R.top.n ≤ E.fr.L (R.I - 1)
  xA_mem : R.xA ∈ E.fr.scaled (12 / 5) R.top
  pobs_mem : R.pobs ∈ E.fr.scaled (12 / 5) R.top

/-- The requirements on the new points of the tree (Section 14). -/
structure Admissible (E : Env d) (C : Choice d) (R : Root d) : Prop where
  /-- a transition point lies in `u' ∩ 2.4u` (`u'` the later cell, `u` the earlier one) -/
  mid : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ∀ a : Fin 2, ∀ k, 1 ≤ k →
    k < (E.legs U (E.inc C R i U) a).len →
      E.qpt C U (E.inc C R i U) a k ∈
          momCell (E.fr.u U.lev) ((E.legs U (E.inc C R i U) a).cell k) ∩
            E.fr.scaled (12 / 5) (E.fr.cellCube (i - 1) ((E.legs U (E.inc C R i U) a).cell (k - 1)))
  /-- the common point of the target of a dense cube lies in the target, the last cell of the leg -/
  end_dense : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, E.Dense U → ∀ a : Fin 2,
    1 ≤ (E.legs U (E.inc C R i U) a).len →
      E.qpt C U (E.inc C R i U) a (E.legs U (E.inc C R i U) a).len ∈
        momCell (E.fr.u U.lev)
          ((E.legs U (E.inc C R i U) a).cell ((E.legs U (E.inc C R i U) a).len - 1))
  /-- a terminal point lies in `e ∩ 2.4u`, `u` the last cell of the leg -/
  end_sparse : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ¬E.Dense U → ∀ a : Fin 2,
    1 ≤ (E.legs U (E.inc C R i U) a).len →
      E.qpt C U (E.inc C R i U) a (E.legs U (E.inc C R i U) a).len ∈
        momCell (E.fr.u U.lev)
            (E.legEnd U (E.pp (E.inc C R i U) a) (E.tgt U (E.inc C R i U))) ∩
          E.fr.scaled (12 / 5) (E.fr.cellCube (i - 1)
            ((E.legs U (E.inc C R i U) a).cell ((E.legs U (E.inc C R i U) a).len - 1)))
  /-- new points lie in `Ω_h`, `h = i - 1` -/
  mem_Ω : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ∀ a : Fin 2, ∀ k, 1 ≤ k →
    k ≤ (E.legs U (E.inc C R i U) a).len → E.qpt C U (E.inc C R i U) a k ∈ E.Ω (i - 1)
  /-- new points differ from `x_A` -/
  ne_xA : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ∀ a : Fin 2, ∀ k, 1 ≤ k →
    k ≤ (E.legs U (E.inc C R i U) a).len → E.qpt C U (E.inc C R i U) a k ≠ R.xA
  /-- new points differ from `p_obs` -/
  ne_pobs : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ∀ a : Fin 2, ∀ k, 1 ≤ k →
    k ≤ (E.legs U (E.inc C R i U) a).len → E.qpt C U (E.inc C R i U) a k ≠ R.pobs
  /-- a new point lies in `G_u` for each sparse child `u` (of level `≥ 1`) receiving it -/
  good : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q C R i, ∀ a : Fin 2, ∀ k, 1 ≤ k →
    k ≤ (E.legs U (E.inc C R i U) a).len → ∀ m, (m + 1 = k ∨ m = k) →
      m < (E.legs U (E.inc C R i U) a).len → 1 ≤ i - 1 →
      ¬E.Dense (E.fr.cellCube (i - 1) ((E.legs U (E.inc C R i U) a).cell m)) →
        E.qpt C U (E.inc C R i U) a k ∈
          E.goodSet (E.fr.cellCube (i - 1) ((E.legs U (E.inc C R i U) a).cell m))

end IsotropicDrift.Proofs.Moments6

end

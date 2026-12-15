/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Foundations.ConstitutiveCore.Thresholds
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The standing assumptions of Section 8 under the prefix of the gauge sensitivity lemma

The statement `gauge_sensitivity` has no kit, so the kit constants of `p.fill` are chosen inside the
proof and the standing assumptions `κ.Standing p` of the fill specification have to be derived
from the prefix `EventuallyDim … EventuallyScales`: `c_eff` small, `R_sep` large, then the base
exponent large. Neither `η` nor the contrast `Λ` enters.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- For every kit constants `κ`, the standing assumptions hold at every `η`, `Λ` under the prefix
of the gauge sensitivity lemma. -/
theorem eventually_standing (hd : 3 ≤ d) (κ : KitConstants d) :
    EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S η =>
        ∀ Lam : ℝ, κ.Standing ⟨K, E, α, S, η, Lam⟩ := by
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hown : EventuallyDim d fun K _ => K.cEff ≤ κ.cStar ∧
      max ((κ.RStar + 1) * A) (90001 * A + A) ≤ K.rSep := by
    unfold EventuallyDim
    refine Eventually.of_forall fun γA => ?_
    filter_upwards [(eventually_le_nhds κ.cStar_pos).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with cEff hcEff
    filter_upwards [eventually_ge_atTop (max ((κ.RStar + 1) * A) (90001 * A + A))] with rSep hrSep
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => ?_
    intro K _ hc hr _ _ E _ _ _
    exact ⟨hc ▸ hcEff, hr ▸ hrSep⟩
  refine eventuallyDim_mono ?_ hown
  rintro K E ⟨hcE, hrS⟩ α hα hαd
  have hsep : 90001 * A + A ≤ K.rSep := (le_max_right _ _).trans hrS
  have hRs : κ.RStar ≤ K.rSep / A - 1 :=
    le_sub_iff_add_le.mpr ((le_div_iff₀ hA).mpr ((le_max_left _ _).trans hrS))
  obtain ⟨M₁, h₁⟩ := Foundations.ConstitutiveCore.exists_constitutive_scale_threshold hd hα κ hsep
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop (max M₁ (κ.mThr K α))] with m hm
  refine Eventually.of_forall fun η S hS Lam => ?_
  obtain ⟨-, -, hgS, hsum, hsumle, -⟩ := h₁ S (hS ▸ (le_max_left _ _).trans hm)
  exact ⟨hd, hcE, hRs, hgS, hsum, hsumle, hS ▸ (le_max_right _ _).trans hm⟩

end IsotropicDrift.Construction

end

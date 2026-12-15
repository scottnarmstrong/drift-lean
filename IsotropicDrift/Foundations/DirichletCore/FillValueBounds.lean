/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.DirichletCore.FillPlateaux
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry

/-!
# Range bounds for the whole and cut fills

The paper, Section 8 and
Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ}

/-- On a nonempty whole-domain fill, the output lies between any a.e.
lower and upper bounds of the input on that domain. -/
theorem fillComp_ae_between_of_whole [Nonempty (Fin d)]
    {I : Set (Label d)} {D : Set (Vec d)} (hHyp : FillHypII p n I D)
    (hD : D = fillBalls I 3.6) (hne : D.Nonempty)
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function D) {a b : ℝ}
    (hval : ∀ᵐ x ∂volume.restrict D, a ≤ w.toFun x ∧ w.toFun x ≤ b) :
    ∀ᵐ x ∂volume.restrict D, a ≤ kit.fillComp I D w.toFun x ∧ kit.fillComp I D w.toFun x ≤ b := by
  have hdata := hHyp
  obtain ⟨H, hH, hIH, hI, _, _, _⟩ := hdata
  have hIn : I.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hD] at hx
    obtain ⟨β, hβ, _⟩ := mem_iUnion₂.mp hx
    exact ⟨β, hβ⟩
  have hpos : 0 < volume (D \ fillBalls I 3.20) := by
    rw [hD]
    exact volume_fillBalls_sdiff_plateaux_pos hI hIn (fun β hβ => expanded_radius_pos hH (hIH hβ))
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ :=
    (hfill hstanding n I D hHyp).2.2.2 w (Or.inl hD)
  exact (hc hD hpos).1 a b (ae_mono (Measure.restrict_mono_set volume sdiff_subset) hval)

/-- The absolute bound of the cut datum is retained both when the fill
component meets the cube boundary and when it is wholly contained. -/
theorem fillComp_ae_abs_le [Nonempty (Fin d)]
    {I : Set (Label d)} {D : Set (Vec d)} (hHyp : FillHypII p n I D)
    (hne : D.Nonempty)
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (w : H1Function D)
    (hw : FillIIInput I D w) {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ᵐ x ∂volume.restrict D, |w.toFun x| ≤ M) :
    ∀ᵐ x ∂volume.restrict D, |kit.fillComp I D w.toFun x| ≤ M := by
  by_cases hD : D = fillBalls I 3.6
  · have h := fillComp_ae_between_of_whole hHyp hD hne hfill hstanding w
      (hval.mono fun _ hx => abs_le.mp hx)
    exact h.mono fun _ hx => abs_le.mpr hx
  obtain ⟨_, hΦ, _, _, _, _, _, _, _, _, hd⟩ :=
    (hfill hstanding n I D hHyp).2.2.2 w hw
  have h := hd hD
  rw [eLpNorm_exponent_top hΦ.aestronglyMeasurable,
    eLpNorm_exponent_top w.memL2.aestronglyMeasurable] at h
  have hM' : eLpNormEssSup w.toFun (volume.restrict D) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_of_ae_bound (hval.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  filter_upwards [ae_le_eLpNormEssSup (f := kit.fillComp I D w.toFun) (μ := volume.restrict D)]
    with x hx
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans (h.trans hM'))
  simpa only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_ofReal hM] using ht

end IsotropicDrift.Foundations.DirichletCore

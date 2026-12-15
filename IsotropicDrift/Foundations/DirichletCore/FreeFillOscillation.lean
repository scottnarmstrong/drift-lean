/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.W1p.Basic
import IsotropicDrift.Foundations.DirichletCore.FreeFillPiece
import IsotropicDrift.Foundations.DirichletCore.FreeFill
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization

/-!
# Morrey bounds for the reflected free fill

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

/-- The comparison lift differs from the original datum by the oscillation at
the component radius, and its amplitude about one constant is bounded by the
cube oscillation. The datum used by the fill is the same one as in the trace. -/
theorem exists_freeFill_morrey_bounds (d : ℕ) (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ConstructionParams d} {n : ℕ} {H : Set (Label d)},
      IsAdmissibleHierarchy P.S n H →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ P kit.fillComp → κ.Standing P →
      ∀ (z : Vec d) {R r : ℝ}, 0 < R → 0 < r →
      let U := cube z R
      let W := cube z (3 * R)
      8 * uStar H U ≤ R → 8 * uStar H U ≤ r →
      ∀ (g : Vec d → ℝ) (gref : W1pFunction W (ENNReal.ofReal p)),
      EqOn gref.toFun (g ∘ foldCube z R) W → EqOn gref.toFun g U →
      let N := (eLpNorm (fun x => vecEuclideanNorm (gref.grad x)) (ENNReal.ofReal p)
        (volume.restrict W)).toReal
      ∃ t : ℝ,
        (∀ᵐ x ∂volume.restrict U, |freeFill kit H z R g x - g x| ≤ C * N * r ^ (1 - d / p)) ∧
        ∀ᵐ x ∂volume.restrict U,
          |freeFill kit H z R g x - t| ≤ C * N * (Real.sqrt d * (3 * R)) ^ (1 - d / p) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C₀, hC₀, hm⟩ := PoincareForms.exists_morrey_cube (show 2 ≤ d by omega) hp
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro P n H hH gap hg hg' hgap κ kit hfill hStanding z R r hR _ U W hRd hrd g gref href hfix N
  let a := 1 - (d : ℝ) / p
  let Γ := C₀ * N * (Real.sqrt d * (3 * R)) ^ a
  let Λ := C₀ * N * r ^ a
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ ((Nat.cast_nonneg d).trans_lt hp)).mpr
    (by simpa only [one_mul] using hp.le))
  have hU₀ := PoincareForms.isOpenBoundedConvexDomain_cube z R
  have hU : IsOpen U := hU₀.isOpen
  have hR₃ : 0 < 3 * R := by positivity
  have hUW : U ⊆ W := cube_subset_triple z hR
  let A := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  have hAW : A ⊆ W := active_fill_subset_triple hH hg hg' hgap z hR hRd
  have htop : volume W ≠ ⊤ := (PoincareForms.volume_cube_lt_top z hR₃).ne
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (show (2 : ℝ) ≤ p by
      exact (by exact_mod_cast (show 2 ≤ d by omega) : (2 : ℝ) ≤ d).trans hp.le))
  let ref := SobolevAdapt.w1pToH1 htop hp₂ gref
  obtain ⟨v, hv, _, hHolder⟩ := hm z (3 * R) hR₃ gref
  have hHolder' (x : Vec d) (hx : x ∈ W) (y : Vec d) (hy : y ∈ W) :
      |v x - v y| ≤ C₀ * N * vecEuclideanNorm (x - y) ^ a := hHolder x hx y hy
  have hzc : z ∈ W := PoincareForms.center_mem_cube z hR₃
  have hGlob (x : Vec d) (hx : x ∈ W) : |v x - v z| ≤ Γ :=
    (hHolder' x hx z hzc).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (vecEuclideanNorm_nonneg _)
        (PoincareForms.hasEuclideanDiameterLE_cube z hR₃ hx hzc) ha) (by dsimp only [N]; positivity))
  let I := {D : Set (Vec d) | ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x}
  have hI : I.Finite := finite_components_meeting
    (by norm_num : (0 : ℝ) < 3.6) (by norm_num) hH hU₀.isBoundedDomain.isBounded
  let : Fintype I := hI.fintype
  let G := freeFill kit H z R g
  have hPiece (D : I) : ∀ᵐ x ∂volume.restrict U, x ∈ U ∩ D.1 →
      |G x - g x| ≤ 2 * Λ ∧ |G x - v z| ≤ Γ := by
    obtain ⟨x, hx, he⟩ := D.2
    let C := connectedComponentIn (fillBalls H 3.6) x
    have hCA : C ⊆ A := fun _ h => mem_iUnion₂.mpr ⟨x, hx, h⟩
    have hxC := mem_connectedComponentIn hx.1
    have hCW := hCA.trans hAW
    have hC : IsOpen C :=
      (isOpen_biUnion (fun β (_ : β ∈ H) => isOpen_eBall β.center _)).connectedComponentIn
    have hLoc (y : Vec d) (hy : y ∈ C) : |v y - v x| ≤ Λ :=
      (hHolder' y (hCW hy) x (hCW hxC)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (vecEuclideanNorm_nonneg _)
          ((diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩ y hy x hxC).trans hrd) ha)
        (by dsimp only [N]; positivity))
    have hLiftBound (x₀ : Vec d) (S : ℝ)
        (hvB : ∀ y ∈ C, |v y - v x₀| ≤ S) :
        ∀ᵐ y ∂volume.restrict (U ∩ C), |G y - v x₀| ≤ S := by
      have hInput : ∀ᵐ y ∂volume.restrict C, v x₀ - S ≤ ref.toFun y ∧ ref.toFun y ≤ v x₀ + S := by
        filter_upwards [ae_mono (Measure.restrict_mono_set volume hCW) hv,
          ae_restrict_mem hC.measurableSet] with y he hy
        change v x₀ - S ≤ gref.toFun y ∧ gref.toFun y ≤ v x₀ + S
        rw [← he]
        obtain ⟨hl, hh⟩ := abs_le.mp (hvB y hy)
        exact ⟨by linarith only [hl], by linarith only [hh]⟩
      have hh := freeFill_ae_between_on_piece hH hfill hStanding z hR g ref href hAW hx hInput
      filter_upwards [hh] with y hy
      exact abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    have hG₁ := hLiftBound x Λ hLoc
    have hG₂ := hLiftBound z Γ (fun y hy => hGlob y (hCW hy))
    rw [show (D : Set (Vec d)) = C from he]
    apply ae_restrict_of_ae
    apply (ae_restrict_iff' (hU.inter hC).measurableSet).mp
    filter_upwards [hG₁, hG₂, ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hCW)) hv,
      ae_restrict_mem (hU.inter hC).measurableSet] with y hy hg' hvy hyC
    have hgEq : v y = g y := hvy.trans (hfix hyC.1)
    refine ⟨?_, hg'⟩
    calc
      _ = |(G y - v x) - (v y - v x)| := by rw [sub_sub_sub_cancel_right, hgEq]
      _ ≤ |G y - v x| + |v y - v x| := abs_sub _ _
      _ ≤ _ := (add_le_add hy (hLoc y hyC.2)).trans_eq (by ring)
  have hpAll := ae_all_iff.mpr hPiece
  have hBoth : ∀ᵐ x ∂volume.restrict U, |G x - g x| ≤ 2 * Λ ∧ |G x - v z| ≤ Γ := by
    filter_upwards [hpAll, ae_mono (Measure.restrict_mono_set volume hUW) hv,
      ae_restrict_mem hU.measurableSet] with x hx hxe hxU
    by_cases h : x ∈ A
    · obtain ⟨y, hy, hxC⟩ := mem_iUnion₂.mp h
      exact hx ⟨_, y, hy, rfl⟩ ⟨hxU, hxC⟩
    · have hG : G x = g x := by unfold G freeFill; exact ite_eq_right h
      rw [hG, ← hfix hxU, ← hxe]
      exact ⟨by rw [sub_self, abs_zero]; positivity, hGlob x (hUW hxU)⟩
  refine ⟨v z, hBoth.mono fun _ hx => hx.1.trans_eq ?_, hBoth.mono fun _ hx => hx.2.trans ?_⟩
  · dsimp only [Λ, a]; ring
  · dsimp only [Γ, a]
    have h := le_mul_of_one_le_left (show 0 ≤ C₀ * N * (Real.sqrt d * (3 * R)) ^ (1 - d / p) by
      dsimp only [N]; positivity) (show (1 : ℝ) ≤ 2 by norm_num)
    exact h.trans_eq (by ring)

end IsotropicDrift.Foundations.DirichletCore

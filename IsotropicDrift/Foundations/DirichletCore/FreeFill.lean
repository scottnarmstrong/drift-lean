/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.Mean
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The free fill of the reflected lift

The paper, Section 11 and
Section 15, using Section 8.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}

/-- The comparison cube is contained in the reflected cube of Section 15. -/
theorem cube_subset_triple (z : Vec d) {R : ℝ} (hR : 0 < R) :
    cube z R ⊆ cube z (3 * R) := by
  rw [PoincareForms.cube_eq_metric_ball z hR, PoincareForms.cube_eq_metric_ball z (by positivity)]
  apply Metric.ball_subset_ball
  linarith only [hR]

/-- The whole components used by the lift lie inside the tripled cube,
as claimed in Section 15. -/
theorem active_fill_subset_triple (hH : IsAdmissibleHierarchy p.S n H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    (z : Vec d) {R : ℝ} (hR : 0 < R) (hRstar : 8 * uStar H (cube z R) ≤ R) :
    (⋃ x ∈ fillBalls H 3.6 ∩ cube z R, connectedComponentIn (fillBalls H 3.6) x) ⊆
      cube z (3 * R) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  have hxC := mem_connectedComponentIn hx.1
  have hD := diameter_component_fill_le hH hg hg' hgap hx.1 ⟨x, hxC, hx.2⟩ y hyx x hxC
  have hdist : dist y x ≤ R := by
    rw [dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hD.trans hRstar)
  have hx' := hx.2
  rw [PoincareForms.cube_eq_metric_ball z hR, Metric.mem_ball] at hx'
  rw [PoincareForms.cube_eq_metric_ball z (by positivity), Metric.mem_ball]
  exact (dist_triangle y x z).trans_lt (by linarith only [hdist, hx'])

open scoped Classical in
/-- The even reflection and the whole-component fill glue to an H¹
representative of the fixed free fill in Section 11 and Section 15.
The gradient is the filled gradient on the active components and the
reflected gradient away from them. -/
theorem exists_h1_freeFill (hH : IsAdmissibleHierarchy p.S n H)
    {κ : KitConstants d} {kit : Kit d} (hfill : FillIISpec κ p kit.fillComp)
    (hstanding : κ.Standing p) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (g : H1Function (cube z R)) (gref : H1Function (cube z (3 * R)))
    (href : EqOn gref.toFun (g.toFun ∘ foldCube z R) (cube z (3 * R)))
    (hfix : EqOn gref.toFun g.toFun (cube z R))
    (hlocal : (⋃ x ∈ fillBalls H 3.6 ∩ cube z R, connectedComponentIn (fillBalls H 3.6) x) ⊆
      cube z (3 * R)) :
    let U := cube z R
    let A := ⋃ x ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) x
    let I := labelsInside H 3.6 A
    ∃ (G : H1Function U) (DΦ : Vec d → Vec d),
      G.toFun = freeFill kit H z R g.toFun ∧
      (∀ᵐ x ∂volume.restrict U, G.grad x = if x ∈ A then DΦ x else gref.grad x) ∧
      VecMemLp 2 A DΦ ∧
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) ∧
      vecLpNorm 2 A DΦ ≤ ENNReal.ofReal (κ.C ^ (n + 1)) *
        vecLpNorm 2 (A \ fillBalls I 3.20) gref.grad := by
  classical
  intro U A I
  let W := cube z (3 * R)
  have hWo := PoincareForms.isOpen_cube z (3 * R)
  have hUo := PoincareForms.isOpen_cube z R
  have hUb := cube_subset_triple z hR
  have hAb := (PoincareForms.isOpenBoundedConvexDomain_cube z (3 * R)).isBoundedDomain.isBounded.subset hlocal
  have hWin : IsFillWindow U := ⟨hUo, Or.inl ⟨z, R, hR, rfl⟩⟩
  obtain ⟨hEq, hAo, hCut⟩ := fill_window_geometry hH hAb hWin
  have hHyp : FillHypII p n I A := by
    obtain ⟨H₀, hH₀, hI, hFin, hs, hm, _⟩ := hCut
    exact ⟨H₀, hH₀, hI, hFin, hs, hm, Or.inl hEq.symm⟩
  let GR : Vec d → ℝ := g.toFun ∘ foldCube z R
  have hae : gref.toFun =ᵐ[volume.restrict A] GR :=
    (ae_restrict_mem hAo.measurableSet).mono fun x hx => href (hlocal hx)
  let refA := gref.restrict hAo hlocal
  let a : H1Function A :=
    ⟨GR, refA.grad, refA.memL2.ae_eq hae, refA.gradMemL2,
      Gluing.hasWeakGradientOn_congr refA.hasWeakGradient hae (Filter.EventuallyEq.rfl)⟩
  obtain ⟨DΦ, hFΦ, hDΦ, hWΦ, htrace, _, hnorm, hconst, _⟩ :=
    (hfill hstanding n I A hHyp).2.2.2 a (Or.inl hEq.symm)
  obtain ⟨v, ⟨hvA⟩, hv, hvD⟩ := htrace
  let v₀ := v.toH1Function.toH10Function (by
    change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
    rwa [W1pFunction.toW1pFunction_toH1Function])
  let vExt := v₀.zeroExtendToH1 hWo hAo hlocal
  let lift := (gref + vExt).restrict hUo hUb
  have hv' : ∀ᵐ x ∂volume.restrict U, x ∈ A →
      v.toFun x = kit.fillComp I A GR x - GR x := by
    have he : ∀ᵐ x ∂volume.restrict A, v.toFun x = kit.fillComp I A GR x - GR x := hv
    exact ae_restrict_of_ae ((ae_restrict_iff' hAo.measurableSet).mp he)
  have hGD' : ∀ᵐ x ∂volume.restrict U, x ∈ A → v.grad x = DΦ x - gref.grad x := by
    have he : ∀ᵐ x ∂volume.restrict A, v.grad x = DΦ x - gref.grad x := hvD
    exact ae_restrict_of_ae ((ae_restrict_iff' hAo.measurableSet).mp he)
  have hG : lift.toFun =ᵐ[volume.restrict U] freeFill kit H z R g.toFun := by
    filter_upwards [ae_restrict_mem hUo.measurableSet, hv'] with x hx hvx
    change gref.toFun x + A.indicator v.toFun x =
      (if x ∈ A then kit.fillComp I A GR x else g.toFun x)
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, ite_eq_left h, hvx h, href (hlocal h)]
      change GR x + (kit.fillComp I A GR x - GR x) = _
      rw [add_comm, sub_add_cancel]
    · rw [indicator_of_notMem h, ite_eq_right h, add_zero, hfix hx]
  have hGD : ∀ᵐ x ∂volume.restrict U, lift.grad x = if x ∈ A then DΦ x else gref.grad x := by
    filter_upwards [hGD'] with x hx
    change gref.grad x + A.indicator v.grad x = _
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, ite_eq_left h, hx h, add_comm, sub_add_cancel]
    · rw [indicator_of_notMem h, ite_eq_right h, add_zero]
  let G : H1Function U := ⟨freeFill kit H z R g.toFun, lift.grad, lift.memL2.ae_eq hG,
    lift.gradMemL2, Gluing.hasWeakGradientOn_congr lift.hasWeakGradient hG Filter.EventuallyEq.rfl⟩
  have hIF : I.Finite := by
    obtain ⟨_, _, _, hf, _⟩ := hHyp
    exact hf
  let vΦ : H1Function A := ⟨kit.fillComp I A GR, DΦ, hFΦ, hDΦ, hWΦ⟩
  let B (β : Label d) := eBall β.center (3.20 * (cRad d * β.radius))
  have hB (β : Label d) (hβ : β ∈ I) : B β ⊆ A := by
    intro x hx
    apply hβ.2
    exact (show vecEuclideanNorm (x - β.center) < _ from hx).trans
      (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ.1))
  have hP₀ : ∀ᵐ x ∂volume.restrict (fillBalls I 3.20), DΦ x = 0 := by
    apply (ae_restrict_biUnion_iff B hIF.countable _).mpr
    intro β hβ
    have hBo : IsOpen (B β) := isOpen_eBall _ _
    let : IsFiniteMeasure (volumeOn (B β)) :=
      isFiniteMeasure_restrict.mpr (hAb.measure_lt_top.trans_le' (measure_mono (hB β hβ))).ne
    obtain ⟨c, hc⟩ := hconst β hβ
    let u := vΦ.restrict hBo (hB β hβ)
    let w := H1Function.const (U := B β) c
    have he : u.toFun =ᵐ[volume.restrict (B β)] w.toFun := by
      filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hBo.measurableSet] with x hx hxB
      have hh := hx hxB
      rw [indicator_of_mem (hB β hβ hxB)] at hh
      exact hh
    exact RoughDrift.grad_ae_eq_of_ae_eq hBo u w he
  have hsub : U ∩ fillBalls H 3.20 ⊆ fillBalls I 3.20 := by
    intro x hx
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hx.2
    have hb' : x ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
      (show vecEuclideanNorm (x - β.center) < _ from hb).trans
        (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
    have hCA : connectedComponentIn (fillBalls H 3.6) x ⊆ A :=
      fun y hy => mem_iUnion₂.mpr ⟨x, ⟨mem_iUnion₂.mpr ⟨β, hβ, hb'⟩, hx.1⟩, hy⟩
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ, (ball_subset_component (by norm_num) hH hβ hb').trans hCA⟩, hb⟩
  have hPA : fillBalls I 3.20 ⊆ A := iUnion₂_subset hB
  have hPG : ∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0 := by
    have hOp : IsOpen (fillBalls H 3.20) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
    filter_upwards [ae_mono (Measure.restrict_mono_set volume inter_subset_left) hGD,
      ae_mono (Measure.restrict_mono_set volume hsub) hP₀,
      ae_restrict_mem (hUo.inter hOp).measurableSet] with x hx hx0 hxU
    exact (hx.trans (ite_eq_left (hPA (hsub hxU)))).trans hx0
  exact ⟨G, DΦ, rfl, hGD, hDΦ, hPG, hnorm⟩

end IsotropicDrift.Foundations.DirichletCore

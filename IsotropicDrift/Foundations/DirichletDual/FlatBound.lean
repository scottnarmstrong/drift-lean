/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.LiftEstimate
public import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
public import IsotropicDrift.Foundations.DirichletDual.PieceValue
import IsotropicDrift.Foundations.DirichletCore.GoodPieces
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.DirichletDual.FlatSplit
import IsotropicDrift.Foundations.DirichletDual.FormNorm
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The flattening estimate (e.end.flat)

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.Truncation
open IsotropicDrift.Foundations.ConstitutiveCore IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDual

private theorem closure_eBall_subset' {d : ℕ} {a : Vec d} {r : ℝ} {y : Vec d}
    (hy : y ∈ closure (eBall a r)) : vecEuclideanNorm (y - a) ≤ r :=
  closure_minimal (s := eBall a r) (t := {y | vecEuclideanNorm (y - a) ≤ r})
    (fun y hy => (show vecEuclideanNorm (y - a) < r from hy).le)
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) hy

/-- The flattening estimate e.end.flat (Section 15), for the unnormalized
`L²(U)` norm: `‖V - V^♭‖ ≤ C M² l 𝖣 + C k^{1/2} ρ_*^{d/2} Γ`, with `V^♭ = G + T (V - G)`. -/
theorem end_flat_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      (xU : Vec d) {R : ℝ}, 0 < R →
      let U := cube xU R
      IsAdmissibleHierarchy p.S n H →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ {r M L l : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M → L ^ 2 * r ≤ R → L * r ≤ l →
      ∀ (centers : Finset (Vec d)) {rs : ℝ}, 0 < rs → r ≤ rs →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      (∀ᵐ x ∂volume.restrict (U \ (⋃ o ∈ centers, eBall o rs)), ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      (¬ F =ᵐ[volume.restrict U] 0 → centers = ∅) →
      ∀ (V G Vflat : H1Function U),
      SameTrace V G → IsWeakSolution U c 0 F V →
      (∀ᵐ x ∂volume.restrict (U ∩ fillBalls H 3.20), G.grad x = 0) →
      (Vflat.toFun = fun x => G.toFun x +
        cutFill kit H U (fun y => V.toFun y - G.toFun y) x) →
      ∀ {Γ : ℝ}, 0 ≤ Γ →
      (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |V.toFun x| ≤ Γ ∧ |G.toFun x| ≤ Γ) →
      let D := Real.sqrt (∫ x in U, vecNormSq (G.grad x)) + R * Real.sqrt (∫ x in U, F x ^ 2)
      (eLpNorm (fun x => V.toFun x - Vflat.toFun x) 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * l * D + C * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ := by
  classical
  obtain ⟨C₁, hC₁, hEn⟩ := exists_lift_and_flat_energy_bound d hd
  obtain ⟨C₂, hC₂, hGP⟩ := exists_weighted_cutFill_good_pieces_bounds d hd
  obtain ⟨Cb, hCb, hVolAll⟩ := exists_sqrt_volume_enlarged_cover_le d
  refine ⟨C₂ * (C₁ + 2) + 4 * Cb, by positivity, ?_⟩
  intro p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L l hr hrad hM hL hk
    hscale hLl centers rs hrs hrsr c k B hk₀ hc hOff hFloor F hF hF0 V G Vflat hVG hV hG₀ hVflat
    Γ hΓ0 hΓ D
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hUb : Bornology.IsBounded U :=
    (PoincareForms.isOpenBoundedConvexDomain_cube xU R).isBoundedDomain.isBounded
  have hWin : IsFillWindow U := ⟨hU, Or.inl ⟨xU, R, hR, rfl⟩⟩
  let P := fillBalls H 3.20
  have hPo : IsOpen P := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  let Z : Set (Vec d) := U ∩ closure (⋃ o ∈ centers, eBall o rs)
  let B2 : Set (Vec d) := U ∩ ⋃ o ∈ centers, eBall o (2 * rs)
  -- energy bound
  have hFl : (F =ᵐ[volume.restrict U] 0) ∨ ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v := by
    by_cases h0 : F =ᵐ[volume.restrict U] 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hcen := hF0 h0
      have hBs : (⋃ o ∈ centers, eBall o rs) = ∅ := by
        rw [hcen]
        simp
      rw [hBs, sdiff_empty] at hFloor
      exact hFloor
  have hE := hEn xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale hk₀ hc hOff hF hFl
    V G Vflat hVG hV hG₀ hVflat
  dsimp only at hE
  obtain ⟨hA, -⟩ := hE
  -- the difference w = V - G
  obtain ⟨v, hv1, hv2⟩ := hVG
  let w : H1Function U := V - G
  have hwtoFun : w.toFun = fun x => V.toFun x - G.toFun x := rfl
  have hw : ∃ w₀ : H10Function U, w₀.toFun =ᵐ[volume.restrict U] w.toFun :=
    ⟨v, hv1.mono fun x hx => hx.symm⟩
  have hwD : ∀ᵐ x ∂volume.restrict U, w.grad x = V.grad x - G.grad x :=
    Filter.Eventually.of_forall fun x => rfl
  obtain ⟨tw0, htw0⟩ := exists_h10_cutFill hH hWin hAb hfill hStanding w hw
  let tw : H1Function U := tw0.toH1Function
  have htw : tw.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun := htw0
  -- the energy norm
  obtain ⟨ha, haN⟩ := eLpNorm_formMagnitude_diff_le hU hPo hk₀ hc hOff G V w hG₀ hwD
  let a := fun x => formMagnitude (symmPart (c x)) (w.grad x)
  have hGn : 0 ≤ Real.sqrt (∫ x in U, vecNormSq (G.grad x)) := Real.sqrt_nonneg _
  have hFn : 0 ≤ Real.sqrt (∫ x in U, F x ^ 2) := Real.sqrt_nonneg _
  have hD₀ : 0 ≤ D := add_nonneg hGn (mul_nonneg hR.le hFn)
  have hGD : Real.sqrt (∫ x in U, vecNormSq (G.grad x)) ≤ D :=
    le_add_of_nonneg_right (mul_nonneg hR.le hFn)
  have hMn : 0 ≤ M := zero_le_one.trans hM
  have haD : (eLpNorm a 2 (volume.restrict U)).toReal ≤ (C₁ + 2) * M * D := by
    have h1 : Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) ≤
        C₁ * M * D := hA
    have h2 := mul_le_mul_of_nonneg_left hGD (show (0 : ℝ) ≤ 2 by norm_num)
    have h3 : D ≤ M * D := le_mul_of_one_le_left hD₀ hM
    nlinarith only [haN, h1, h2, h3, hC₁, hD₀, hMn]
  -- the pieces
  let A : Set (Vec d) := ⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y
  let Iset : Set (Set (Vec d)) :=
    {D | ∃ x ∈ fillBalls H 3.6 ∩ U, D = connectedComponentIn (fillBalls H 3.6) x}
  have hIfin : Iset.Finite := finite_components_meeting (by norm_num) (by norm_num) hH hUb
  have hBallsO : IsOpen (fillBalls H 3.6) :=
    isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _
  let E := ⋃ (D : Set (Vec d)) (_ : ∃ x ∈ fillBalls H 3.6 ∩ U,
    D = connectedComponentIn (fillBalls H 3.6) x ∧ Disjoint D Z), U ∩ D
  have hEm : MeasurableSet E := by
    refine MeasurableSet.biUnion (hIfin.subset ?_).countable (fun D hD => ?_)
    · rintro D ⟨x, hx, he, _⟩
      exact ⟨x, hx, he⟩
    · obtain ⟨x, _, rfl, _⟩ := hD
      exact (hU.inter hBallsO.connectedComponentIn).measurableSet
  have hEU : E ⊆ U := iUnion₂_subset fun _ _ => inter_subset_left
  have hB2m : MeasurableSet B2 := hU.measurableSet.inter
    (isOpen_biUnion fun o (_ : o ∈ centers) => isOpen_eBall o _).measurableSet
  have hclo : ∀ z ∈ closure (⋃ o ∈ centers, eBall o rs),
      ∃ o ∈ centers, vecEuclideanNorm (z - o) ≤ rs := by
    intro z hz
    rw [centers.closure_biUnion] at hz
    obtain ⟨o, ho, hzo⟩ := mem_iUnion₂.mp hz
    exact ⟨o, ho, closure_eBall_subset' hzo⟩
  have hgeo : ∀ y ∈ fillBalls H 3.6 ∩ U, ∀ x ∈ connectedComponentIn (fillBalls H 3.6) y,
      x ∈ U → ¬ Disjoint (connectedComponentIn (fillBalls H 3.6) y) Z → x ∈ B2 := by
    intro y hy x hx hxU hnd
    obtain ⟨z, hzC, hzZ⟩ := Set.not_disjoint_iff.mp hnd
    obtain ⟨o, ho, hzo⟩ := hclo z hzZ.2
    have hxz : vecEuclideanNorm (x - z) ≤ 8 * uStar H U :=
      diameter_component_fill_le hH hg hg' hgap hy.1
        ⟨y, mem_connectedComponentIn hy.1, hy.2⟩ x hx z hzC
    refine ⟨hxU, mem_iUnion₂.mpr ⟨o, ho, ?_⟩⟩
    change vecEuclideanNorm (x - o) < 2 * rs
    have htri := vecEuclideanNorm_add_le (x - z) (z - o)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hxz, hrad, hrsr, hzo]
  have hcutid : ∀ x, x ∉ A → cutFill kit H U w.toFun x = w.toFun x := by
    intro x hx
    unfold cutFill
    exact ite_eq_right hx
  let f : Vec d → ℝ := fun x => w.toFun x - tw.toFun x
  have h0 : ∀ᵐ x ∂volume.restrict U, x ∉ E → x ∉ B2 → f x = 0 := by
    filter_upwards [htw, ae_restrict_mem hU.measurableSet] with x htx hxU hxE hxB2
    by_cases hxA : x ∈ A
    · exfalso
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxA
      by_cases hdis : Disjoint (connectedComponentIn (fillBalls H 3.6) y) Z
      · exact hxE (mem_iUnion₂.mpr ⟨_, ⟨y, hy, rfl, hdis⟩, hxU, hxy⟩)
      · exact hxB2 (hgeo y hy x hxy hxU hdis)
    · change w.toFun x - tw.toFun x = 0
      rw [htx, hcutid x hxA, sub_self]
  have hbd : ∀ᵐ x ∂volume.restrict U, x ∈ B2 \ E → |f x| ≤ 4 * Γ := by
    by_cases hcn : centers.Nonempty
    · have hVGb := hΓ hcn
      have hwb : ∀ᵐ x ∂volume.restrict U, |w.toFun x| ≤ 2 * Γ :=
        hVGb.mono fun x hx => by
          change |V.toFun x - G.toFun x| ≤ 2 * Γ
          exact (abs_sub _ _).trans (by linarith only [hx.1, hx.2])
      have hpiece : ∀ᵐ x ∂volume.restrict U, ∀ D ∈ Iset, x ∈ U ∩ D →
          |cutFill kit H U w.toFun x| ≤ 2 * Γ := by
        rw [ae_ball_iff hIfin.countable]
        intro D hD
        obtain ⟨y, hy, rfl⟩ := hD
        have h := cutFill_abs_le_on_piece hH hWin hAb hfill hStanding w hw
          (by linarith only [hΓ0]) hwb hy
        exact ae_restrict_of_ae ((ae_restrict_iff'
          (hU.inter hBallsO.connectedComponentIn).measurableSet).mp h)
      filter_upwards [htw, hpiece, hwb, ae_restrict_mem hU.measurableSet] with x htx hpc hwx hxU hx
      by_cases hxA : x ∈ A
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxA
        have h1 := hpc _ ⟨y, hy, rfl⟩ ⟨hxU, hxy⟩
        change |w.toFun x - tw.toFun x| ≤ 4 * Γ
        rw [htx]
        exact (abs_sub _ _).trans (by linarith only [hwx, h1])
      · change |w.toFun x - tw.toFun x| ≤ 4 * Γ
        rw [htx, hcutid x hxA, sub_self, abs_zero]
        linarith only [hΓ0]
    · refine Filter.Eventually.of_forall fun x hx => ?_
      exfalso
      obtain ⟨o, ho, _⟩ := mem_iUnion₂.mp hx.1.2
      exact hcn ⟨o, ho⟩
  have hf : AEStronglyMeasurable f (volume.restrict U) :=
    w.memL2.aestronglyMeasurable.sub tw.memL2.aestronglyMeasurable
  have hbd' : ∀ᵐ x ∂(volume.restrict U).restrict (B2 \ E), |f x| ≤ 4 * Γ :=
    (ae_restrict_iff' (hB2m.diff hEm)).mpr hbd
  have hsplit := eLpNorm_two_le_add_of_support hf hEm hB2m h0 hbd'
  have hres : (volume.restrict U).restrict E = volume.restrict E := by
    rw [Measure.restrict_restrict hEm, inter_eq_left.mpr hEU]
  rw [hres] at hsplit
  -- good pieces
  have hoff : ∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
      vecEuclideanNorm (w.grad x) ≤ 3 * |a x| := by
    filter_upwards [hOff] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)).trans (hx.1 _)
  have hfloor : ∀ᵐ x ∂volume.restrict (U \ Z), vecEuclideanNorm (w.grad x) ≤ L * |a x| := by
    have hsub : U \ Z ⊆ U \ ⋃ o ∈ centers, eBall o rs :=
      fun x hx => ⟨hx.1, fun h => hx.2 ⟨hx.1, subset_closure h⟩⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hFloor] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact hx _
  have hGPres := hGP hH hWin hUb hg hg' hgap hfill hStanding w hw tw htw Z hr hrad hM hL hk
    ha.aestronglyMeasurable hoff hfloor
  dsimp only at hGPres
  have hGP2 := hGPres.2
  -- assemble
  have hT1 : (eLpNorm f 2 (volume.restrict E)).toReal ≤
      C₂ * M * L * r * (eLpNorm a 2 (volume.restrict U)).toReal := by
    have hmono : eLpNorm a 2 (volume.restrict E) ≤ eLpNorm a 2 (volume.restrict U) :=
      eLpNorm_mono_measure a (Measure.restrict_mono_set volume hEU)
    have h : eLpNorm f 2 (volume.restrict E) ≤
        ENNReal.ofReal (C₂ * M * L * r) * eLpNorm a 2 (volume.restrict U) :=
      hGP2.trans (by gcongr)
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C₂ * M * L * r)) ha.eLpNorm_ne_top
    have ht := ENNReal.toReal_mono hfin h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at ht
  obtain ⟨hVfin, hVsq⟩ := hVolAll centers hrs
  have hB2le : (volume.restrict U) B2 ≤ volume (⋃ c ∈ centers, eBall c (2 * rs)) := by
    rw [Measure.restrict_apply hB2m]
    exact measure_mono (inter_subset_left.trans inter_subset_right)
  have hT2 : (ENNReal.ofReal (4 * Γ) * (volume.restrict U) B2 ^ (1 / 2 : ℝ)).toReal ≤
      4 * Γ * (Cb * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (ENNReal.toReal_mono hVfin hB2le)).trans hVsq)
      (by positivity)
  have hfL : MemLp f 2 (volume.restrict U) := w.memL2.sub tw.memL2
  have hfin1 : eLpNorm f 2 (volume.restrict E) ≠ ⊤ :=
    ne_top_of_le_ne_top hfL.eLpNorm_ne_top
      (eLpNorm_mono_measure f (Measure.restrict_mono_set volume hEU))
  have hfin2 : ENNReal.ofReal (4 * Γ) * (volume.restrict U) B2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top hVfin hB2le))
  have hsum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hsplit
  rw [ENNReal.toReal_add hfin1 hfin2] at hsum
  have hlhs : (eLpNorm (fun x => V.toFun x - Vflat.toFun x) 2 (volume.restrict U)).toReal =
      (eLpNorm f 2 (volume.restrict U)).toReal := by
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [htw] with x htx
    change V.toFun x - Vflat.toFun x = w.toFun x - tw.toFun x
    rw [htx, congrFun hVflat x]
    change _ = V.toFun x - G.toFun x - cutFill kit H U (fun y => V.toFun y - G.toFun y) x
    ring
  rw [hlhs]
  have hLr : 0 ≤ L * r := mul_nonneg (zero_le_one.trans hL) hr.le
  have hl0 : 0 ≤ l := hLr.trans hLl
  have hMD : 0 ≤ M ^ 2 * l * D := by positivity
  have hS : 0 ≤ Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ := by positivity
  have h1 : C₂ * M * L * r * (eLpNorm a 2 (volume.restrict U)).toReal ≤
      C₂ * (C₁ + 2) * M ^ 2 * l * D := by
    calc C₂ * M * L * r * (eLpNorm a 2 (volume.restrict U)).toReal
        ≤ C₂ * M * L * r * ((C₁ + 2) * M * D) :=
          mul_le_mul_of_nonneg_left haD (by positivity)
      _ = C₂ * (C₁ + 2) * M ^ 2 * (L * r) * D := by ring
      _ ≤ C₂ * (C₁ + 2) * M ^ 2 * l * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLl (by positivity)) hD₀
  have h2 : 4 * Γ * (Cb * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2)) =
      4 * Cb * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ) := by ring
  have h3 : 0 ≤ Cb * (M ^ 2 * l * D) := mul_nonneg hCb hMD
  calc (eLpNorm f 2 (volume.restrict U)).toReal
      ≤ (eLpNorm f 2 (volume.restrict E)).toReal +
          (ENNReal.ofReal (4 * Γ) * (volume.restrict U) B2 ^ (1 / 2 : ℝ)).toReal := hsum
    _ ≤ C₂ * (C₁ + 2) * M ^ 2 * l * D +
          4 * Cb * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ) :=
        add_le_add (hT1.trans h1) (hT2.trans_eq h2)
    _ ≤ (C₂ * (C₁ + 2) + 4 * Cb) * M ^ 2 * l * D +
          (C₂ * (C₁ + 2) + 4 * Cb) * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ := by
        have e1 : (C₂ * (C₁ + 2) + 4 * Cb) * M ^ 2 * l * D =
            C₂ * (C₁ + 2) * M ^ 2 * l * D + 4 * (Cb * (M ^ 2 * l * D)) := by ring
        have e2 : (C₂ * (C₁ + 2) + 4 * Cb) * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ =
            C₂ * (C₁ + 2) * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ) +
              4 * Cb * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ) := by ring
        have h4 : 0 ≤ C₂ * (C₁ + 2) * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2) * Γ) := by
          positivity
        rw [e1, e2]
        linarith only [h3, h4]


end IsotropicDrift.Foundations.DirichletDual

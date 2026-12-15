/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.Excess.GeometryFacts
public import IsotropicDrift.Proofs.UpdateOverlapSup.GradientStep
public import IsotropicDrift.Proofs.UpdateOverlapSup.OneStep
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateOverlapSup.GradientCover
import IsotropicDrift.Proofs.UpdateOverlapSup.Restriction
import IsotropicDrift.Proofs.UpdateOverlapSup.SupBound
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateTrialCap.Cap
import IsotropicDrift.Proofs.UpdateTrialCap.Geometry
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound
import IsotropicDrift.Proofs.UpdateTrialCap.Maximum

/-!
# The supremum and gradient half of the overlap estimate

Section 11 (`e.upd.overlap`, "Supremum", "The gradient bound follows"), in
Step 6 of the proof of `p.update`.  For two trials `φ_{z'}`, `φ_{z₀}` of the substep `ν`
(zero-data solutions on `B_{6S}(z)`, coefficient `a_n^{Z,t}`, common load `f_ν` vanishing on
`⋃𝒟_n`) with `|z' - z₀| ≤ 2.1 S`, `u = φ_{z'} - φ_{z₀}`, `V_ϱ = B_{ϱS}(z₀)` and
`X ≥ ‖1_{E_a} u‖_{L̲^q(V_2)}`, `E_a = V_2 ∖ H(3.6)`, `q = (2d)'`:
`‖u‖_{L^∞(V_{1.8})} + S ‖1_{V_ext} ∇u‖_{L̲^{4d}(V_{1.5})} ≤ C (X + (1+l)^{-2} D)`,
where `S ‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ D` for both centres (the paper: `D = C l d_ν`).
The bound on `X` is the duality half of `e.upd.overlap` (Section 11), a hypothesis
here.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The old balls are attached to a ball of the hierarchy of comparable radius. -/
theorem ovSup_oldBalls_radius (hd : 3 ≤ d) (p : ConstructionParams d) {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H) :
    ∀ β ∈ oldBalls p H, ∃ β' ∈ H, β.radius ≤ cRad d * cAttach d * β'.radius := by
  rintro β ⟨B, hB, rfl⟩
  have h := retained_member_bounds (t := 2.50) hd hH (nominalList_isRescaledList hH.1)
    (by linarith only [one_le_cAttach d]) (by norm_num) le_rfl hB
  exact ⟨B.label, h.1, h.2.2.1⟩

/-- The holes lie in `H(4)` (Section 11: `𝒦_n ⊆ ⋃𝒟_n ⊆ H(3.20)`). -/
theorem ovSup_holeUnion_subset_hFour {K : DimensionalConstants d} {α : ℝ}
    {T : ScaleParameters K α} (hG : GeometryFacts T) (p : ConstructionParams d) {n : ℕ}
    {st : State d} (hH : IsAdmissibleHierarchy T n st.labels) :
    holeUnion p st ⊆ overlapHFour st.labels := by
  intro x hx
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx
  obtain ⟨⟨β, hβ, hc, hr⟩, hsub⟩ := hG.roots n st.labels hH D hD
  have h : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius := hsub hxD
  rw [hc, hr] at h
  refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
  have h0 : 0 < cRad d * β.radius := mul_pos (cRad_pos d) (hH.1.1 β hβ).1
  change vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius)
  linarith only [h, h0]

/-- Half of every ball whose radius is large compared with the balls it meets lies off `H(4)`
(Lemma `l.hierarchy`(c), used for `E_a` at Section 11). -/
theorem ovSup_half_hFour {K : DimensionalConstants d} {α : ℝ} {T : ScaleParameters K α}
    (hG : GeometryFacts T) {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy T n H)
    (y : Vec d) (s : ℝ) (hs : 0 < s) (hsmall : ∀ β ∈ H, 16 * (cRad d * β.radius) ≤ s) :
    volume (eBall y s) / 2 ≤ volume (eBall y s \ overlapHFour H) := by
  have hcR1 : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hcA := one_le_cAttach d
  have h6 : 4 * cRad d ≤ 6 * cRad d * cAttach d := by
    have h1 : 6 * cRad d * 1 ≤ 6 * cRad d * cAttach d :=
      mul_le_mul_of_nonneg_left hcA (by linarith only [hcR1])
    linarith only [h1, hcR1]
  have h := hG.half n H hH y s hs (4 * cRad d) (by linarith only [hcR1]) h6
    (fun β hβ _ => by
      have := hsmall β hβ
      linarith only [this])
  have he : ballUnion (4 * cRad d) H = overlapHFour H := by
    unfold ballUnion overlapHFour
    refine iUnion₂_congr fun β _ => ?_
    rw [mul_assoc]
  rwa [he] at h

/-- **The supremum and gradient half of `e.upd.overlap`** (Section 11; see
the module docstring). -/
theorem ovSup_overlap_sup (hd : 3 ≤ d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ (ν : ℕ) (z₀ z' : Fin d → ℤ),
      let S := substepScale p n (ν + 1)
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
      ∀ f : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ holeUnion p st → f x = 0) →
      ∀ (φ₀ : Vec d → ℝ) (dφ₀ : Vec d → Vec d) (φ' : Vec d → ℝ) (dφ' : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint z₀) (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ₀ dφ₀ →
      IsDirichletSolution (eBall (latticePoint z') (6 * S))
          (fun x => (trialCoeff σ Pm st ω x).transpose) f
          (fun _ => 0) (fun _ => 0) (fun _ => 0) φ' dφ' →
      ∀ D : ℝ, 0 ≤ D →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (6 * S)) f ≤
        ENNReal.ofReal D →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z') (6 * S)) f ≤
        ENNReal.ofReal D →
      ∀ X : ℝ, 0 ≤ X →
      avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall (latticePoint z₀) (2 * S))
          ((eBall (latticePoint z₀) (2 * S) \ ballUnion (3.6 * cRad d) st.labels).indicator
            (fun x => φ' x - φ₀ x)) ≤ ENNReal.ofReal X →
      VecMemLp (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
          (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ∧
        eLpNorm (fun x => φ' x - φ₀ x) ⊤
              (volume.restrict (eBall (latticePoint z₀) (9 / 5 * S))) +
            ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (3 / 2 * S))
              (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x)) ≤
          ENNReal.ofReal (C * (X + 1 / (1 + substepRatio p n ν) ^ 2 * D)) := by
  obtain ⟨Cs, hCs, hsup⟩ := ovSup_sup_bound hd
  obtain ⟨Cg, hCg, hgrad⟩ := ovSup_gradient_cover hd
  set κE := (p_extension hd).choose with hκE
  set ext := (p_extension hd).choose_spec.choose with hext
  have hExt : ∀ p, ExtSpec κE p ext := (p_extension hd).choose_spec.choose_spec
  obtain ⟨Cm, hCm, hmax⟩ := trialCap_maximum_bound hd κE
  refine ⟨ovSupKit hd, (1 + Cg) * (Cs + 6 * Cm + 6 * Cm), by positivity, ?_⟩
  refine ForHierarchyScales.mono (ForHierarchyScales.and hsup (ForHierarchyScales.and hgrad
    (ForHierarchyScales.and (trialCap_obstacles hd) (ForHierarchyScales.and (ovSup_scales hd)
      (forHierarchyScales_geometryFacts hd))))) ?_
  intro K α T ⟨hsup, hgrad, hobs, hscale, hG⟩ E η Λ n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep
    hρ hskew hH3 ν z₀ z' S hz f hf₀ hf' hfz φ₀ dφ₀ φ' dφ' h₀ h' D hD hD₀ hD' X hX0 hX
  obtain ⟨hpair, hU, h12, hholes⟩ := hobs E η Λ n st hH
  set Bs₁ := retainedLabels 1.60 (nominalList st.labels) with hBs₁
  set Bs₂ := oldBalls p st.labels with hBs₂
  obtain ⟨hl, -, -, -⟩ := ovSup_substep_facts p n ν
  set l := substepRatio p n ν with hldef
  have hS : 0 < S := by
    unfold S substepScale ScaleParameters.r
    positivity
  obtain ⟨hm9, hm10, hrad⟩ := hscale E η Λ n ν
  -- the geometry of the obstacles
  have hK₂Z : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₂ →
      x ∈ overlapHFour st.labels := by
    filter_upwards [hholes] with x hx hxK
    exact ovSup_holeUnion_subset_hFour hG p hH (hx hxK)
  have hK₁Z : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₁ →
      x ∈ overlapHFour st.labels := by
    filter_upwards [hK₂Z] with x hx h1 using hx (h12 h1)
  -- the common ball `V_{3.9}`
  set z : Vec d := latticePoint z₀ with hzdef
  have h6 : 0 < 6 * S := by positivity
  have hB₀ : IsOpen (eBall z (6 * S)) := Foundations.HarnackCore.isOpen_eBall _ h6
  have hB' : IsOpen (eBall (latticePoint z') (6 * S)) :=
    Foundations.HarnackCore.isOpen_eBall _ h6
  have hV : IsOpen (eBall z (39 / 10 * S)) :=
    Foundations.HarnackCore.isOpen_eBall z (by positivity)
  have hV₀ : eBall z (39 / 10 * S) ⊆ eBall z (6 * S) :=
    Foundations.HarnackCore.eBall_mono_radius z (by linarith only [hS])
  have hV' : eBall z (39 / 10 * S) ⊆ eBall (latticePoint z') (6 * S) := by
    intro x hx
    have hx' : vecEuclideanNorm (x - z) < 39 / 10 * S := hx
    change vecEuclideanNorm (x - latticePoint z') < 6 * S
    have h := vecEuclideanNorm_add_le (x - z) (z - latticePoint z')
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm z] at h
    linarith only [h, hx', hz]
  have hVb : Bornology.IsBounded (eBall z (39 / 10 * S)) :=
    Metric.isBounded_ball.subset (show eBall z (39 / 10 * S) ⊆ Metric.ball z (39 / 10 * S) from
      fun x hx => by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm (x - z)).trans_lt hx)
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ1 hσpos hPm hrep.1
    hrep.2.1 hρ hskew hV hVb
  have hnear := trialCap_trialCoeff_near_identity (p := p) (n := n) (σ := σ) (Pm := Pm)
    (by omega) hω hΛ1 hΛ hσ hρ hskew hH3
  have hnearV : ∀ᵐ x ∂volume.restrict (eBall z (39 / 10 * S)), x ∉ obstacleSet Bs₁ →
      OpNormLe ((trialCoeff σ Pm st ω x).transpose - 1) (2 * K.cEff) := by
    filter_upwards [ae_restrict_of_ae hnear] with x hx hxK
    exact hx fun hxU => hxK (hU hxU)
  have hfV : MemVectorL2On (eBall z (39 / 10 * S)) f := by
    have : IsFiniteMeasure (volume.restrict (eBall z (39 / 10 * S))) :=
      isFiniteMeasure_restrict.mpr hVb.measure_lt_top.ne
    intro i
    exact ((hf₀ i).mono_measure (Measure.restrict_mono_set _ hV₀)).mono_exponent
      (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  -- the difference of the trials
  obtain ⟨u, huf, hug, husol⟩ := ovSup_trial_difference hB' hB₀ hV hV' hV₀ hA hfV h' h₀
  -- the supremum on `V_{1.8}`
  have hs := hsup E η Λ n hκ Bs₁ Bs₂ hpair h12 st.labels hH hK₂Z
    (ovSup_oldBalls_radius hd p hH) (ovSup_half_hFour hG hH) z S l hS
    (zero_le_one.trans hl) hm9 (hrad st.labels hH) hμ hA hnearV u husol
  rw [huf] at hs
  -- the maximum bound of the trials on `V_2`
  have htrial : ∀ (w : Fin d → ℤ) (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
      VecMemLp (2 * d : ℕ) (eBall (latticePoint w) (6 * S)) f →
      IsDirichletSolution (eBall (latticePoint w) (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) f
        (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint w) (6 * S)) f ≤
        ENNReal.ofReal D →
      eLpNorm φ ⊤ (volume.restrict (eBall (latticePoint w) (6 * S))) ≤
        ENNReal.ofReal (6 * Cm * D) := by
    intro w φ dφ hf hsol hDw
    have hB : IsOpen (eBall (latticePoint w) (6 * S)) :=
      Foundations.HarnackCore.isOpen_eBall _ h6
    have hBb : Bornology.IsBounded (eBall (latticePoint w) (6 * S)) :=
      Metric.isBounded_ball.subset (show eBall (latticePoint w) (6 * S) ⊆
        Metric.ball (latticePoint w) (6 * S) from fun x hx => by
          rw [Metric.mem_ball, dist_eq_norm]
          exact (norm_le_vecEuclideanNorm (x - latticePoint w)).trans_lt hx)
    obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive (p := p) hω hΛ1 hσpos hPm hrep.1
      hrep.2.1 hρ hskew hB hBb
    have hfloor : ∀ᵐ x ∂volume.restrict (eBall (latticePoint w) (6 * S)),
        x ∉ obstacleSet Bs₂ → ∀ v : Vec d,
          1 / 2 * vecNormSq v ≤
            vecDot v (matVecMul ((trialCoeff σ Pm st ω x).transpose) v) := by
      filter_upwards [ae_restrict_of_ae hnear] with x hx hxK
      exact (trialCap_near_identity (by linarith only [K.cEff_le])
        (hx fun hxU => hxK (h12 (hU hxU)))).1
    have hfK : ∀ᵐ x ∂volume.restrict (eBall (latticePoint w) (6 * S)),
        x ∈ obstacleSet Bs₂ → f x = 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hholes, hfz] with x hx hfx hxK
      exact hfx (hx hxK)
    have h := hmax p n Bs₂ (ovSupKit_standing_extension hd hκ)
      (oldBalls_isFixedObstacleBalls p n st hH) ext (hExt p) (latticePoint w) (6 * S) h6 _ μ M
      hμ hA hfloor f hf hfK φ dφ hsol
    refine h.trans ?_
    rw [show Cm * (6 * S) = 6 * Cm * S by ring, ENNReal.ofReal_mul (by positivity),
      mul_assoc, ENNReal.ofReal_mul (p := 6 * Cm) (by positivity)]
    exact mul_le_mul' le_rfl hDw
  have h20₀ : eBall z (2 * S) ⊆ eBall z (6 * S) :=
    Foundations.HarnackCore.eBall_mono_radius z (by linarith only [hS])
  have h20' : eBall z (2 * S) ⊆ eBall (latticePoint z') (6 * S) :=
    (Foundations.HarnackCore.eBall_mono_radius z (by linarith only [hS])).trans hV'
  have h2V : eBall z (2 * S) ⊆ eBall z (39 / 10 * S) :=
    Foundations.HarnackCore.eBall_mono_radius z (by linarith only [hS])
  have hsup2 : eLpNorm (fun x => φ' x - φ₀ x) ⊤ (volume.restrict (eBall z (2 * S))) ≤
      ENNReal.ofReal (6 * Cm * D + 6 * Cm * D) := by
    have hsub := eLpNorm_sub_le (f := φ') (g := φ₀) (p := ⊤)
      (μ := volume.restrict (eBall z (2 * S))) le_top
    refine hsub.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h20')).trans
        (htrial z' φ' dφ' hf' h' hD'))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h20₀)).trans
        (htrial z₀ φ₀ dφ₀ hf₀ h₀ hD₀))
  -- the gradient
  obtain ⟨hmem, hg⟩ := hgrad E η Λ n hκ Bs₁ Bs₂ hpair st.labels hH hK₁Z z S hS hm10 hμ hA
    hnearV u husol
  have hVext : Vext p st.labels = (obstacleSet Bs₂)ᶜ := by
    rw [Vext, hBs₂, ← obstacleSet_oldBalls p st]
  rw [hug, ← hVext] at hmem
  rw [hug, huf, ← hVext] at hg
  refine ⟨hmem, ?_⟩
  set Msup := eLpNorm (fun x => φ' x - φ₀ x) ⊤ (volume.restrict (eBall z (9 / 5 * S)))
    with hMsup
  set Y : ℝ := X + 1 / (1 + l) ^ 2 * D with hY
  have hfac : 0 ≤ 1 / (1 + l) ^ 2 := by positivity
  have hY0 : 0 ≤ Y := add_nonneg hX0 (mul_nonneg hfac hD)
  have hMY : Msup ≤ ENNReal.ofReal ((Cs + 6 * Cm + 6 * Cm) * Y) := by
    refine hs.trans ?_
    refine (add_le_add (mul_le_mul' le_rfl hX) (mul_le_mul' le_rfl hsup2)).trans ?_
    rw [← ENNReal.ofReal_mul hCs.le, ← ENNReal.ofReal_mul hfac,
      ← ENNReal.ofReal_add (mul_nonneg hCs.le hX0) (mul_nonneg hfac (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ Cs * (1 / (1 + l) ^ 2 * D) := mul_nonneg hCs.le (mul_nonneg hfac hD)
    have h2 : 0 ≤ (6 * Cm + 6 * Cm) * X := mul_nonneg (by positivity) hX0
    rw [hY]
    linear_combination h1 + h2
  calc Msup + ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall z (3 / 2 * S))
          (vecIndicator (Vext p st.labels) (fun x => dφ' x - dφ₀ x))
      ≤ Msup + ENNReal.ofReal Cg * Msup := add_le_add le_rfl hg
    _ = ENNReal.ofReal (1 + Cg) * Msup := by
        rw [ENNReal.ofReal_add zero_le_one hCg.le, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ENNReal.ofReal (1 + Cg) * ENNReal.ofReal ((Cs + 6 * Cm + 6 * Cm) * Y) :=
        mul_le_mul' le_rfl hMY
    _ = ENNReal.ofReal ((1 + Cg) * (Cs + 6 * Cm + 6 * Cm) * Y) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]

end IsotropicDrift.UpdateOverlap

end

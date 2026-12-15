/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FillFacts
import IsotropicDrift.Proofs.Fill.FieldOperators
import Mathlib.MeasureTheory.Function.L2Space
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.DualSupport

/-!
# Fields vanishing on `H(9)` are fixed by the fills

The paper, Section 12: "A field vanishing on `H(9)` is fixed by `𝓛`: by (b)
off `closure H(8)`, and by the componentwise action on `H(9)`. By duality, `𝓛*` is the identity
off `H(9)`, and it fixes such fields because `𝓛` is the identity off `closure H(8)`."
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

theorem vecMemLp_mono_exponent {Ω : Set (Vec d)} (hfin : volume Ω ≠ ⊤) {s t : ℝ≥0∞}
    (hst : t ≤ s) {Y : Vec d → Vec d} (h : VecMemLp s Ω Y) : VecMemLp t Ω Y := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin
  exact fun i => (h i).mono_exponent hst

theorem fillDomL_of_two (hd : 3 ≤ d) {Ω : Set (Vec d)} (hfin : volume Ω ≠ ⊤)
    {Y : Vec d → Vec d} (h : VecMemLp 2 Ω Y) : FillDomL Ω Y :=
  vecMemLp_mono_exponent hfin (conjExp_four_mul_le_two hd) h

theorem integrable_vecDot_of_two {Ω : Set (Vec d)} {A B : Vec d → Vec d}
    (hA : VecMemLp 2 Ω A) (hB : VecMemLp 2 Ω B) :
    Integrable (fun x => vecDot (A x) (B x)) (volume.restrict Ω) := by
  unfold vecDot
  exact integrable_finsetSum _ fun i _ => (hA i).integrable_mul (hB i)

theorem vecMemLp_zero {Ω : Set (Vec d)} {s : ℝ≥0∞} : VecMemLp s Ω (fun _ => (0 : Vec d)) :=
  fun _ => (MemLp.zero : MemLp (fun _ : Vec d => (0 : ℝ)) s _)

/-- The fills of the zero field vanish almost everywhere. -/
theorem fill_zero_ae (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ}
    {I : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω) :
    L I Ω (fun _ => 0) =ᵐ[volume.restrict Ω] (fun _ => 0) ∧
      Ls I Ω (fun _ => 0) =ᵐ[volume.restrict Ω] (fun _ => 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlin, -⟩ := hspec hst n I Ω hI
  obtain ⟨h1, h2⟩ := hlin (fun _ => 0) (fun _ => 0) vecMemLp_zero vecMemLp_zero 1
  have e : (fun x : Vec d => (0 : Vec d) + (1 : ℝ) • (0 : Vec d)) = fun _ => 0 := by
    funext x; simp
  rw [e] at h1 h2
  constructor
  · filter_upwards [h1] with x hx
    have : L I Ω (fun _ => 0) x = L I Ω (fun _ => 0) x + L I Ω (fun _ => 0) x := by
      simpa using hx
    simpa using this
  · filter_upwards [h2] with x hx
    have : Ls I Ω (fun _ => 0) x = Ls I Ω (fun _ => 0) x + Ls I Ω (fun _ => 0) x := by
      simpa using hx
    simpa using this

theorem fillBalls_mono_set {I J : Set (Label d)} (hJ : J ⊆ I) (c : ℝ) :
    fillBalls J c ⊆ fillBalls I c :=
  biUnion_subset_biUnion_left hJ

theorem FillHypI.mono {n : ℕ} {I J : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω)
    (hJ : J ⊆ I) : FillHypI p n J Ω := by
  obtain ⟨hfin, ⟨H, hH, hIH⟩, hΩ, hclos⟩ := hI
  exact ⟨hfin.subset hJ, ⟨H, hH, hJ.trans hIH⟩, hΩ,
    (closure_mono (fillBalls_mono_set hJ 9)).trans hclos⟩

/-- `𝓛` and `𝓛*` annihilate a field vanishing on `H(9)`, on `H(9)`. -/
theorem fill_zero_on_nine (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p) {n : ℕ}
    {I : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω)
    (hpos : ∀ β ∈ I, 0 < β.radius) {Y : Vec d → Vec d} (hY : FillDomL Ω Y)
    (hz : ∀ᵐ x ∂volume.restrict (fillBalls I 9), Y x = 0) :
    L I Ω Y =ᵐ[volume.restrict (fillBalls I 9)] (fun _ => 0) ∧
      Ls I Ω Y =ᵐ[volume.restrict (fillBalls I 9)] (fun _ => 0) := by
  have hclos : closure (fillBalls I 9) ⊆ Ω := hI.2.2.2
  have hsub : fillBalls I 9 ⊆ Ω := subset_closure.trans hclos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcL, hcLs, -⟩ := hspec hst n I Ω hI
  have hz0 : FillDomL Ω (fun _ => (0 : Vec d)) := vecMemLp_zero
  have key : ∀ β ∈ I, (∀ᵐ x ∂volume.restrict
        (connectedComponentIn (fillBalls I 9) β.center), L I Ω Y x = 0) ∧
      ∀ᵐ x ∂volume.restrict (connectedComponentIn (fillBalls I 9) β.center),
        Ls I Ω Y x = 0 := by
    intro β hβ
    set C := connectedComponentIn (fillBalls I 9) β.center with hC
    have hCsub : C ⊆ fillBalls I 9 := connectedComponentIn_subset _ _
    have hr : 0 < 9 * (cRad d * β.radius) :=
      mul_pos (by norm_num) (mul_pos (cRad_pos d) (hpos β hβ))
    have hcen : β.center ∈ fillBalls I 9 := mem_iUnion₂.mpr ⟨β, hβ, eBall_center_mem hr⟩
    have hYC : Y =ᵐ[volume.restrict C] (fun _ => 0) :=
      ae_restrict_of_ae_restrict_of_subset hCsub hz
    have hCΩ : volume.restrict C ≤ volume.restrict Ω :=
      Measure.restrict_mono (hCsub.trans hsub) le_rfl
    have hJ : FillHypI p n (labelsInside I 9 C) Ω := hI.mono fun γ hγ => hγ.1
    obtain ⟨z1, z2⟩ := fill_zero_ae hspec hst hJ
    have e1 := hcL β.center hcen Y (fun _ => 0) hY hz0 hYC
    have e2 := hcLs β.center hcen Y (fun _ => 0) hY hz0 hYC
    exact ⟨e1.trans (ae_mono hCΩ z1), e2.trans (ae_mono hCΩ z2)⟩
  exact ⟨ae_fillBalls_of_components hI.1 (by norm_num) hpos fun β hβ => (key β hβ).1,
    ae_fillBalls_of_components hI.1 (by norm_num) hpos fun β hβ => (key β hβ).2⟩

theorem vecMemLp_of_vecLpNorm_lt_top {S : Set (Vec d)} {F : Vec d → Vec d} {s t : ℝ≥0∞}
    (hm : VecMemLp s S F) (h : vecLpNorm t S F < ⊤) : VecMemLp t S F := by
  intro i
  refine lt_of_le_of_lt (eLpNorm_mono (hm i).aestronglyMeasurable fun x => ?_) h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg (F x))]
  exact abs_apply_le_vecEuclideanNorm (F x) i

theorem vecLpNorm_lt_top_of_vecMemLp {S : Set (Vec d)} {F : Vec d → Vec d} {t : ℝ≥0∞}
    (h : VecMemLp t S F) : vecLpNorm t S F < ⊤ :=
  GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn S t F from h)

theorem closure_fillBalls_eight_subset_nine {I : Set (Label d)} (hI : I.Finite)
    (hpos : ∀ β ∈ I, 0 < β.radius) : closure (fillBalls I 8) ⊆ fillBalls I 9 := by
  have hcl : IsClosed (⋃ β ∈ I, {y : Vec d | vecEuclideanNorm (y - β.center) ≤
      8 * (cRad d * β.radius)}) :=
    hI.isClosed_biUnion fun β _ => isClosed_le
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hsub : fillBalls I 8 ⊆ ⋃ β ∈ I, {y : Vec d | vecEuclideanNorm (y - β.center) ≤
      8 * (cRad d * β.radius)} :=
    iUnion₂_mono fun β _ y hy =>
      le_of_lt (show vecEuclideanNorm (y - β.center) < _ from hy)
  refine (closure_minimal hsub hcl).trans ?_
  intro y hy
  obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
  refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
  have hr : 0 < cRad d * β.radius := mul_pos (cRad_pos d) (hpos β hβ)
  have h8 : vecEuclideanNorm (y - β.center) ≤ 8 * (cRad d * β.radius) := hyβ
  show vecEuclideanNorm (y - β.center) < 9 * (cRad d * β.radius)
  linarith

/-- `𝓛*` is the identity off `H(9)` on square-integrable fields (by duality with `𝓛`). -/
theorem fillLs_eq_off_nine (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω)
    (hpos : ∀ β ∈ I, 0 < β.radius) (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    (hmeas : FillMeas L Ls I Ω) {Y : Vec d → Vec d} (hY : VecMemLp 2 Ω Y) :
    ∀ᵐ x ∂volume.restrict (Ω \ fillBalls I 9), Ls I Ω Y x = Y x := by
  unfold FillMeas at hmeas
  have hYd : FillDomL Ω Y := fillDomL_of_two hd hfin hY
  obtain ⟨-, hb1, -, -, hc, -, hadj2, -⟩ := hspec hst n I Ω hI
  have hLsY : VecMemLp 2 Ω (Ls I Ω Y) := by
    apply vecMemLp_of_vecLpNorm_lt_top (hmeas Y hYd).2
    have h := hc 2 (by simp) Y hYd hY
    exact lt_of_le_of_lt (le_add_self.trans h)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (vecLpNorm_lt_top_of_vecMemLp hY))
  set S := Ω \ fillBalls I 9 with hSdef
  have hS : MeasurableSet S := hΩ.diff (isOpen_fillBalls I 9).measurableSet
  let W : Vec d → Vec d := fun x => Ls I Ω Y x - Y x
  have hW : VecMemLp 2 Ω W := fun i => (hLsY i).sub (hY i)
  let Z : Vec d → Vec d := S.indicator W
  have hZ : VecMemLp 2 Ω Z := fillVecMemLp_indicator hS hW
  have hZd : FillDomL Ω Z := fillDomL_of_two hd hfin hZ
  have hZ0 : ∀ᵐ x ∂volume.restrict (fillBalls I 9), Z x = 0 :=
    ae_restrict_of_forall_mem (isOpen_fillBalls I 9).measurableSet fun x hx =>
      indicator_of_notMem (fun h => h.2 hx) _
  have hLZ : L I Ω Z =ᵐ[volume.restrict Ω] Z := by
    obtain ⟨hz1, -⟩ := fill_zero_on_nine hspec hst hI hpos hZd hZ0
    have h1 : ∀ᵐ x ∂volume, x ∈ fillBalls I 9 → L I Ω Z x = Z x :=
      (ae_restrict_iff' (isOpen_fillBalls I 9).measurableSet).mp
        (by filter_upwards [hz1, hZ0] with x a b using a.trans b.symm)
    have h2 : ∀ᵐ x ∂volume, x ∈ Ω → x ∉ fillBalls I 9 → L I Ω Z x = Z x := by
      filter_upwards [hb1 Z hZd] with x hx hxΩ hx9
      exact hx ⟨hxΩ, fun hcl => hx9 (closure_fillBalls_eight_subset_nine hI.1 hpos hcl)⟩
    refine (ae_restrict_iff' hΩ).mpr ?_
    filter_upwards [h1, h2] with x a b hxΩ
    by_cases hx9 : x ∈ fillBalls I 9
    · exact a hx9
    · exact b hxΩ hx9
  have hadj := hadj2 Z Y hZ hY
  have e1 : (∫ x in Ω, vecDot (L I Ω Z x) (Y x)) = ∫ x in Ω, vecDot (Z x) (Y x) :=
    integral_congr_ae (hLZ.mono fun x hx => congrArg (fun w => vecDot w (Y x)) hx)
  have hint1 := integrable_vecDot_of_two hZ hY
  have hint2 := integrable_vecDot_of_two hZ hLsY
  have hzero : (∫ x in Ω, vecDot (Z x) (W x)) = 0 := by
    have : (fun x => vecDot (Z x) (W x)) =
        fun x => vecDot (Z x) (Ls I Ω Y x) - vecDot (Z x) (Y x) := by
      funext x
      simp only [W, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, integral_sub hint2 hint1, ← hadj, e1, sub_self]
  have hdot : ∀ x, vecDot (Z x) (W x) = S.indicator (fun x => vecNormSq (W x)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Z, indicator_of_mem hx]
      rfl
    · simp only [Z, indicator_of_notMem hx]
      simp [vecDot]
  have hint := integrable_vecDot_of_two hZ hW
  have hnn : 0 ≤ fun x => vecDot (Z x) (W x) := fun x => by
    show 0 ≤ vecDot (Z x) (W x)
    rw [hdot]
    exact Set.indicator_nonneg (fun y _ => vecNormSq_nonneg _) x
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
  have hSΩ : S ⊆ Ω := sdiff_subset
  have hae' : ∀ᵐ x ∂volume.restrict S, vecDot (Z x) (W x) = 0 :=
    ae_restrict_of_ae_restrict_of_subset hSΩ hae
  filter_upwards [hae', ae_restrict_mem hS] with x hx hxS
  have h0 : vecNormSq (W x) = 0 := by
    have := hdot x
    rw [hx, indicator_of_mem hxS] at this
    exact this.symm
  have : vecEuclideanNorm (W x) = 0 := by
    rw [vecEuclideanNorm, h0, Real.sqrt_zero]
  exact sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp this)

end IsotropicDrift.Construction

end

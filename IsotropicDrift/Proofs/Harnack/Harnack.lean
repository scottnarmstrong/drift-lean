/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.HarnackCore.Core
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Harnack.DriftScale
import IsotropicDrift.Proofs.Harnack.EquationScale
import IsotropicDrift.Proofs.Harnack.Poincare
import IsotropicDrift.Proofs.Harnack.Sandwich
import IsotropicDrift.Proofs.Harnack.Sobolev
import IsotropicDrift.Proofs.Harnack.SobolevScale
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Harnack.UnitGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Measure.AffineVolume

/-!
# Harnack inequality from clearing and extension

The Step 1 inputs on the physical hierarchy are combined with Steps 2–6
on the unit ball, then the logarithmic enclosure is returned to physical coordinates.
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology Pointwise

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations (MatOpNormLE)
open IsotropicDrift.Foundations.HarnackCore (eBall_mono_radius isOpen_eBall harnack_core)
open IsotropicDrift.Foundations.Truncation (fluxMagnitude memLp_fluxMagnitude)

variable {d : ℕ}

private theorem matOpNormLE_of_matOpNorm_le (a : Mat d) {M : ℝ} (hM : matOpNorm a ≤ M) :
    MatOpNormLE a M := by
  intro v
  by_cases hv : vecEuclideanNorm v = 0
  · rw [vecEuclideanNorm_eq_zero_iff.mp hv]
    change vecEuclideanNorm (a *ᵥ 0) ≤ M * vecEuclideanNorm (0 : Vec d)
    rw [Matrix.mulVec_zero, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0), mul_zero]
  have hn : 0 < vecEuclideanNorm v :=
    (vecEuclideanNorm_nonneg v).lt_of_ne (Ne.symm hv)
  let e := (vecEuclideanNorm v)⁻¹ • v
  have he : vecEuclideanNorm e = 1 := by
    rw [show e = (vecEuclideanNorm v)⁻¹ • v from rfl, vecEuclideanNorm_smul,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hv]
  have hB : {ξ : Vec d | vecEuclideanNorm ξ ≤ 1} = euclideanClosedBall 0 1 := by
    ext x
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one, sub_zero]
    rfl
  have hcont : Continuous fun x => vecEuclideanNorm (matVecMul a x) := by
    apply continuous_vecEuclideanNorm.comp
    unfold matVecMul
    fun_prop
  have hb : BddAbove ((fun ξ => vecEuclideanNorm (matVecMul a ξ)) ''
      {ξ | vecEuclideanNorm ξ ≤ 1}) := by
    rw [hB]
    exact ((isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).image hcont).bddAbove
  have hle : vecEuclideanNorm (matVecMul a e) ≤ M :=
    (le_csSup hb ⟨e, he.le, rfl⟩).trans hM
  change vecEuclideanNorm (a *ᵥ ((vecEuclideanNorm v)⁻¹ • v)) ≤ M at hle
  rw [Matrix.mulVec_smul, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hn)] at hle
  exact ((inv_mul_le_iff₀ hn).mp hle).trans_eq (mul_comm _ _)

private theorem transpose_matOpNormLE {a : Mat d} {M : ℝ} (h : MatOpNormLE a M) :
    MatOpNormLE a.transpose M := by
  intro v
  let w := matVecMul a.transpose v
  by_cases hw : vecEuclideanNorm w = 0
  · change vecEuclideanNorm w ≤ _
    rw [hw]
    exact (vecEuclideanNorm_nonneg _).trans (h v)
  have hw' := (vecEuclideanNorm_nonneg w).lt_of_ne (Ne.symm hw)
  have hdot : vecNormSq w = vecDot (matVecMul a w) v := by
    change w ⬝ᵥ (aᵀ *ᵥ v) = (a *ᵥ w) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsq : vecEuclideanNorm w * vecEuclideanNorm w ≤
      vecEuclideanNorm w * (M * vecEuclideanNorm v) := calc
    _ = vecDot (matVecMul a w) v := by rw [← pow_two, vecEuclideanNorm_sq, hdot]
    _ ≤ vecEuclideanNorm (matVecMul a w) * vecEuclideanNorm v :=
      (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (h w) (vecEuclideanNorm_nonneg v)).trans_eq (by ring)
  exact (mul_le_mul_iff_right₀ hw').mp hsq

private theorem symmPart_matOpNormLE {a : Mat d} (h : MatOpNormLE a 2) :
    MatOpNormLE (symmPart a) 2 := by
  intro v
  rw [symmPart_eq_smul_add_transpose, one_div]
  change vecEuclideanNorm (((2 : ℝ)⁻¹ • (a + a.transpose)) *ᵥ v) ≤ _
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, vecEuclideanNorm_smul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc
    _ ≤ (2 : ℝ)⁻¹ * (vecEuclideanNorm (matVecMul a v) +
      vecEuclideanNorm (matVecMul a.transpose v)) :=
      mul_le_mul_of_nonneg_left (vecEuclideanNorm_add_le _ _) (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ * (2 * vecEuclideanNorm v + 2 * vecEuclideanNorm v) :=
      mul_le_mul_of_nonneg_left (add_le_add (h v) (transpose_matOpNormLE h v)) (by norm_num)
    _ = _ := by ring

private theorem aemeasurable_dilate {s : ℝ} (hs : 0 < s) {U : Set (Vec d)}
    {a : Vec d → Mat d} (ha : AEMeasurable a (volume.restrict (s • U))) :
    AEMeasurable (fun x => a (s • x)) (volume.restrict U) := by
  have hm : MeasurePreserving (fun x : Vec d => s • x)
      (volume.restrict U) (ENNReal.ofReal ((s ^ d)⁻¹) • volume.restrict (s • U)) :=
    ⟨measurable_const_smul _, map_smul_volumeOn_of_pos hs U⟩
  exact (ha.mono_ac Measure.smul_absolutelyContinuous).comp_quasiMeasurePreserving
    hm.quasiMeasurePreserving

private theorem preimage_smul_ball {s r : ℝ} (hs : 0 < s) :
    (fun x : Vec d => s • x) ⁻¹' eBall 0 (r * s) = eBall 0 r := by
  ext x
  rw [← smul_eBall_zero d hs, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hs.ne',
    inv_smul_smul₀ hs.ne']

/-- Theorem `t.harnack` (Section 4). `U = B_{2s}(0)`,
`V^θ = ℝ^d \ closure(B_θ[ℋ])`; the essential oscillation bound is stated as an a.e. enclosure of
`log h` in an interval of that length, and the two norms of `b` through any upper bounds
`N₁, N₂`. The test functions of the weak equation are `C_c^∞(U)`. -/
theorem harnack_of_clearing_extension (hd : 3 ≤ d)
    (hClear : ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x₀ : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ u : PDE.W1pFunction (eBall x₀ (cZero d * R) \ obstacleSet Bs) (3 / 2),
        ⨅ c : ℝ, eLpNorm (fun x => u x - c) (3 / 2) (volume.restrict (eBall x₀ R \ obstacleSet Bs)) ≤
          ENNReal.ofReal (κ.C * R) *
            vecLpNorm (3 / 2) (eBall x₀ (cZero d * R) \ obstacleSet Bs) u.grad)
    (hExt : ∃ κ : KitConstants d, ∃ ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ,
      ∀ p, ExtSpec κ p ext) :
    ∃ CH : ℝ, EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S _ =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → ℝ)
      (Dh : PDE.Vec d → PDE.Vec d),
      AEStronglyMeasurable a (volume.restrict (eBall 0 (2 * s))) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), matOpNorm (a x) ≤ M) →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), ∀ ξ : PDE.Vec d,
        lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ)) →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)),
        x ∈ (closure (ballUnion 1.60 H))ᶜ → matOpNorm (a x) ≤ 2 ∧ ∀ ξ : PDE.Vec d,
          1 / 2 * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a x)) ξ)) →
      (∀ i, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict (eBall 0 (2 * s)))) →
      IsW1pLocOn (eBall 0 (2 * s)) 2 h Dh →
      (∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (2 * s)), 0 < h x) →
      (∀ φ : PDE.WeakTestFunction (eBall (0 : PDE.Vec d) (2 * s)),
        IntegrableOn (fun x => PDE.vecDot
            (PDE.matVecMul (a x).transpose (Dh x) + h x • b x)
            (fun i => φ.partialDeriv i x)) (eBall 0 (2 * s)) ∧
          ∫ x in eBall 0 (2 * s), PDE.vecDot
            (PDE.matVecMul (a x).transpose (Dh x) + h x • b x)
            (fun i => φ.partialDeriv i x) = 0) →
    ∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      avgLpNorm (2 * d : ℕ) (eBall 0 (2 * s))
          ((closure (ballUnion 2.10 H))ᶜ.indicator fun x => PDE.vecEuclideanNorm (b x)) ≤
        ENNReal.ofReal N₁ →
      avgLpNorm (2 * d : ℕ) (eBall 0 (2 * s))
          ((eBall 0 (2 * s) \ (closure (ballUnion 2.10 H))ᶜ).indicator fun x =>
            Real.sqrt (PDE.vecDot (b x)
              (PDE.matVecMul (PDE.symmPart (a x))⁻¹ (b x)))) ≤ ENNReal.ofReal N₂ →
      ∃ lo hi : ℝ,
        hi - lo ≤ CH * (1 + s * N₁ +
          lam ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * N₂) ∧
        ∀ᵐ x ∂volume.restrict (eBall (0 : PDE.Vec d) (s / 2)),
          lo ≤ Real.log (h x) ∧ Real.log (h x) ≤ hi := by
  obtain ⟨κP, hP⟩ := hClear
  obtain ⟨κS, ext, hExt⟩ := hExt
  obtain ⟨CP, hCP, hp⟩ := harnack_unit_poincare hd κP hP
  obtain ⟨CS, hCS, hsob⟩ := harnack_exterior_sobolev_of_extension hd κS
  obtain ⟨CH, _, hcore⟩ := harnack_core hd hCS hCP
  refine ⟨CH, ?_⟩
  apply ((((hp.and (harnack_kit_standing hd κS)).and (harnack_obstacle_sandwich hd)).and
    (harnack_unit_geometry hd))).mono
  intro K α S ⟨⟨⟨hp, hstand⟩, hsand⟩, hgeo⟩ n H hH s hs hsize
    lam hlam hlam₁ a b h Dh hmeas hbound hell hext hb hh hpos hsol N₁ N₂ hN₁ hN₂ hBE hBI
  let U := eBall (0 : Vec d) 2
  let Up := eBall (0 : Vec d) (2 * s)
  let O := (closure (ballUnion 2.10 H))ᶜ
  let Op := (closure (ballUnion 1.60 H))ᶜ
  let dil : Vec d → Vec d := fun x => s • x
  let E := U ∩ dil ⁻¹' O
  let V := dil ⁻¹' Op
  let A (x : Vec d) := a (dil x)
  let B (x : Vec d) := s • b (dil x)
  let u (x : Vec d) := s⁻¹ * h (dil x)
  let Du (x : Vec d) := Dh (dil x)
  have hu : IsOpen U := isOpen_eBall _ (by norm_num)
  have hup : IsOpen Up := isOpen_eBall _ (by positivity)
  have ho : MeasurableSet O := isClosed_closure.isOpen_compl.measurableSet
  have hop : MeasurableSet Op := isClosed_closure.isOpen_compl.measurableSet
  have hdil : Measurable dil := measurable_const_smul _
  have hE : MeasurableSet E := hu.measurableSet.inter (ho.preimage hdil)
  have hV : MeasurableSet V := hop.preimage hdil
  have hU : s • U = Up := smul_eBall_zero d hs
  have hpre : dil ⁻¹' Up = U := preimage_smul_ball hs
  have hOV : O ⊆ Op := by
    apply compl_subset_compl.mpr
    apply closure_mono
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (hH.1.1 β hβ).1.le)⟩
  let X : ExtraConstants d := ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl⟩
  let p : ConstructionParams d := ⟨K, X, α, S, 0, 0⟩
  obtain ⟨hBs, hKO, hKV⟩ := hsand X 0 0 n H hH s
  have hsobP := hsob ext p (hstand X 0 0) (hExt p) n (harnackObstacleBalls H s) hBs
    hup (hup.measurableSet.inter ho) hKO hKV
  have hsobU := harnack_unit_sobolev hd hs (inter_subset_left : Up ∩ O ⊆ Up)
    (inter_subset_left : Up ∩ Op ⊆ Up) hsobP
  rw [preimage_inter, preimage_inter, hpre] at hsobU
  obtain ⟨hLip, hFlat, hInner, hSub, hShort, hLog, hVol⟩ := hgeo n H hH s hs hsize
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hmeasA : AEMeasurable a (volume.restrict Up) := hmeas.aemeasurable
  have hAM : AEMeasurable A (volume.restrict U) :=
    aemeasurable_dilate hs (by rw [hU]; exact hmeasA)
  have hAMbound : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, MatOpNormLE (A x) M := by
    obtain ⟨M, hM⟩ := hbound
    refine ⟨M, ?_⟩
    filter_upwards [harnack_ae_dilate hs (U := U) (by rw [hU]; exact hM)] with x hx
    exact matOpNormLE_of_matOpNorm_le _ hx
  have hEll : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A x)) ξ) :=
    harnack_ae_dilate hs (P := fun x => ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ)) (by rw [hU]; exact hell)
  have hExtAll : ∀ᵐ x ∂volume.restrict U, dil x ∈ Op → matOpNorm (A x) ≤ 2 ∧ ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A x)) ξ) :=
    harnack_ae_dilate hs (P := fun x => x ∈ Op → matOpNorm (a x) ≤ 2 ∧ ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ)) (by rw [hU]; exact hext)
  have hExtUnit : ∀ᵐ x ∂volume.restrict (U ∩ V), MatOpNormLE (A x) 2 ∧ ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (A x)) ξ) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ inter_subset_left) hExtAll,
      ae_restrict_mem (hu.measurableSet.inter hV)] with x hx hxV
    exact ⟨matOpNormLE_of_matOpNorm_le _ (hx hxV.2).1, (hx hxV.2).2⟩
  have hExtBound : ∀ᵐ x ∂volume.restrict E, MatOpNormLE (A x) 2 := by
    have hEV : E ⊆ U ∩ V := inter_subset_inter_right _ (preimage_mono hOV)
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hEV) hExtUnit] with x hx
    exact hx.1
  have hBu (i : Fin d) : MemLp (fun x => B x i) (2 * d : ℕ) (volume.restrict U) :=
    (harnack_memLp_dilate hs (by rw [hU]; exact hb i)).const_mul s
  have hw : IsW1pLocOn U 2 u Du := harnack_isW1pLocOn_dilate hs (by rw [hU]; exact hh)
  have hposU : ∀ᵐ x ∂volume.restrict U, 0 < u x :=
    (harnack_ae_dilate hs (U := U) (P := fun x => 0 < h x) (by rw [hU]; exact hpos)).mono fun _ hx => mul_pos (inv_pos.mpr hs) hx
  have hEq : ∀ φ : WeakTestFunction U,
      IntegrableOn (fun x => vecDot (matVecMul (A x).transpose (Du x) + u x • B x) (φ.grad x)) U ∧
        ∫ x in U, vecDot (matVecMul (A x).transpose (Du x) + u x • B x) (φ.grad x) = 0 := by
    have hscaled := harnack_weakFlux_dilate hs (U := U)
      (J := fun x => matVecMul (a x).transpose (Dh x) + h x • b x) (by rw [hU]; exact hsol)
    intro φ
    have hsflux : ∀ x, matVecMul (A x).transpose (Du x) + u x • B x =
        matVecMul (a (s • x)).transpose (Dh (s • x)) + h (s • x) • b (s • x) :=
      harnack_adjointFlux_dilate hs a b Dh h
    have hg (x : Vec d) : φ.grad x = fun i => φ.partialDeriv i x :=
      funext (φ.grad_apply x)
    simpa only [hsflux, hg] using hscaled φ
  have hbMeas : AEMeasurable b (volume.restrict Up) :=
    aemeasurable_pi_iff.mpr fun i => (hb i).aestronglyMeasurable.aemeasurable
  have hbNorm := Foundations.RoughGradient.memLp_vecEuclideanNorm hb
  have hfNorm := memLp_fluxMagnitude hlam hmeasA hbMeas.aestronglyMeasurable hbNorm hell
  have hN₁U : avgLpNorm (2 * d : ℕ) U (E.indicator fun x => vecEuclideanNorm (B x)) ≤
      ENNReal.ofReal (s * N₁) := by
    have hm := harnack_avgLpNorm_dilate hs (U := U)
      (f := O.indicator fun x => vecEuclideanNorm (b x)) (by rw [hU]; exact hbNorm.aestronglyMeasurable.indicator ho)
      (by rw [hU]; exact hBE)
    rw [harnack_dilate_indicator (s := s) O] at hm
    have heq : E.indicator (fun x => vecEuclideanNorm (B x)) =ᵐ[volume.restrict U]
        (dil ⁻¹' O).indicator (fun x => s * vecEuclideanNorm (b (s • x))) := by
      filter_upwards [ae_restrict_mem hu.measurableSet] with x hx
      by_cases hxo : dil x ∈ O
      · rw [indicator_of_mem (show x ∈ E from ⟨hx, hxo⟩), indicator_of_mem (show x ∈ dil ⁻¹' O from hxo)]
        exact (vecEuclideanNorm_smul _ _).trans (by rw [abs_of_pos hs])
      · rw [indicator_of_notMem (show x ∉ E from fun he => hxo he.2),
          indicator_of_notMem (show x ∉ dil ⁻¹' O from hxo)]
    rw [avgLpNorm, eLpNorm_congr_ae (Measure.ae_smul_measure heq _)]
    exact hm
  have hN₂U : avgLpNorm (2 * d : ℕ) U ((U \ E).indicator fun x => fluxMagnitude (A x) (B x)) ≤
      ENNReal.ofReal (s * N₂) := by
    have hm := harnack_avgLpNorm_dilate hs (U := U)
      (f := (Up \ O).indicator fun x => fluxMagnitude (a x) (b x))
      (by rw [hU]; exact hfNorm.aestronglyMeasurable.indicator (hup.measurableSet.diff ho))
      (by rw [hU]; exact hBI)
    rw [harnack_dilate_indicator (s := s) (Up \ O)] at hm
    change avgLpNorm _ U ((dil ⁻¹' (Up \ O)).indicator _) ≤ _ at hm
    have heq : dil ⁻¹' (Up \ O) = U \ E := by
      rw [preimage_sdiff, hpre]
      ext x
      exact ⟨fun hx => ⟨hx.1, fun he => hx.2 he.2⟩,
        fun hx => ⟨hx.1, fun ho => hx.2 ⟨hx.1, ho⟩⟩⟩
    rw [heq] at hm
    simpa only [E, A, B, dil, harnack_fluxMagnitude_smul hs] using hm
  have hunit := hcore hE (inter_subset_left : E ⊆ U) hsobU
    (harnackUnitCutoff H s) hLip (fun g _ _ => hFlat g) hInner hSub hShort hLog hVol
    (hp n H hH s hs hsize) hlam hlam₁ A B u Du hAM hAMbound hEll
    (hExtUnit.mono fun _ hx => hx.2) hExtBound
    (hExtBound.mono fun _ hx => symmPart_matOpNormLE hx) hBu hw.1 hw.2 hposU hEq
    (s * N₁) (s * N₂) (mul_nonneg hs.le hN₁) (mul_nonneg hs.le hN₂) hN₁U hN₂U
  have hsmall : eBall (0 : Vec d) (s / 2) ⊆ Up := eBall_mono_radius _
    (by linarith only [hs])
  have hpSmall := ae_mono (Measure.restrict_mono_set _ hsmall) hpos
  apply harnack_log_interval_restore hs hpSmall
  simpa only [u, dil, mul_assoc] using hunit

end IsotropicDrift.Construction

end

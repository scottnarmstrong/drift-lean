/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Algebra
import IsotropicDrift.Foundations.ConstitutiveCore.AffineEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillGradient
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillValue
import IsotropicDrift.Foundations.ConstitutiveCore.ComparisonScales
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.FillDiscrepancy
import IsotropicDrift.Foundations.ConstitutiveCore.FluxGrid
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.HarmonicDatum
import IsotropicDrift.Foundations.ConstitutiveCore.HomogeneousEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.InnerNormalization
import IsotropicDrift.Foundations.ConstitutiveCore.InteriorGrid
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import IsotropicDrift.Foundations.ConstitutiveCore.PoissonComparison
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# Part (b) of the constitutive comparison

Start with the retained grid of part (a). The affine fill bounds,
Poisson comparison, and component discrepancy control the value and
flux. The final norms are normalized on the inner cube
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem sqrt_sq_sub_triangle {T : Set (Vec d)} {f g k : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict T)) (hg : MemLp g 2 (volume.restrict T))
    (hk : MemLp k 2 (volume.restrict T)) :
    Real.sqrt (∫ x in T, (f x - k x) ^ 2) ≤
      Real.sqrt (∫ x in T, (f x - g x) ^ 2) + Real.sqrt (∫ x in T, (g x - k x) ^ 2) := by
  have h := sqrt_setIntegral_sq_add_le (f := fun x => f x - g x) (g := fun x => g x - k x)
    (hf.sub hg) (hg.sub hk)
  simpa only [sub_add_sub_cancel] using h

private theorem filled_sameTrace_harmonic {U : Set (Vec d)} (G V W Vbar : H1Function U)
    (hV : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : IsW10pIn 2 U (W - V).toFun (W - V).grad)
    (hbar : SameTrace Vbar G) : SameTrace W Vbar := by
  obtain ⟨v, hv, hvg⟩ := exists_h10_of_isW10pIn hV
  obtain ⟨w, hw, hwg⟩ := exists_h10_of_isW10pIn hW
  obtain ⟨a, ha, hag⟩ := hbar
  let k := h10Sub w (h10Sub a v)
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [hv, hw, ha] with x hx hy hz
    change v.toFun x = V.toFun x - G.toFun x at hx
    change w.toFun x = W.toFun x - V.toFun x at hy
    change W.toFun x - Vbar.toFun x = w.toFun x - (a.toFun x - v.toFun x)
    rw [hx, hy, ← hz]
    ring
  · filter_upwards [hvg, hwg, hag] with x hx hy hz
    change v.grad x = V.grad x - G.grad x at hx
    change w.grad x = W.grad x - V.grad x at hy
    change W.grad x - Vbar.grad x = w.grad x - (a.grad x - v.grad x)
    rw [hx, hy, ← hz]
    abel

/-- Part (b) of Section 11 and its proof at Section 11. The grid input is the
signed mean output of part (a). The extra dimensional multiplier is
absorbed by the choice of the depth base in the combined theorem. -/
theorem constitutive_part_b (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {N : ℕ} {H : Set (Label d)},
      κ.Standing p → FillIISpec κ p kit.fillComp → FlatSpec κ kit.currentRep →
      IsAdmissibleHierarchy p.S N H →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      (∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
        closedEBall β.center (0.51 * (cRad d * β.radius))) →
      ∀ (c₀ : Vec d) {H' l σ lam eps depth : ℝ}, 0 < l → 40 * l ≤ H' →
      σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < lam → 0 ≤ eps → κ.C ≤ depth →
      let U := cube c₀ (2 * H')
      let u := uStar H U
      22 * u < l →
      ∀ (c : Vec d → Mat d) (pp : Vec d) (G V W : H1Function U),
      G.toFun = freeFill kit H c₀ (2 * H') (vecDot pp) →
      IsW10pIn 2 U (V - G).toFun (V - G).grad →
      W.toFun = (fun x => G.toFun x + cutFill kit H U (V - G).toFun x) →
      IsW10pIn 2 U (W - V).toFun (W - V).grad →
      (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff)) →
      (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
        lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (c x)) ξ)) →
      let q := fun x => matVecMul (c x) (V.grad x)
      VecMemLp 2 U q →
      (∀ φ : H10Function U, ∫ x in U, vecDot (q x) (φ.grad x) = 0) →
      let qhat := constitutiveQhat kit H U q 0
      let θ := if u = 0 then 0 else lam ^ (-(1 / 2 : ℝ)) * ((1 + u) / l) ^ (1 / 2 : ℝ)
      let D₀ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) +
        (vecLpNorm 2 U G.grad).toReal
      ∀ y : Fin d → ℤ,
      let Q := fun z => cube (latticePoint y + l • latticePoint z) l
      (Real.sqrt (∑ᶠ z ∈ {z | Q z ⊆ U ∧ ∀ x ∈ Q z, ∀ b ∈ frontier U, 2 * l ≤ dist x b},
        l ^ d * vecNormSq (⨍ x in Q z, qhat x - σ • W.grad x)) ≤
        depth ^ (N + 1) * ((Real.sqrt eps + θ) * D₀)) →
      let S := cube c₀ (7 / 4 * H')
      let K := C * κ.C * depth ^ (N + 1) *
        (Real.sqrt eps + θ + (l / H') ^ (1 / 2 : ℝ))
      avgLpNorm 2 S (fun x => |V.toFun x - vecDot pp x|) ≤
          ENNReal.ofReal (K * H' * vecEuclideanNorm pp) ∧
      ∀ t : Fin d → H10Function S,
        |∫ x in S, vecDot (qhat x - σ • pp) (fun i => (t i).toFun x) / volume.real S| ≤
          K * H' * vecEuclideanNorm pp * Real.sqrt (⨍ x in S, ∑ i, vecNormSq ((t i).grad x)) := by
  classical
  have hd₀ : 0 < d := by omega
  have hd₂ : 2 ≤ d := by omega
  let : Nonempty (Fin d) := ⟨⟨0, hd₀⟩⟩
  obtain ⟨Cp, hp, hPoisson⟩ := exists_constitutive_poisson_comparison_estimate hd₀
  obtain ⟨B, hB, hDiscrepancy⟩ := exists_constitutive_fill_discrepancy_estimate hd₂
  obtain ⟨Cf, hf, hFlux⟩ := exists_constitutive_inner_flux_estimate hd₂
  let ζ := Real.sqrt ((8 / 7 : ℝ) ^ d)
  have hζ : 1 ≤ ζ := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  let C₀ := (1 + Cf) * (100 + 20 * Cp + 20 * B)
  have hC₀ : 1 ≤ C₀ := by
    dsimp only [C₀]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hf]) (by linarith only [hp, hB])
  refine ⟨C₀ * ζ, one_le_mul_of_one_le_of_one_le hC₀ hζ, ?_⟩
  intro κ p kit N H hstand hfill hflat hH gap hg hg' hgap hsupp c₀ H' l σ lam eps depth
    hl hlH hσ hlam he hDepth U u hu c pp G V W hG hz hW hWz hclose hfloor q hq hq₀ qhat θ D₀ y Q hm S K
  have hH' : 0 < H' := (mul_pos (by norm_num) hl).trans_le hlH
  have hlH' : l ≤ H' := by linarith only [hl, hlH]
  have hL : 0 < 2 * H' := by positivity
  have hu₀ : 0 ≤ u := uStar_nonneg hH
  have hul : u ≤ l := by linarith only [hu, hu₀]
  have hsize : 8 * u ≤ 2 * H' := by linarith only [hu, hu₀, hlH, hl]
  have hU := PoincareForms.isOpen_cube c₀ (2 * H')
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube c₀ (2 * H')).isBoundedDomain.isBounded
  have hwin : IsFillWindow U := ⟨hU, Or.inl ⟨c₀, 2 * H', hL, rfl⟩⟩
  have hVvol : 0 ≤ Real.sqrt (volume.real U) := Real.sqrt_nonneg _
  have hpp := vecEuclideanNorm_nonneg pp
  let P := vecEuclideanNorm pp * Real.sqrt (volume.real U)
  have hP : 0 ≤ P := mul_nonneg hpp hVvol
  let D := depth ^ (N + 1)
  have hDepth₁ : 1 ≤ depth := κ.one_le_C.trans hDepth
  have hD : 1 ≤ D := one_le_pow₀ hDepth₁
  have hD₁ : 0 ≤ D := zero_le_one.trans hD
  have hDκ : κ.C ^ (N + 1) ≤ D := pow_le_pow_left₀ (zero_le_one.trans κ.one_le_C) hDepth _
  have hκ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  have hD₀ : 0 ≤ D₀ := add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  let E := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  have hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ E x := hfloor.mono fun _ hx =>
    (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)
  have hqEq : ∀ φ : H10Function U, (∫ x in U, vecDot (q x) (φ.grad x)) =
      ∫ x in U, (0 : Vec d → ℝ) x * φ x := by
    intro φ
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hq₀ φ
  have hqspec := (constitutiveQhat_weak_and_local_pairing hH hU hUb hsupp hflat hq MemLp.zero hqEq)
  have hqhat : MemVectorL2On U qhat := hqspec.1
  have hqhat₀ (φ : H10Function U) : ∫ x in U, vecDot (qhat x) (φ.grad x) = 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hqspec.2.1 φ
  obtain ⟨g, hgv, _⟩ := exists_h1_linear_datum hU hUb pp
  have hGplat := freeFill_gradient_zero hd₀ hstand hfill hH hg hg' hgap hL hsize g G (by rw [hgv, hG])
  have hGgrad := affineFreeFill_gradient_le hd₀ hstand hfill hH hg hg' hgap hL hsize pp G hG
  have hGval := affineFreeFill_value_le hd₀ hstand hfill hH hg hg' hgap hL hsize pp
  obtain ⟨Vbar, hbartr, hbar₀, hbarb⟩ := exists_harmonic_affine_comparison hd hU hUb G pp (by simpa only [hG] using hGval)
  have hWbar := filled_sameTrace_harmonic G V W Vbar hz hWz hbartr
  have hE := affineFreeFill_energy_le hH G V hz hGplat hclose hpos hq hq₀
  have hGnorm := vecLpNorm_two_toReal_le_const_mul_sqrt_volume G.gradMemL2 hUb
    (mul_nonneg hκ hpp) hGgrad
  have hD₀P : D₀ ≤ 4 * κ.C * P := by
    have h := mul_le_mul_of_nonneg_left hGnorm (show 0 ≤ (4 : ℝ) by norm_num)
    have h' : D₀ ≤ 4 * (vecLpNorm 2 U G.grad).toReal := by
      dsimp only [D₀]
      linarith only [hE]
    exact h'.trans (h.trans_eq (by dsimp only [P]; ring))
  let A := 4 * D * D₀
  let B₀ := {x ∈ U | l ≤ Metric.infDist x (frontier U)}
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨hQn, hWn, hVn⟩ := constitutive_homogeneous_energy_bounds hd₀ hstand hfill hflat hH hg hg'
    hgap hsupp hL hlam hu G V W hz hW hclose hfloor hq hq₀
  have hAA : 4 * κ.C ^ (N + 1) * D₀ ≤ A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDκ (by norm_num)) hD₀
  have hQB : Real.sqrt (∫ x in B₀, vecNormSq (qhat x)) ≤ A := hQn.trans hAA
  have hWA : Real.sqrt (∫ x in U, vecNormSq (W.grad x)) ≤ A := hWn.trans hAA
  let J := {z | Q z ⊆ U ∧ ∀ x ∈ Q z, ∀ b ∈ frontier U, 2 * l ≤ dist x b}
  have hJ : J.Finite := (finite_lattice_grid_subset y hl hUb).subset (fun _ hx => hx.1)
  let Z := hJ.toFinset
  let R := ⋃ z ∈ Z, Q z
  have hcell z (hz : z ∈ Z) : Q z ⊆ U ∧ ∀ x ∈ Q z, ∀ b ∈ frontier U, 2 * l ≤ dist x b :=
    hJ.mem_toFinset.mp hz
  have hRU : R ⊆ U := iUnion₂_subset fun z hz => (hcell z hz).1
  have hRB : R ⊆ B₀ := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, hb, _⟩ := exists_mem_frontier_infDist_compl_eq_dist (hRU hx)
      (constitutive_cube_ne_univ hd₀ c₀ (2 * H'))
    have he := (Metric.le_infDist ⟨b, hb⟩).mpr ((hcell z hz).2 x hxz)
    exact ⟨hRU hx, (show l ≤ 2 * l by linarith only [hl]).trans he⟩
  let S₀ := Strips.cubeBoundaryStrip c₀ (2 * H') (3 * l)
  have hcov := ae_mem_retained_of_not_boundaryStrip y c₀ (2 * H') hl
  have hcov' : ∀ᵐ x ∂volume, x ∈ U \ S₀ → x ∈ R := by
    filter_upwards [hcov] with x hx hx'
    obtain ⟨z, hzx, hzU, hzD⟩ := hx hx'
    exact mem_iUnion₂.mpr ⟨z, hJ.mem_toFinset.mpr ⟨hzU, hzD⟩, hzx⟩
  have hRo : IsOpen R := isOpen_biUnion fun _ _ => PoincareForms.isOpen_cube _ _
  have hRcov : ∀ᵐ x ∂volume.restrict (U \ R), x ∈ S₀ := by
    filter_upwards [ae_restrict_of_ae hcov', ae_restrict_mem (hU.measurableSet.diff hRo.measurableSet)]
      with x hx hxU
    by_contra hn
    exact hxU.2 (hx ⟨hxU.1, hn⟩)
  have hSL : 0 < (7 / 4 : ℝ) * H' := by positivity
  have hSo : IsOpen S := PoincareForms.isOpen_cube c₀ _
  have hSU : S ⊆ U := fun _ hx => mem_univ_pi.mpr fun i => by
    obtain ⟨ha, hb⟩ := mem_univ_pi.mp hx i
    exact ⟨by linarith only [ha, hH'], by linarith only [hb, hH']⟩
  have hSR : ∀ᵐ x ∂volume.restrict S, x ∈ R := by
    filter_upwards [ae_restrict_of_ae hcov', ae_restrict_mem hSo.measurableSet] with x hx hxS
    refine hx ⟨hSU hxS, ?_⟩
    intro hs
    exact (not_lt_of_ge ((show 3 * l ≤ H' / 8 by linarith only [hlH, hl]).trans
      (infDist_frontier_ge_inner_cube hd₀ c₀ hH' hxS))) hs.2
  let Y := fun x => qhat x - σ • W.grad x
  let m := D * ((Real.sqrt eps + θ) * D₀)
  have hmZ : Real.sqrt (∑ z ∈ Z, l ^ d * vecNormSq (⨍ x in Q z, Y x)) ≤ m := by
    change Real.sqrt (∑ᶠ z ∈ J, l ^ d * vecNormSq (⨍ x in Q z, Y x)) ≤ m at hm
    rwa [finsum_mem_eq_finite_toFinset_sum _ hJ] at hm
  obtain ⟨hθ, hur, huR, hlR, hroot⟩ := constitutive_comparison_scales hu₀ hul hl hlH' hlam
  let s := (l / H') ^ (1 / 2 : ℝ)
  let ρ := Real.sqrt eps + θ + s
  have hs : 0 ≤ s := Real.rpow_nonneg (div_nonneg hl.le hH'.le) _
  have hθs : 0 ≤ Real.sqrt eps + θ := add_nonneg (Real.sqrt_nonneg _) hθ
  have hρ : 0 ≤ ρ := add_nonneg hθs hs
  have hθρ : Real.sqrt eps + θ ≤ ρ := le_add_of_nonneg_right hs
  have hsρ : s ≤ ρ := le_add_of_nonneg_left hθs
  let A₀ := D * (H' * ρ) * D₀
  let M := κ.C * D * (H' * ρ) * P
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA₀M : A₀ ≤ 4 * M := by
    exact (mul_le_mul_of_nonneg_left hD₀P (mul_nonneg hD₁ (mul_nonneg hH'.le hρ))).trans_eq
      (by dsimp only [M]; ring)
  have hMean : H' * m ≤ A₀ := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθρ hD₀) hD₁) hH'.le).trans_eq ?_
    dsimp only [A₀]
    ring
  have hShort : Real.sqrt (l * H') * A ≤ 4 * A₀ := by
    rw [hroot]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsρ hH'.le) hA).trans_eq ?_
    dsimp only [A, A₀]
    ring
  have hLA : l * A ≤ 4 * A₀ := (mul_le_mul_of_nonneg_right (hlR.trans_eq hroot.symm) hA).trans hShort
  have hPois := hPoisson c₀ hl hlH hσ y Z hcell hRcov hqhat hqhat₀ W Vbar hWbar hbar₀ hmZ hQB hWA
  have hPoisM : Real.sqrt (∫ x in U, (W.toFun x - Vbar.toFun x) ^ 2) ≤ 20 * Cp * M := by
    refine hPois.trans ?_
    have h := mul_le_mul_of_nonneg_left (add_le_add hMean hShort) (zero_le_one.trans hp)
    calc _ ≤ Cp * (A₀ + 4 * A₀) := h
      _ = 5 * Cp * A₀ := by ring
      _ ≤ 5 * Cp * (4 * M) := mul_le_mul_of_nonneg_left hA₀M (by positivity)
      _ = 20 * Cp * M := by ring
  let a := fun x => vecDot pp x
  have ha : MemLp a 2 (volume.restrict U) := by
    have h := g.memL2
    rw [hgv] at h
    exact h
  have hBar : Real.sqrt (∫ x in U, (Vbar.toFun x - a x) ^ 2) ≤ 8 * M := by
    have h := sqrt_setIntegral_sq_le_const_mul_sqrt_volume hUb (Vbar.memL2.sub ha)
      (mul_nonneg (mul_nonneg (by norm_num) hu₀) hpp) hbarb
    have hUρ : u ≤ H' * ρ := huR.trans (mul_le_mul_of_nonneg_left hsρ hH'.le)
    have h' : (8 * u * vecEuclideanNorm pp) * Real.sqrt (volume.real U) ≤ 8 * (H' * ρ) * P :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hUρ (by norm_num)) hpp) hVvol).trans_eq (by dsimp only [P]; ring)
    have h'' := le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (mul_nonneg hH'.le hρ)) hP) (one_le_mul_of_one_le_of_one_le κ.one_le_C hD)
    exact h.trans (h'.trans (h''.trans_eq (by dsimp only [M]; ring)))
  have hWerr : Real.sqrt (∫ x in U, (W.toFun x - a x) ^ 2) ≤ (20 * Cp + 8) * M := by
    have h := sqrt_sq_sub_triangle (g := Vbar.toFun) W.memL2 Vbar.memL2 ha
    exact h.trans ((add_le_add hPoisM hBar).trans_eq (by ring))
  have hUV := hDiscrepancy hstand hfill hH hwin hUb hg hg' hgap G V W hz hW
  have hDiff : Real.sqrt (∫ x in U, (V.toFun x - W.toFun x) ^ 2) ≤ 20 * B * M := by
    have h := hUV.trans (mul_le_mul_of_nonneg_left (add_le_add hVn hWA) (mul_nonneg hB.le hu₀))
    have ht : θ ≤ ρ := by dsimp only [ρ]; linarith only [Real.sqrt_nonneg eps, hs]
    have h₁ : u * (lam ^ (-(1 / 2 : ℝ)) * D₀) ≤ A₀ := by
      have hh := mul_le_mul_of_nonneg_right
        (hur.trans (mul_le_mul_of_nonneg_left ht hH'.le)) hD₀
      calc u * (lam ^ (-(1 / 2 : ℝ)) * D₀) = u * lam ^ (-(1 / 2 : ℝ)) * D₀ := by ring
        _ ≤ H' * ρ * D₀ := hh
        _ ≤ D * (H' * ρ) * D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (mul_nonneg hH'.le hρ) hD) hD₀
        _ = A₀ := rfl
    have h₂ : u * A ≤ 4 * A₀ := (mul_le_mul_of_nonneg_right hul hA).trans hLA
    have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB.le
    have hh' := mul_le_mul_of_nonneg_left hA₀M (show 0 ≤ 5 * B by positivity)
    calc _ ≤ B * u * (lam ^ (-(1 / 2 : ℝ)) * D₀ + A) := h
      _ = B * (u * (lam ^ (-(1 / 2 : ℝ)) * D₀) + u * A) := by ring
      _ ≤ B * (A₀ + 4 * A₀) := hh
      _ = 5 * B * A₀ := by ring
      _ ≤ 5 * B * (4 * M) := hh'
      _ = 20 * B * M := by ring
  have hVerr : Real.sqrt (∫ x in U, (V.toFun x - a x) ^ 2) ≤ (20 * Cp + 8 + 20 * B) * M := by
    have h := sqrt_sq_sub_triangle (g := W.toFun) V.memL2 W.memL2 ha
    exact h.trans ((add_le_add hDiff hWerr).trans_eq (by ring))
  have hY : Real.sqrt (∫ x in R, vecNormSq (Y x)) ≤ 3 * A := by
    have hσ₀ : 0 ≤ σ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hσ.1
    have h := sqrt_setIntegral_vecNormSq_sub_smul_le
      (fun i => (hqhat i).mono_measure (Measure.restrict_mono_set volume hRU))
      (fun i => (W.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hRU)) hσ₀
    have hqR := (sqrt_setIntegral_vecNormSq_mono (T := B₀)
      (fun i => (hqhat i).mono_measure (Measure.restrict_mono_set volume (fun _ hx => hx.1)))
      hRB).trans hQB
    have hWR := (sqrt_setIntegral_vecNormSq_mono W.gradMemL2 hRU).trans hWA
    have hh := mul_le_mul hσ.2 hWR (Real.sqrt_nonneg _) (by norm_num)
    exact h.trans (by linarith only [hqR, hh])
  have hCvalue : 20 * Cp + 8 + 20 * B ≤ C₀ := by
    dsimp only [C₀]
    nlinarith only [hp, hf, hB, mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ 100 + 20 * Cp + 20 * B by positivity)]
  have hCflux : Cf * (60 + 20 * Cp + 8) ≤ C₀ := by
    dsimp only [C₀]
    nlinarith only [hp, hf, hB, mul_nonneg (zero_le_one.trans hf) hB.le]
  -- Normalize both estimates on the smaller cube.
  have hVol := PoincareForms.volume_cube_pos c₀ hSL
  have hVolt := (PoincareForms.volume_cube_lt_top c₀ hSL).ne
  have hVolR : 0 < volume.real S := ENNReal.toReal_pos hVol.ne' hVolt
  have hVolS := Real.sqrt_pos.mpr hVolR
  let Rhs := K * H' * vecEuclideanNorm pp
  have hNorm : C₀ * M = Rhs * Real.sqrt (volume.real S) := by
    dsimp only [M, Rhs, K, P, D, ρ, s]
    rw [sqrt_volume_comparison_eq c₀ hH']
    dsimp only [ζ]
    ring
  refine ⟨?_, ?_⟩
  · have hMlp : MemLp (fun x => V.toFun x - a x) 2 (volume.restrict U) := V.memL2.sub ha
    rw [avgLpNorm_two_abs_eq_ofReal_sqrt_div
      (hMlp.mono_measure (Measure.restrict_mono_set volume hSU)) hVol hVolt]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hVolS).mpr
    exact ((Real.sqrt_le_sqrt (setIntegral_mono_set hMlp.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSU))).trans
      (hVerr.trans (mul_le_mul_of_nonneg_right hCvalue hM))).trans_eq hNorm
  · intro t
    have h := hFlux c₀ hH' hl hσ y Z (fun z hz => (hcell z hz).1) hSR hqhat W pp hmZ hY t
    have hh : H' * m + l * (3 * A) + Real.sqrt (∫ x in U, (W.toFun x - a x) ^ 2) ≤
        (60 + 20 * Cp + 8) * M := by
      have hh' := (add_le_add hMean (mul_le_mul_of_nonneg_left hLA (show 0 ≤ (3 : ℝ) by norm_num)))
      have hh'' : H' * m + l * (3 * A) ≤ 60 * M := by
        have hle : H' * m + l * (3 * A) ≤ 13 * A₀ := by linarith only [hh']
        have h13 := mul_le_mul_of_nonneg_left hA₀M (show (0 : ℝ) ≤ 13 by norm_num)
        linarith only [hle, h13, hM]
      exact (add_le_add hh'' hWerr).trans_eq (by ring)
    have hcoeff := (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hf)).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCflux hM) :
        Cf * ((60 + 20 * Cp + 8) * M) ≤ C₀ * M)
    have hfin := h.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
    rw [hNorm] at hfin
    rw [integral_div, abs_div, abs_of_nonneg hVolR.le, sqrt_setAverage_test_energy_eq hVolR]
    apply (div_le_iff₀ hVolR).mpr
    refine hfin.trans_eq ?_
    have hsq : Real.sqrt (volume.real S) * Real.sqrt (volume.real S) = volume.real S :=
      Real.mul_self_sqrt hVolR.le
    have e : ∀ a E r v : ℝ, 0 < r → r * r = v → a * r * E = a * (E / r) * v := by
      intro a E r v hr h
      rw [← h]
      field_simp
    exact e _ _ _ _ hVolS hsq

end IsotropicDrift.Foundations.ConstitutiveCore

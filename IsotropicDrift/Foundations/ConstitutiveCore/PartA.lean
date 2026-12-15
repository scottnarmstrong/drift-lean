/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.ConstitutiveCore.StripBudget
import IsotropicDrift.Foundations.ConstitutiveCore.CellEstimate
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.FilledSolution
import IsotropicDrift.Foundations.ConstitutiveCore.GridEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.GridSum
import IsotropicDrift.Foundations.ConstitutiveCore.MeanCoordinates
import IsotropicDrift.Foundations.ConstitutiveCore.Transpose
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Measure.LpPower

/-!
# Part (a) of the constitutive comparison

Choose the integer phase by averaging the widened strips, and sum the
one-cube coordinate estimates (Section 11).
-/

public section

open Filter MeasureTheory Set Matrix PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem lattice_grid_center (y z : Fin d → ℤ) (L : ℕ) :
    latticePoint y + (L : ℝ) • latticePoint z = latticePoint (fun i => y i + (L : ℤ) * z i) := by
  funext i
  simp only [latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]

private theorem faceModified_transpose_eq {K : DimensionalConstants d} {H : Set (Label d)}
    {Q : Set (Vec d)} {σ : ℝ} {a : Vec d → Mat d} :
    faceModified K H Q σ (fun x => (a x).transpose) =
      fun x => (faceModified K H Q σ a x).transpose := by
  classical
  funext x
  unfold faceModified
  split <;> simp only [Matrix.transpose_smul, Matrix.transpose_one]

private theorem sqrt_strip_budget {u l sep μ S r : ℝ} (hu : 0 ≤ u) (hl : 0 < l)
    (hsep : 0 ≤ sep) (hr : 0 ≤ r)
    (h : S ≤ stripBudgetConstant d sep * (if u = 0 then 0 else (1 + u) / l) * μ) :
    r * Real.sqrt S ≤ max 1 (Real.sqrt (stripBudgetConstant d sep)) *
      (if u = 0 then 0 else r * ((1 + u) / l) ^ (1 / 2 : ℝ)) * Real.sqrt μ := by
  by_cases hu₀ : u = 0
  · have hs : S ≤ 0 := by simpa only [hu₀, ite_true, mul_zero, zero_mul] using h
    simpa only [hu₀, ite_true, mul_zero, zero_mul, Real.sqrt_zero] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hr
  have hn : 0 ≤ (1 + u) / l := div_nonneg (by positivity) hl.le
  have hC : 0 ≤ stripBudgetConstant d sep := by unfold stripBudgetConstant; positivity
  simp only [hu₀, ite_false, ← Real.sqrt_eq_rpow] at h ⊢
  have h' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hr
  rw [Real.sqrt_mul (mul_nonneg hC hn), Real.sqrt_mul hC] at h'
  refine h'.trans ?_
  have hnr : 0 ≤ r * Real.sqrt ((1 + u) / l) * Real.sqrt μ := by positivity
  exact (by
    calc
      _ = Real.sqrt (stripBudgetConstant d sep) * (r * Real.sqrt ((1 + u) / l) * Real.sqrt μ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hnr).trans_eq (by ring))

private theorem sum_integral_sq_on_grid {U : Set (Vec d)} (y : Fin d → ℤ) {l : ℝ}
    (hl : 0 < l) (Z : Finset (Fin d → ℤ))
    (hZU : ∀ z ∈ Z, cube (latticePoint y + l • latticePoint z) l ⊆ U)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∑ z ∈ Z, ∫ x in cube (latticePoint y + l • latticePoint z) l, f x ^ 2 ≤
      ∫ x in U, f x ^ 2 := by
  let Q (z : Fin d → ℤ) := cube (latticePoint y + l • latticePoint z) l
  have hD : (Z : Set (Fin d → ℤ)).PairwiseDisjoint Q :=
    fun _ _ _ _ hne => pairwise_disjoint_lattice_grid y hl hne
  have ho : ∀ z ∈ Z, MeasurableSet (Q z) := fun z _ =>
    (PoincareForms.isOpen_cube (latticePoint y + l • latticePoint z) l).measurableSet
  change (∑ z ∈ Z, ∫ x in Q z, f x ^ 2) ≤ _
  have hfSq : IntegrableOn (fun x => f x ^ 2) U := hf.integrable_sq
  rw [← integral_biUnion_finset Z ho hD (fun z hz => hfSq.mono_set (hZU z hz))]
  exact setIntegral_mono_set hfSq (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (iUnion₂_subset hZU))

/-- Part (a) of Section 11 for the repaired Dirichlet interface. The numerical
lower bound on the depth base is before the stage and all comparison data,
as is the choice of constants in Section 11 and Appendix A. -/
theorem constitutive_part_a (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d},
      κ.Standing p → FillIISpec κ p kit.fillComp → FlatSpec κ kit.currentRep →
      ∀ {depth : ℝ}, C * max 1 (Real.sqrt (stripBudgetConstant d p.K.rSep)) * κ.C ≤ depth →
      ∀ (N : ℕ) (H : Set (Label d)) {gGap : ℝ},
      0 ≤ gGap → gGap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gGap * (cRad d * γ.radius)) →
      (∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
        closedEBall β.center (0.51 * (cRad d * β.radius))) →
      ∀ (xU : Vec d) (LU l σ lam eps : ℝ) (c : Vec d → Mat d) (Z : Set (Vec d)),
      ConstitutiveHyp p N H xU LU l σ lam eps c Z →
      let U := cube xU LU
      ∀ (g : H1Function U) (F : Vec d → ℝ) (DG V DV : _),
      MemLp F 2 (volume.restrict U) →
      IsDirichletSolution U c (fun _ => 0) F (freeFill kit H xU LU g.toFun) DG V DV →
      let Vflat := fun x => freeFill kit H xU LU g.toFun x +
        cutFill kit H U (fun y => V y - freeFill kit H xU LU g.toFun y) x
      let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (DV x)) F
      let u := uStar H U
      let θ := if u = 0 then 0 else lam ^ (-(1 / 2 : ℝ)) * ((1 + u) / l) ^ (1 / 2 : ℝ)
      let D₀ := Real.sqrt (∫ x in U, vecDot (DV x) (matVecMul (symmPart (c x)) (DV x))) +
        (vecLpNorm 2 U DG).toReal + u * (eLpNorm F 2 (volume.restrict U)).toReal
      ∃ (y₀ : Fin d → ℤ) (DVf : Vec d → Vec d),
        MemLp Vflat 2 (volume.restrict U) ∧ VecMemLp 2 U DVf ∧ HasWeakGradientOn U Vflat DVf ∧
        IsW10pIn 2 U (fun x => Vflat x - V x) (fun x => DVf x - DV x) ∧
        Real.sqrt (∑ᶠ z ∈ {z : Fin d → ℤ | cube (latticePoint y₀ + l • latticePoint z) l ⊆ U ∧
            Disjoint (cube (latticePoint y₀ + l • latticePoint z) l) Z ∧
            ∀ q ∈ cube (latticePoint y₀ + l • latticePoint z) l, ∀ b ∈ frontier U, 2 * l ≤ dist q b},
          l ^ d * vecNormSq (⨍ x in cube (latticePoint y₀ + l • latticePoint z) l,
            (qhat x - σ • DVf x))) ≤
        depth ^ (N + 1) * ((Real.sqrt eps + θ) * D₀ +
          (l + u * lam ^ (-(1 / 2 : ℝ))) * (eLpNorm F 2 (volume.restrict U)).toReal) := by
  obtain ⟨C₀, hC₀, hCell⟩ := exists_constitutive_cell_estimate hd
  let C := max 1 (C₀ * Real.sqrt (3 * (d : ℝ)))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro κ p kit hstand hfill hflat depth hDepthBase N H gGap hg hg' hgap hsupp xU LU l σ lam eps c Z hh
    U g F DG V DV hF hsol Vflat qhat u θ D₀
  classical
  have hhT := constitutiveHyp_transpose hh
  obtain ⟨⟨j, hj⟩, hLU, hσ, hσ', hlam, hlam', he, he', hH, hu, hm, ⟨M, hM⟩,
    ⟨lam₀, hlam₀, hc⟩, hclose, _, hQspec⟩ := hh
  let L : ℕ := 3 ^ j
  have hLn : 0 < L := by dsimp only [L]; positivity
  have hL : (L : ℝ) = l := by dsimp only [L]; rw [Nat.cast_pow, hj]; norm_num
  have hl : 0 < l := hL ▸ Nat.cast_pos.mpr hLn
  have hLU₀ : 0 < LU := (mul_pos (by norm_num) hl).trans_le hLU
  have hu₀ : 0 ≤ u := uStar_nonneg hH
  have hU : IsFillWindow U := ⟨PoincareForms.isOpen_cube xU LU, Or.inl ⟨xU, LU, hLU₀, rfl⟩⟩
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube xU LU).isBoundedDomain.isBounded
  have hfin := finite_labelsInside_fillComponents hH hUb hg hg' hgap
  obtain ⟨gval, ggrad, gweak, vval, vgrad, vweak, hz, heq₀⟩ := hsol
  let G : H1Function U := ⟨freeFill kit H xU LU g.toFun, DG, gval, ggrad, gweak⟩
  let v : H1Function U := ⟨V, DV, vval, vgrad, vweak⟩
  have hz' : IsW10pIn 2 U (v - G).toFun (v - G).grad := hz
  have hG := freeFill_gradient_zero (show 0 < d by omega) hstand hfill hH hg hg' hgap hLU₀
    (by linarith only [hu₀, hu, hLU]) g G rfl
  obtain ⟨W, hW, hWtr, hW₀⟩ := exists_filledSolution hstand hfill hH hU hUb hfin G v hz' hG
  have hWEq : W.toFun = Vflat := hW
  have hpos : ∀ᵐ x ∂volume.restrict U,
      0 ≤ vecDot (v.grad x) (matVecMul (symmPart (c x)) (v.grad x)) := hc.mono fun _ hx =>
    (mul_nonneg hlam₀.le (vecNormSq_nonneg _)).trans (hx _)
  have heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (c x) (v.grad x)) (φ.grad x) = ∫ x in U, F x * φ x := by
    intro φ
    simpa only [Pi.zero_apply, add_zero] using (heq₀ φ).2.2
  have hq : VecMemLp 2 U (fun x => matVecMul (c x) (v.grad x)) := by
    have hc' := RoughDrift.isBoundedCoercive_of hm hM (hc.mono fun _ hx ξ =>
      (hx ξ).trans_eq (vecDot_symmPart_matVecMul _ _))
    exact hc'.memVectorL2On_matVecMul v.gradMemL2
  have hRep := (constitutiveQhat_weak_and_local_pairing hH hU.1 hUb hsupp hflat hq hF heq).1
  let Y := fun x => qhat x - σ • W.grad x
  have hY : MemVectorL2On U Y := fun i => (hRep i).sub ((W.gradMemL2 i).const_mul σ)
  obtain ⟨μ, hμ, hμe, hμD⟩ := exists_constitutive_energy_measure hu₀ vgrad ggrad hq hF hpos
  let : IsFiniteMeasure μ := hμ
  let Q (y z : Fin d → ℤ) := cube (latticePoint y + l • latticePoint z) l
  let R (y : Fin d → ℤ) : Set (Fin d → ℤ) := {z | Q y z ⊆ U ∧ Disjoint (Q y z) Z ∧
    ∀ x ∈ Q y z, ∀ b ∈ frontier U, 2 * l ≤ dist x b}
  have hR (y : Fin d → ℤ) : (R y).Finite :=
    (finite_lattice_grid_subset y hl hUb).subset (fun _ hz => hz.1)
  let A (y : Fin d → ℤ) := (hR y).toFinset
  have hsep : 0 ≤ p.K.rSep := (mul_nonneg (by norm_num) (by unfold cRad; positivity)).trans p.K.rSep_ge
  have huL : u ≤ (L : ℝ) := hL.symm ▸ (show u ≤ l by linarith only [hu, hu₀])
  obtain ⟨y, hy⟩ := exists_strip_budget (show 0 < d by omega) hLn μ (U := U) hu₀ huL hsep A
  simp only [hL] at hy
  let B (z : Fin d → ℤ) := U ∩ faceStrip (Q y z) ((p.K.rSep + 4) * u + 21 * u)
  let P (z : Fin d → ℤ) := μ.real (Q y z)
  let S (z : Fin d → ℤ) := μ.real (B z)
  let T (z : Fin d → ℤ) := ∫ x in Q y z, F x ^ 2
  let a (z : Fin d → ℤ) (i : Fin d) := Real.sqrt (volume.real (Q y z)) * (⨍ x in Q y z, Y x) i
  let r := lam ^ (-(1 / 2 : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg hlam.le _
  have hAQ (z : Fin d → ℤ) (hz : z ∈ A y) : Q y z ⊆ U := ((hR y).mem_toFinset.mp hz).1
  have hTO (z : Fin d → ℤ) (hz : z ∈ A y) :
      Real.sqrt (T z) = (eLpNorm F 2 (volume.restrict (Q y z))).toReal := by
    have ht := hF.mono_measure (Measure.restrict_mono_set volume (hAQ z hz))
    change Real.sqrt (∫ x in Q y z, F x ^ 2) = _
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq ht, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hCellBound (z : Fin d → ℤ) (hz : z ∈ A y) (i : Fin d) :
      |a z i| ≤ (C₀ * κ.C ^ (N + 1)) *
        (Real.sqrt eps * Real.sqrt (P z) + r * Real.sqrt (S z) + (l + u * r) * Real.sqrt (T z)) := by
    have hzspec := (hR y).mem_toFinset.mp hz
    let x := latticePoint y + l • latticePoint z
    have hzx : x = latticePoint (fun i => y i + (L : ℤ) * z i) := by
      change latticePoint y + l • latticePoint z = _
      rw [← hL]
      exact lattice_grid_center y z L
    have hspec := hQspec (fun i => y i + (L : ℤ) * z i)
    have hspecT := hhT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun i => y i + (L : ℤ) * z i)
    rw [← hzx] at hspec hspecT
    obtain ⟨hfl, _⟩ := hspec hzspec.1 hzspec.2.1 hzspec.2.2
    obtain ⟨_, hxT⟩ := hspecT hzspec.1 hzspec.2.1 hzspec.2.2
    rw [faceModified_transpose_eq] at hxT
    have bound := hCell hstand hfill hflat hH hg hg' hgap hsupp xU x LU l σ lam eps hLU₀ hl
      hσ hσ' hlam hlam' he he' hu hzspec.1 hzspec.2.2 c F hfl hxT hclose G v W hz' hW hW₀ hq hF heq hpos i
    have hqo := PoincareForms.isOpen_cube x l
    have hqb := (PoincareForms.isOpenBoundedConvexDomain_cube x l).isBoundedDomain.isBounded
    have hmo : MeasurableSet (B z) := hU.1.measurableSet.inter
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
    have hvol : 0 < volume.real (Q y z) :=
      ENNReal.toReal_pos (PoincareForms.volume_cube_pos x hl).ne' hqb.measure_lt_top.ne
    have hX : 0 < Real.sqrt (volume.real (Q y z)) := Real.sqrt_pos.mpr hvol
    have hn := abs_sqrt_volume_setAverage_coordinate (J := Y)
      (fun k => (hY k).mono_measure (Measure.restrict_mono_set volume hzspec.1)) hvol hqb i
    change |a z i| = |∫ t in Q y z, vecDot (basisVec i) (Y t)| / _ at hn
    rw [hn, div_le_iff₀ hX]
    have hP : P z = ∫ x in Q y z, constitutiveDensity u c v.grad G.grad F x := by
      exact (hμe _ hqo.measurableSet).trans (by rw [inter_eq_left.mpr hzspec.1])
    have hS : S z = ∫ x in B z, constitutiveDensity u c v.grad G.grad F x := by
      exact (hμe _ hmo).trans (by rw [inter_eq_left.mpr inter_subset_left])
    rw [hP, hS, hTO z hz]
    exact bound.trans_eq (by ring)
  have hSq := sqrt_sum_coord_sq_le (A y) a P S T
    (mul_nonneg hC₀.le (pow_nonneg (zero_le_one.trans κ.one_le_C) _))
    (Real.sqrt_nonneg eps) hr (add_nonneg hl.le (mul_nonneg hu₀ hr))
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hCellBound
  have hP := (measureReal_biUnion_finset (μ := μ) (s := A y) (f := Q y)
    (fun _ _ _ _ hne => pairwise_disjoint_lattice_grid y hl hne)
    (fun z _ => (PoincareForms.isOpen_cube (latticePoint y + l • latticePoint z) l).measurableSet) (fun z _ => measure_ne_top μ (Q y z))).symm
  have hPS : ∑ z ∈ A y, P z ≤ μ.real univ :=
    hP.trans_le (measureReal_mono (subset_univ _))
  have hTS := sum_integral_sq_on_grid y hl (A y) hAQ hF
  have hTroot := (Real.sqrt_le_sqrt hTS).trans_eq
    (by rw [← toReal_eLpNorm_two_sq_eq_integral_sq hF, Real.sqrt_sq ENNReal.toReal_nonneg])
  let D := max 1 (Real.sqrt (stripBudgetConstant d p.K.rSep))
  have hSroot : r * Real.sqrt (∑ z ∈ A y, S z) ≤ D * θ * Real.sqrt (μ.real univ) :=
    sqrt_strip_budget hu₀ hl hsep hr hy
  have hθ : 0 ≤ θ := by
    dsimp only [θ]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hr (Real.rpow_nonneg (div_nonneg (by positivity) hl.le) _)
  have hBudget := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hPS).trans hμD) (Real.sqrt_nonneg eps))
    (hSroot.trans (mul_le_mul_of_nonneg_left hμD (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hθ))))
    (mul_le_mul_of_nonneg_left hTroot (add_nonneg hl.le (mul_nonneg hu₀ hr)))
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D₀ := (Real.sqrt_nonneg _).trans hμD
  have hTerms : Real.sqrt eps * D₀ + D * θ * D₀ +
      (l + u * r) * (eLpNorm F 2 (volume.restrict U)).toReal ≤
      D * ((Real.sqrt eps + θ) * D₀ + (l + u * r) * (eLpNorm F 2 (volume.restrict U)).toReal) := by
    have ha := le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg eps) hD₀) hD
    have hb := le_mul_of_one_le_left (mul_nonneg (add_nonneg hl.le (mul_nonneg hu₀ hr))
      (show 0 ≤ (eLpNorm F 2 (volume.restrict U)).toReal from ENNReal.toReal_nonneg)) hD
    exact (add_le_add (add_le_add ha le_rfl) hb).trans_eq (by ring)
  let Acoef := (C₀ * κ.C ^ (N + 1)) * Real.sqrt (3 * (d : ℝ))
  have hAcoef : 0 ≤ Acoef := mul_nonneg (mul_nonneg hC₀.le (pow_nonneg (zero_le_one.trans κ.one_le_C) _))
    (Real.sqrt_nonneg _)
  have hTotal := hSq.trans (mul_le_mul_of_nonneg_left (hBudget.trans hTerms) hAcoef)
  have hCoef : Acoef * D ≤ depth ^ (N + 1) := by
    have hCD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hD
    have h₁ : Acoef * D ≤ (C * D) * κ.C ^ (N + 1) := by
      have hh : (C₀ * Real.sqrt (3 * (d : ℝ))) * (D * κ.C ^ (N + 1)) ≤ C * (D * κ.C ^ (N + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (zero_le_one.trans hD) (pow_nonneg (zero_le_one.trans κ.one_le_C) _))
      exact (show Acoef * D = (C₀ * Real.sqrt (3 * (d : ℝ))) * (D * κ.C ^ (N + 1)) by
        dsimp only [Acoef]; ring).le.trans (hh.trans_eq (by ring))
    exact h₁.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ hCD (Nat.succ_ne_zero N))
      (pow_nonneg (zero_le_one.trans κ.one_le_C) _)).trans
      (by rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hCD) (zero_le_one.trans κ.one_le_C))
            hDepthBase _))
  have hRHS : 0 ≤ (Real.sqrt eps + θ) * D₀ + (l + u * r) *
      (eLpNorm F 2 (volume.restrict U)).toReal :=
    add_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hθ) hD₀)
      (mul_nonneg (add_nonneg hl.le (mul_nonneg hu₀ hr)) ENNReal.toReal_nonneg)
  have hsum : (∑ z ∈ A y, ∑ i, (a z i) ^ 2) =
      ∑ᶠ z ∈ R y, l ^ d * vecNormSq (⨍ x in Q y z, Y x) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hR y)]
    apply Finset.sum_congr rfl
    intro z _
    rw [show (∑ i, (a z i) ^ 2) =
        volume.real (Q y z) * vecNormSq (⨍ x in Q y z, Y x) from
        sum_sqrt_mul_coordinate_sq _ measureReal_nonneg]
    rw [measureReal_def, PoincareForms.volume_cube _ hl, ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
  refine ⟨y, W.grad, hWEq ▸ W.memL2, W.gradMemL2, hWEq ▸ W.hasWeakGradient, ?_, ?_⟩
  · rw [← hWEq]
    exact hWtr
  · change Real.sqrt (∑ᶠ z ∈ R y, l ^ d * vecNormSq (⨍ x in Q y z, Y x)) ≤ _
    rw [← hsum]
    exact (hTotal.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hCoef hRHS)

end IsotropicDrift.Foundations.ConstitutiveCore

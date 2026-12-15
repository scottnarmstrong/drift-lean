/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Proofs.CloseExtension.Harnack
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Measure.AffineVolume
import PDEFoundation.PDE.ConstantSkew
import PDEFoundation.Sobolev.H1.Affine
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# `t.harnack` with the empty hierarchy on small balls

The first application of `t.harnack` in the proof of `l.unit` (Section 13). On a
ball on which the coefficient is within `ρ / 2` of `ρ (Id + k)`, `k` skew, every positive
solution `v` of the adjoint equation with drift `v D`, `|D| ≤ |F|`, has a logarithm whose
essential oscillation on the quarter ball is bounded in terms of `F` only. The constant skew
matrix is removed from the coefficient, the coefficient is divided by `ρ` and the ball is
translated to the origin.
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem translateSet_neg_ball {x : Vec d} {s : ℝ} (hs : 0 < s) :
    translateSet x (eBall 0 (2 * s)) = euclideanBall x (2 * s) := by
  ext y
  rw [mem_translateSet_iff_sub_mem,
    mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos hs)]
  change vecEuclideanNorm (y - x - 0) < 2 * s ↔ _
  rw [sub_zero]

private theorem matOpNorm_le_of_opNormLe {M : Mat d} {c : ℝ} (hc : 0 ≤ c) (h : OpNormLe M c) :
    matOpNorm M ≤ c := by
  refine csSup_le ⟨_, 0, ?_, rfl⟩ ?_
  · change vecEuclideanNorm (0 : Vec d) ≤ 1
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_le_one
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (h ξ).trans (mul_le_of_le_one_right hc hξ)

/-- A matrix within `1/2` of the identity satisfies the two pointwise bounds of `t.harnack`. -/
private theorem bounds_of_close_one {A : Mat d} (h : OpNormLe (A - 1) (1 / 2)) :
    matOpNorm A ≤ 2 ∧ ∀ ξ : Vec d,
      1 / 2 * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart A) ξ) := by
  have hsplit (ξ : Vec d) : matVecMul A ξ = ξ + matVecMul (A - 1) ξ := by
    change A *ᵥ ξ = ξ + (A - 1) *ᵥ ξ
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  refine ⟨matOpNorm_le_of_opNormLe (by norm_num) fun ξ => ?_, fun ξ => ?_⟩
  · rw [hsplit]
    have h₁ := vecEuclideanNorm_add_le ξ (matVecMul (A - 1) ξ)
    linarith only [h₁, h ξ, vecEuclideanNorm_nonneg ξ]
  · rw [vecDot_symmPart_matVecMul, hsplit]
    have hadd : vecDot ξ (ξ + matVecMul (A - 1) ξ) =
        vecNormSq ξ + vecDot ξ (matVecMul (A - 1) ξ) := by
      simp only [vecNormSq, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsmall : |vecDot ξ (matVecMul (A - 1) ξ)| ≤ 1 / 2 * vecNormSq ξ := by
      refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
      rw [← vecEuclideanNorm_sq, pow_two]
      exact (mul_le_mul_of_nonneg_left (h ξ) (vecEuclideanNorm_nonneg ξ)).trans_eq (by ring)
    rw [hadd]
    linarith only [(abs_le.mp hsmall).1]

private theorem vecDot_flux_normalize (M : Mat d) (k : Mat d) (ρ : ℝ) (hρ : ρ ≠ 0)
    (p q z : Vec d) (v : ℝ) :
    vecDot (matVecMul (ρ⁻¹ • M - k).transpose p + v • (ρ⁻¹ • q)) z =
      ρ⁻¹ * vecDot (matVecMul (M.transpose - ρ • k.transpose) p + v • q) z := by
  have h : (ρ⁻¹ • M - k).transpose = ρ⁻¹ • (M.transpose - ρ • k.transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, smul_sub, inv_smul_smul₀ hρ]
  rw [h, smul_comm v ρ⁻¹ q]
  change ((ρ⁻¹ • (M.transpose - ρ • k.transpose)) *ᵥ p + ρ⁻¹ • (v • q)) ⬝ᵥ z =
    ρ⁻¹ * (((M.transpose - ρ • k.transpose) *ᵥ p + v • q) ⬝ᵥ z)
  rw [Matrix.smul_mulVec, ← smul_add, smul_dotProduct, smul_eq_mul]

/-- The weak equation after removing the constant skew matrix, normalizing by `ρ` and
translating the centre `x` to the origin. -/
private theorem translated_equation {x : Vec d} {s ρ : ℝ} (hs : 0 < s) (hρ : ρ ≠ 0)
    {a : CoeffField d} {k : Mat d} (hk : k.transpose = -k)
    {v : H1Function (euclideanBall x (2 * s))} {D : Vec d → Vec d}
    (hv : IsWeakDivergenceFormSolutionOn (fun y => (a y).transpose) (euclideanBall x (2 * s))
      v 0 (fun y => v y • D y)) (φ : WeakTestFunction (eBall (0 : Vec d) (2 * s))) :
    let H := fun y : Vec d => vecDot
      (matVecMul (ρ⁻¹ • a (y + x) - k).transpose (v.grad (y + x)) + v (y + x) • (ρ⁻¹ • D (y + x)))
      (fun i => φ.partialDeriv i y)
    IntegrableOn H (eBall 0 (2 * s)) ∧ ∫ y in eBall 0 (2 * s), H y = 0 := by
  intro H
  let B := euclideanBall x (2 * s)
  let C : Mat d := ρ • k.transpose
  have hC : matTranspose C = -C := by
    change (ρ • k.transpose).transpose = -(ρ • k.transpose)
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, hk, smul_neg, neg_neg]
  have hball := translateSet_neg_ball (x := x) hs
  let ψ : WeakTestFunction B :=
    { toFun := fun y => φ (y - x)
      contDiff := φ.contDiff.comp (contDiff_id.sub contDiff_const)
      hasCompactSupport := φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)
      tsupport_subset := by
        intro y hy
        have hy' : y - x ∈ tsupport φ.toFun := by
          rw [show (fun y => φ (y - x)) = φ.toFun ∘ Homeomorph.subRight x from rfl,
            tsupport_comp_eq_preimage] at hy
          exact hy
        change y ∈ euclideanBall x (2 * s)
        rw [← hball, mem_translateSet_iff_sub_mem]
        exact φ.tsupport_subset hy' }
  have hψ (y : Vec d) : ψ.grad (y + x) = fun i => φ.partialDeriv i y := by
    funext i
    change fderiv ℝ (fun z => φ.toFun (z - x)) (y + x) (basisVec i) =
      fderiv ℝ φ.toFun y (basisVec i)
    rw [show (fun z => φ.toFun (z - x)) = fun z => φ.toFun (z + -x) by
      simp only [sub_eq_add_neg], fderiv_comp_add_right, add_neg_cancel_right]
  obtain ⟨htest, heq⟩ := (hv.sub_const_skew hC) ψ
  let G := fun w : Vec d => vecDot (matVecMul ((a w).transpose - C) (v.grad w) + v w • D w)
    (ψ.grad w)
  have hsplit : G = fun w => vecDot (matVecMul ((a w).transpose - C) (v.grad w)) (ψ.grad w) +
      vecDot (v w • D w) (ψ.grad w) := by
    funext w
    simp only [G, vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hGint : IntegrableOn G B := by
    rw [hsplit]
    exact htest.flux_integrable.add htest.forcing_integrable
  have hGzero : ∫ w in B, G w = 0 := by
    rw [hsplit, integral_add htest.flux_integrable htest.forcing_integrable, heq]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_add_cancel]
  have hHG : H = fun y => ρ⁻¹ * G (y + x) := by
    funext y
    simp only [H, G, C, hψ]
    exact vecDot_flux_normalize _ _ ρ hρ _ _ _ _
  have hmp := measurePreserving_addRight_restrict_translateSet x (eBall (0 : Vec d) (2 * s))
  rw [hball] at hmp
  refine ⟨?_, ?_⟩
  · rw [hHG]
    exact (hmp.integrable_comp_of_integrable hGint).const_mul _
  · rw [hHG, integral_const_mul,
      setIntegral_comp_addRight_translateSet x (eBall (0 : Vec d) (2 * s)) G, hball, hGzero,
      mul_zero]

private theorem empty_admissible {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    IsAdmissibleHierarchy S 0 (∅ : Set (Label d)) := by
  refine ⟨⟨fun _ h => h.elim, fun _ _ => ?_⟩, fun _ h => h.elim, fun _ h => h.elim, fun k y => ?_⟩
  · exact Set.finite_empty.subset fun _ h => h.1.elim
  · simp

/-- **`t.harnack` with the empty hierarchy on a small ball** (Section 13). The
constant `C` depends on the ball, the coefficient and the majorant `F`, and is uniform over the
positive solutions `v` and the drifts `D` with `|D| ≤ |F|`. -/
theorem unit_local_harnack (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ _ =>
      ∀ (a : CoeffField d) (F : Vec d → Vec d) (x : Vec d) (s ρ : ℝ) (k : Mat d),
        0 < s → 0 < ρ → k.transpose = -k →
        AEStronglyMeasurable a (volumeOn (euclideanBall x (2 * s))) →
        (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), OpNormLe (a y - ρ • (1 + k)) (ρ / 2)) →
        (∀ i : Fin d, MemLp (fun y => F y i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
        ∃ C : ℝ, ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
          (∀ i : Fin d, MemLp (fun y => D y i) (2 * d : ℕ)
            (volumeOn (euclideanBall x (2 * s)))) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)),
            vecEuclideanNorm (D y) ≤ vecEuclideanNorm (F y)) →
          (∀ᵐ y ∂volumeOn (euclideanBall x (2 * s)), 0 < v y) →
          IsWeakDivergenceFormSolutionOn (fun y => (a y).transpose) (euclideanBall x (2 * s))
            v 0 (fun y => v y • D y) →
          ∃ lo hi, hi - lo ≤ C ∧
            ∀ᵐ y ∂volumeOn (euclideanBall x (s / 2)), Real.log (v y) ∈ Icc lo hi := by
  obtain ⟨CH, hCH⟩ := harnack hd
  unfold ForHierarchyScales EventuallyDim EventuallyScales at *
  iterate 8
    refine hCH.mono fun _ hCH => ?_
  intro K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd
  refine (hCH K hA hEff hSep hShell h0 E hB hCap hDep α hα hαd).mono fun _ hm => ?_
  refine hm.mono fun _ hη S hS a F x s ρ k hs hρ hk ha hclose hF => ?_
  have hH := hη S hS
  let B := euclideanBall x (2 * s)
  let B0 := eBall (0 : Vec d) (2 * s)
  have hball : translateSet x B0 = B := translateSet_neg_ball hs
  have hmp : MeasurePreserving (fun y : Vec d => y + x) (volumeOn B0) (volumeOn B) :=
    hball ▸ measurePreserving_addRight_restrict_translateSet x B0
  have hfin : volume B0 ≠ ∞ := by
    rw [show volume B0 = volume B by rw [← hball, volume_translateSet_eq]]
    exact ((Metric.isBounded_ball.subset (euclideanBall_subset_supBall
      (mul_pos two_pos hs))).measure_lt_top (μ := volume)).ne
  let : IsFiniteMeasure (volumeOn B0) := isFiniteMeasure_restrict.mpr hfin
  have hpos0 : volume B0 ≠ 0 := by
    rw [show volume B0 = volume B by rw [← hball, volume_translateSet_eq]]
    exact ((isOpen_euclideanBall x (2 * s)).measure_pos volume
      ⟨x, center_mem_euclideanBall x (mul_pos two_pos hs)⟩).ne'
  -- the majorant of the drift on the translated ball
  let g := fun y : Vec d => ρ⁻¹ * vecEuclideanNorm (F (y + x))
  have hg : MemLp g (2 * d : ℕ) (volumeOn B0) :=
    ((GradMemLpOn.memLp_vecEuclideanNorm (U := B) (Du := F) hF).comp_measurePreserving
      hmp).const_mul ρ⁻¹
  have hgfin : avgLpNorm (2 * d : ℕ) B0 g ≠ ∞ :=
    (hg.smul_measure (ENNReal.inv_ne_top.mpr hpos0)).eLpNorm_ne_top
  let N := (avgLpNorm (2 * d : ℕ) B0 g).toReal
  refine ⟨CH * (1 + s * N + (1 / 2 : ℝ) ^ (-((4 * (d : ℝ) - 3) / (8 * d - 12))) * s * 0),
    fun v D hD hDF hv hsol => ?_⟩
  let A := fun y : Vec d => ρ⁻¹ • a (y + x) - k
  let b := fun y : Vec d => ρ⁻¹ • D (y + x)
  let h : H1Function B0 := (show H1Function B0 from by
    have e : translateSet (-x) B = B0 := by
      rw [← hball, translateSet_translateSet, add_neg_cancel, translateSet_zero]
    exact e ▸ v.translate (-x))
  have hfun : ∀ (U : Set (Vec d)) (e : translateSet (-x) B = U),
      (e ▸ v.translate (-x) : H1Function U).toFun = (fun y => v (y + x)) ∧
      (e ▸ v.translate (-x) : H1Function U).grad = (fun y => v.grad (y + x)) := by
    rintro U rfl
    refine ⟨funext fun y => ?_, funext fun y => ?_⟩
    · change v (y - -x) = v (y + x)
      rw [sub_neg_eq_add]
    · change v.grad (y - -x) = v.grad (y + x)
      rw [sub_neg_eq_add]
  have hval : h.toFun = fun y => v (y + x) := (hfun B0 _).1
  have hgrad : h.grad = fun y => v.grad (y + x) := (hfun B0 _).2
  have hA : AEStronglyMeasurable A (volume.restrict B0) :=
    ((ha.comp_measurePreserving hmp).const_smul ρ⁻¹).sub aestronglyMeasurable_const
  have hA1 : ∀ᵐ y ∂volume.restrict B0, OpNormLe (A y - 1) (1 / 2) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hclose] with y hy ξ
    have e : A y - 1 = ρ⁻¹ • (a (y + x) - ρ • (1 + k)) := by
      simp only [A]
      rw [smul_sub, inv_smul_smul₀ hρ.ne']
      abel
    rw [e]
    change vecEuclideanNorm ((ρ⁻¹ • (a (y + x) - ρ • (1 + k))) *ᵥ ξ) ≤ _
    rw [Matrix.smul_mulVec, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hρ)]
    refine (mul_le_mul_of_nonneg_left (hy ξ) (inv_nonneg.mpr hρ.le)).trans_eq ?_
    field_simp
  have hAb := hA1.mono fun _ hy => bounds_of_close_one hy
  have hb (i : Fin d) : MemLp (fun y => b y i) (2 * d : ℕ) (volume.restrict B0) :=
    ((hD i).comp_measurePreserving hmp).const_mul ρ⁻¹
  have hW : IsW1pLocOn B0 2 h.toFun h.grad :=
    ⟨h.hasWeakGradient, fun Q _ hQ =>
      ⟨h.memL2.mono_measure (Measure.restrict_mono_set volume hQ),
        fun i => (h.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hQ)⟩⟩
  have hhpos : ∀ᵐ y ∂volume.restrict B0, 0 < h.toFun y := by
    rw [hval]
    exact hmp.quasiMeasurePreserving.ae hv
  have heq : ∀ φ : WeakTestFunction B0,
      IntegrableOn (fun y => vecDot (matVecMul (A y).transpose (h.grad y) + h.toFun y • b y)
        (fun i => φ.partialDeriv i y)) B0 ∧
      ∫ y in B0, vecDot (matVecMul (A y).transpose (h.grad y) + h.toFun y • b y)
        (fun i => φ.partialDeriv i y) = 0 := by
    intro φ
    rw [hval, hgrad]
    exact translated_equation hs hρ.ne' hk hsol φ
  have hN₁ : avgLpNorm (2 * d : ℕ) B0
      ((closure (ballUnion 2.10 (∅ : Set (Label d))))ᶜ.indicator fun y =>
        vecEuclideanNorm (b y)) ≤ ENNReal.ofReal N := by
    rw [show (closure (ballUnion 2.10 (∅ : Set (Label d))))ᶜ = univ by simp [ballUnion],
      indicator_univ, ENNReal.ofReal_toReal hgfin]
    have hbm : AEStronglyMeasurable (fun y => vecEuclideanNorm (b y))
        ((volume B0)⁻¹ • volume.restrict B0) :=
      (GradMemLpOn.memLp_vecEuclideanNorm (U := B0) (Du := b)
        hb).aestronglyMeasurable.smul_measure _
    refine eLpNorm_mono_ae hbm (Measure.ae_smul_measure ?_ _)
    filter_upwards [hmp.quasiMeasurePreserving.ae hDF] with y hy
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) (vecEuclideanNorm_nonneg _))]
    simp only [b]
    rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hρ)]
    exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hρ.le)
  have hN₂ : avgLpNorm (2 * d : ℕ) B0
      ((B0 \ (closure (ballUnion 2.10 (∅ : Set (Label d))))ᶜ).indicator fun y =>
        Real.sqrt (vecDot (b y) (matVecMul (symmPart (A y))⁻¹ (b y)))) ≤ ENNReal.ofReal 0 := by
    rw [show B0 \ (closure (ballUnion 2.10 (∅ : Set (Label d))))ᶜ = ∅ by simp [ballUnion],
      indicator_empty]
    simp [avgLpNorm]
  obtain ⟨lo, hi, hwidth, hband⟩ := hH 0 ∅ (empty_admissible S) s hs
    (fun _ h => h.elim) (1 / 2) (by norm_num) (by norm_num) A b h.toFun h.grad hA
    ⟨2, hAb.mono fun _ hy => hy.1⟩ (hAb.mono fun _ hy => hy.2)
    (hAb.mono fun _ hy _ => hy) hb hW hhpos heq N 0 ENNReal.toReal_nonneg le_rfl hN₁ hN₂
  refine ⟨lo, hi, hwidth, ?_⟩
  -- translate the band back to the ball centred at `x`
  have hball' : translateSet x (eBall (0 : Vec d) (s / 2)) = euclideanBall x (s / 2) := by
    have := translateSet_neg_ball (x := x) (s := s / 4) (by positivity)
    rwa [show 2 * (s / 4) = s / 2 by ring] at this
  have hback : MeasurePreserving (fun y : Vec d => y - x)
      (volumeOn (euclideanBall x (s / 2))) (volumeOn (eBall (0 : Vec d) (s / 2))) :=
    hball' ▸ measurePreserving_subRight_restrict_translateSet x (eBall (0 : Vec d) (s / 2))
  filter_upwards [hback.quasiMeasurePreserving.ae hband] with y hy
  rw [hval] at hy
  simpa only [sub_add_cancel, mem_Icc] using hy

end IsotropicDrift.Construction

end

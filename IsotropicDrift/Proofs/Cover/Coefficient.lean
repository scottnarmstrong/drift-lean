/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Geometry
public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.FaceModified
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Foundations.Params.Contrast
import IsotropicDrift.Foundations.SobolevAdapt.Ellipticity
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The coefficient bounds off the removed balls and off `B_*`

The first and third bounds of `t.structure`(ii) (Section 15): the contrast `e.contrast`
(Section 3) outside `B_{1.60}[ℋ_n]`, and the excess on the cubes of side `r_n`
which miss the pending material, from (H4)(a).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology MatrixOrder

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem euclidean_zero : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 := by
  have h := PDE.vecEuclideanNorm_smul (0 : ℝ) (0 : PDE.Vec d)
  rwa [zero_smul, abs_zero, zero_mul] at h

/-- The pointwise step of `e.contrast` (Section 3). -/
private theorem contrast_point (K : DimensionalConstants d) {Λ : ℝ} (hΛ : Λ ≤ 1 + K.c0)
    {A H : PDE.Mat d} {ρ β : ℝ} (hΛ1 : 1 ≤ Λ)
    (hell : ∀ ξ : PDE.Vec d,
      PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul A ξ) ∧
        Λ⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul A⁻¹ ξ))
    (hβ : β ≤ K.cEff / 2)
    (hH : ∀ ξ : PDE.Vec d, PDE.vecEuclideanNorm (PDE.matVecMul H ξ) ≤
      (β - |ρ - 1|) * PDE.vecEuclideanNorm ξ) (ξ : PDE.Vec d) :
    PDE.vecEuclideanNorm (PDE.matVecMul (ρ • A - H - 1) ξ) ≤
      K.cEff * PDE.vecEuclideanNorm ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h : PDE.matVecMul (ρ • A - H - 1) (0 : PDE.Vec d) = 0 :=
      Matrix.mulVec_zero _
    rw [h, euclidean_zero, mul_zero]
  have hpos : 0 < PDE.vecEuclideanNorm ξ := by
    refine lt_of_lt_of_le ?_ (PDE.norm_le_vecEuclideanNorm ξ)
    exact norm_pos_iff.mpr hξ
  have hm : PDE.IsEllipticMatrix 1 Λ A :=
    ⟨zero_lt_one, hΛ1, fun x => by rw [one_mul]; exact (hell x).1, fun x => (hell x).2⟩
  have hman := (Foundations.SobolevAdapt.isManuscriptEllipticMatrix_iff zero_lt_one hΛ1).mpr hm
  have h1 : 1 ≤ PDE.symmPart A := by
    rw [Matrix.le_iff]
    have h := hman.1
    rw [one_smul] at h
    exact h
  have h2 : PDE.symmPart A +
      (PDE.skewPart A).transpose * (PDE.symmPart A)⁻¹ * PDE.skewPart A ≤ Λ • 1 := by
    rw [Matrix.le_iff]
    exact hman.2
  have ha := K.norm_sub_one_le_of_contrast hΛ h1 h2
  have hsqrt : 2 * Real.sqrt K.c0 ≤ K.cEff / 4 := by
    have h := Real.sqrt_le_sqrt K.c0_le_cEff
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq K.cEff_pos.le,
      show Real.sqrt 64 = 8 by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    linarith only [h]
  have haξ : PDE.vecEuclideanNorm (PDE.matVecMul (A - 1) ξ) ≤
      K.cEff / 4 * PDE.vecEuclideanNorm ξ :=
    (ha ξ).trans (mul_le_mul_of_nonneg_right hsqrt hpos.le)
  have hρ : |ρ - 1| ≤ β := by
    have h := le_trans (Real.sqrt_nonneg _) (hH ξ)
    have := nonneg_of_mul_nonneg_left h hpos
    linarith only [this]
  have hAξ : PDE.vecEuclideanNorm (PDE.matVecMul A ξ) ≤
      (1 + K.cEff / 4) * PDE.vecEuclideanNorm ξ := by
    have heq : PDE.matVecMul A ξ = PDE.matVecMul (A - 1) ξ + ξ := by
      change A.mulVec ξ = (A - 1).mulVec ξ + ξ
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
    rw [heq]
    refine (PDE.vecEuclideanNorm_add_le _ _).trans ?_
    linarith only [haξ]
  have heq : PDE.matVecMul (ρ • A - H - 1) ξ =
      PDE.matVecMul (A - 1) ξ + (ρ - 1) • PDE.matVecMul A ξ +
        (-1 : ℝ) • PDE.matVecMul H ξ := by
    change (ρ • A - H - 1).mulVec ξ =
      (A - 1).mulVec ξ + (ρ - 1) • A.mulVec ξ + (-1 : ℝ) • H.mulVec ξ
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    module
  rw [heq]
  have h3 := PDE.vecEuclideanNorm_add_le
    (PDE.matVecMul (A - 1) ξ + (ρ - 1) • PDE.matVecMul A ξ)
    ((-1 : ℝ) • PDE.matVecMul H ξ)
  have h4 := PDE.vecEuclideanNorm_add_le (PDE.matVecMul (A - 1) ξ)
    ((ρ - 1) • PDE.matVecMul A ξ)
  rw [PDE.vecEuclideanNorm_smul, abs_neg, abs_one, one_mul] at h3
  rw [PDE.vecEuclideanNorm_smul] at h4
  have h5 := mul_le_mul_of_nonneg_left hAξ (abs_nonneg (ρ - 1))
  have h6 := hH ξ
  have hc := K.cEff_le
  have hc0 := K.cEff_pos
  have h7 : |ρ - 1| * (K.cEff / 4) ≤ K.cEff / 4 := by
    have h8 : |ρ - 1| ≤ 1 := by linarith only [hρ, hβ, hc]
    exact mul_le_of_le_one_left (by positivity) h8
  have h9 : K.cEff / 4 + β + |ρ - 1| * (K.cEff / 4) ≤ K.cEff := by
    linarith only [h7, hβ, hc0]
  have h10 := mul_le_mul_of_nonneg_right h9 hpos.le
  linarith only [h3, h4, h5, h6, haξ, h10]

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The first bound of `t.structure`(ii): `|a_n - Id| ≤ c_eff` outside `B_{1.60}[ℋ_n]`
(Section 15). The hypothesis `hrem` is `d.bigobstacle`. -/
theorem contrast_bound (Dat : IsCoverData p kit P run a bs bad)
    (hLam1 : 1 ≤ p.Lam) (hLam : p.Lam ≤ 1 + p.K.c0)
    (hrem : ∀ n (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      removedSet p n H ⊆ ballUnion 1.51 H)
    {ω : Ω} (hω : ω ∉ bad) (n : ℕ) (U : Set (PDE.Vec d)) :
    let st := run.state n (realize a bs ω)
    ∀ᵐ x ∂volume, x ∈ U \ ballUnion 1.60 st.labels → ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul
        (gaugedCoeff (a ω) st.fields.rho st.fields.h x - 1) ξ) ≤
          p.K.cEff * PDE.vecEuclideanNorm ξ := by
  intro st
  have hsp := Dat.good_space ω hω
  have hadm := ((Dat.induction_spec n).h2 _ hsp).1
  have h3 := ((Dat.induction_spec n).h3 _ hsp).2.2.2.2
  filter_upwards [hsp.2.1, h3] with x hell hh hx ξ
  have hnot : x ∉ removedSet p n st.labels := by
    intro hr
    have h := hrem n st.labels hadm hr
    obtain ⟨β, hβ⟩ := mem_iUnion.mp h
    obtain ⟨hβH, hβx⟩ := mem_iUnion.mp hβ
    refine hx.2 (mem_iUnion₂.mpr ⟨β, hβH, ?_⟩)
    have hpos : 0 < β.radius := (hadm.1.1 β hβH).1
    change PDE.vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    exact lt_of_lt_of_le hβx (mul_le_mul_of_nonneg_right (by norm_num) hpos.le)
  have hβ : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ p.K.cEff / 2 := by
    refine mul_le_of_le_one_right (by linarith only [p.K.cEff_pos]) ?_
    have : (0 : ℝ) ≤ 2 ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
    linarith only [this]
  exact contrast_point p.K hLam hLam1 hell hβ (hh hnot) ξ

/-- The excess depends only on the coefficient on the domain. -/
theorem excessAtMost_congr {U : Set (PDE.Vec d)} {c c' : PDE.Vec d → PDE.Mat d}
    (h : EqOn c c' U) {σ x : ℝ} (hx : ExcessAtMost U c σ x) : ExcessAtMost U c' σ x := by
  obtain ⟨⟨hU, hUb, hm, ⟨M, hM⟩, μ, hμ, hμb⟩, A, hA, hAx⟩ := hx
  have hae : c =ᵐ[volume.restrict U] c' := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact h hy
  have henergy (X Y : PDE.Vec d → PDE.Vec d) : cgEnergy U c X Y = cgEnergy U c' X Y := by
    unfold cgEnergy
    refine setAverage_congr_fun hU.measurableSet (Eventually.of_forall fun y hy => ?_)
    rw [h hy]
  refine ⟨⟨hU, hUb, hm.congr hae, ⟨M, ?_⟩, μ, hμ, ?_⟩, A, ⟨hA.1, fun q r => ?_⟩, hAx⟩
  · filter_upwards [hM, hae] with y hy he ξ
    rw [← he]
    exact hy ξ
  · filter_upwards [hμb, hae] with y hy he ξ
    rw [← he]
    exact hy ξ
  · have h' := hA.2 q r
    simpa only [henergy] using h'

/-- The third bound of `t.structure`(ii): the excess on the cubes of side `r_n` off `B_*`,
from (H4)(a) (Section 15). -/
theorem excess_bound (Dat : IsCoverData p kit P run a bs bad) {D : ℝ} {m : ℕ}
    (hR : AtRadius p.S D m) {centers : Finset (PDE.Vec d)} {ω : Ω} (hω : ω ∉ bad)
    (hgood : ∀ n ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D), ∀ z ∈ points d D,
      good p kit run n z (realize a bs ω))
    (hpend : ∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m),
      x ∈ pendingMaterial
          (holes p (run.state (p.S.stage m) (realize a bs ω)).labels)
          (run.state (p.S.stage m) (realize a bs ω)).pending →
        x ∈ exceptional (p.K.tau p.α) m centers)
    (y : Fin d → ℤ)
    (hy : cube (latticePoint y) (p.S.r (p.S.stage m)) ⊆
      cube 0 (2 * (3 : ℝ) ^ m) \ exceptional (p.K.tau p.α) m centers) :
    let st := run.state (p.S.stage m) (realize a bs ω)
    ExcessAtMost (cube (latticePoint y) (p.S.r (p.S.stage m)))
      (faceModified p.K st.labels (cube (latticePoint y) (p.S.r (p.S.stage m)))
        (run.sigma (p.S.stage m)) (gaugedCoeff (a ω) st.fields.rho st.fields.h))
      (run.sigma (p.S.stage m)) ((3 : ℝ) ^ (-(p.K.tau p.α * m / 2))) := by
  intro st
  set N := p.S.stage m with hN
  set Q := cube (latticePoint y) (p.S.r N) with hQ
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hτmax : p.K.tau p.α ≤ 1 / 128 := p.K.tau_bounds.1
  have hr0 : 0 < p.S.r N := r_pos p.S N
  have hR0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hR1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hsp := Dat.good_space ω hω
  have hcenter : latticePoint y ∈ Q := fun i _ =>
    ⟨by linarith only [hr0], by linarith only [hr0]⟩
  have hpts : y ∈ points d D := by
    refine mem_points fun i _ => ?_
    have h := (hy hcenter).1 i (mem_univ _)
    have hu := hR.upper
    simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at h ⊢
    exact ⟨by linarith only [h.1, hu, hR0], by linarith only [h.2, hu, hR0]⟩
  have hNm : N ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D) :=
    Finset.mem_Icc.mpr ⟨(Nat.sub_le _ _).trans hR.from_stage, hR.to_stage⟩
  have hg := hgood N hNm y hpts
  have h4 := (Dat.induction_spec N).h4 _ hsp y hg
  have hrs : p.rShifted (N + 2 - 0) = p.S.r N := rfl
  have hsub : cube (latticePoint y) (p.rShifted (N + 2 - 0)) ⊆
      cube (latticePoint y) (4 * p.S.r N) := by
    rw [hrs]
    exact DriftLimit.cube_subset_cube _ (by linarith only [hr0])
  have hex := h4.2.1 0 (by norm_num) y hsub (Or.inl rfl)
  rw [hrs] at hex
  have heps : p.epsLadder N 0 ≤ (3 : ℝ) ^ (-(p.K.tau p.α * m / 2)) := by
    have h1 : p.epsLadder N 0 = p.S.r N ^ (-p.K.tau p.α) / 10 ^ 4 := by
      have h : p.epsLadder N 0 = 1 * (p.S.r N ^ (-p.K.tau p.α) / 10 ^ 4) := rfl
      rw [h, one_mul]
    have h2 : (3 : ℝ) ^ (-(p.K.tau p.α * m / 2)) =
        ((3 : ℝ) ^ m) ^ (-(p.K.tau p.α / 2)) := by
      rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    have h3 : p.S.r N ^ (-p.K.tau p.α) ≤ ((3 : ℝ) ^ m) ^ (-(p.K.tau p.α / 2)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR0 _) hR.pow_le_r
        (neg_nonpos.mpr hτ.le)
      rw [← Real.rpow_mul hR0.le] at h
      refine h.trans (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
      have h' := mul_le_mul_of_nonneg_left hτmax hτ.le
      linarith only [h', hτ]
    rw [h1, h2]
    refine le_trans ?_ h3
    exact div_le_self (Real.rpow_nonneg hr0.le _) (by norm_num)
  have heq : EqOn (cubeCoeff p.K (holes p st.labels) st (realize a bs ω) (run.sigma N) Q)
      (faceModified p.K st.labels Q (run.sigma N)
        (gaugedCoeff (a ω) st.fields.rho st.fields.h)) Q := by
    intro x hx
    have hxm : x ∉ pendingMaterial (holes p st.labels) st.pending := fun hm =>
      (hy hx).2 (hpend x (hy hx).1 hm)
    unfold cubeCoeff faceModified
    simp only [ite_eq_right hxm]
    rfl
  have hfinal := excessAtMost_congr heq hex
  obtain ⟨hdata, A, hA, hAx⟩ := hfinal
  exact ⟨hdata, A, hA, hAx.trans heps⟩

end IsotropicDrift.Cover

end

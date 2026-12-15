/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateStage3.Poincare
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.ZeroBoundaryCutoff
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Product
import PDEFoundation.PDE.H10GradientMean

/-!
# Stage 3: one cell of the first sum (Section 11)

For a cell `W` with weight `π_W`, `W' = x_W + (7/4) H □₀`, `2W = x_W + 2H □₀`, the pairing
`∫ π_W (𝐪 - σ p)·∇ṽ` with `𝐪 = 𝐀∇u_W` solenoidal in `2W` is, with `c = (ṽ)_{W'}`,
`π_W ∇ṽ = ∇(π_W (ṽ - c)) - (ṽ - c) ∇π_W`:

* `∫ π_W 𝐪·∇ṽ = -∫ (ṽ - c) 𝐪·∇π_W` (the first part pairs to zero with the solenoidal field);
* `∫ σ p·∇(π_W(ṽ - c)) = 0`;
* `∫ (ṽ - c) 𝐪·∇π_W = ∫ (ṽ - c) 𝐪̂·∇π_W` (Lemma `l.flattening`(ii), hypothesis `hflat`);
* `e.upd.H` with `𝐭 = (ṽ - c)∇π_W` and Poincaré's inequality on `W'` bound the rest.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

theorem stage3_normSq_comb (a s : ℝ) (g w : Vec d) :
    vecNormSq (a • g + s • w) ≤ 2 * a ^ 2 * vecNormSq g + 2 * s ^ 2 * vecNormSq w := by
  have h := vecNormSq_add_le (a • g) (s • w)
  rw [vecNormSq_smul, vecNormSq_smul] at h
  linarith only [h]

theorem stage3_normSq_le_of_coord (w : Vec d) {B : ℝ} (h : ∀ j, |w j| ≤ B) :
    vecNormSq w ≤ d * B ^ 2 := by
  rw [vecNormSq_eq_sum_sq]
  calc ∑ j, w j ^ 2 ≤ ∑ _j : Fin d, B ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = d * B ^ 2 := by simp

theorem stage3_sqrt_arith {v G κ' M : ℝ} (hv : 0 < v)
    (h1 : |M| / v ≤ κ' * Real.sqrt (v⁻¹ * G)) : |M| ≤ κ' * Real.sqrt v * Real.sqrt G := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h2 : Real.sqrt (v⁻¹ * G) = Real.sqrt G / Real.sqrt v := by
    rw [Real.sqrt_mul (inv_nonneg.mpr hv.le), Real.sqrt_inv, div_eq_inv_mul]
  rw [h2, div_le_iff₀ hv] at h1
  have h3 : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv.le).symm
  have h5 : κ' * (Real.sqrt G / Real.sqrt v) * v = κ' * Real.sqrt v * Real.sqrt G := by
    generalize Real.sqrt v = s at hs h3 ⊢
    subst h3
    field_simp
  exact h1.trans h5.le

/-- `φ (u - c) ∈ H¹₀(Q)` for `φ` smooth with compact support in `Q`. -/
theorem stage3_cutoff_h10 {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q) (u : H1Function Q)
    (c : ℝ) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ Q) :
    ∃ ψ : H10Function Q, (∀ x, ψ.toFun x = φ x * (u.toFun x - c)) ∧
      ∀ x, ψ.grad x = φ x • u.grad x + (u.toFun x - c) • classicalGradient φ x := by
  refine ⟨(u.subConst hQ c).mulContDiffHasCompactSupportToH10 hQ hφ hφc hφQ, fun x => ?_,
    fun x => ?_⟩
  · have h := congrFun (H1Function.mulContDiffHasCompactSupportToH10_toFun
      (u.subConst hQ c) hQ hφ hφc hφQ) x
    rw [h]
    simp [H1Function.subConst_apply]
  · have h := congrFun (H1Function.mulContDiffHasCompactSupportToH10_grad
      (u.subConst hQ c) hQ hφ hφc hφQ) x
    rw [h]
    simp [H1Function.subConst_apply, H1Function.grad_subConst]

/-- **One cell of the first sum** (Section 11), see the module docstring.  The conclusion is
`|∫_{2W} π_W (𝐪 - σp)·∇ṽ| ≤ κ' √|W'| (K) ‖∇ṽ‖_{L²(W')}` with
`K² = 2 d B₁² + 2 d² B₂² (2^d √d (7H/4))²`, `|∂_iπ_W| ≤ B₁`, `|∂_j∂_iπ_W| ≤ B₂`. -/
theorem stage3_cell_term {H : ℝ} (hH : 0 < H) {xW : Vec d} {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ cube xW (7 / 4 * H)) {B1 B2 : ℝ}
    (hB1 : ∀ x i, |fderiv ℝ φ x (basisVec i)| ≤ B1)
    (hB2 : ∀ x i j, |fderiv ℝ (fun z => fderiv ℝ φ z (basisVec i)) x (basisVec j)| ≤ B2)
    (ut : H1Function (cube xW (2 * H))) {q qh : Vec d → Vec d} {pp : Vec d} {σ κ' : ℝ}
    (hκ' : 0 ≤ κ') (hq2 : VecMemLp 2 (cube xW (2 * H)) q) (hqh2 : VecMemLp 2 (cube xW (2 * H)) qh)
    (hq : ∀ ψ : H10Function (cube xW (2 * H)),
      ∫ x in cube xW (2 * H), vecDot (q x) (ψ.grad x) = 0)
    (hflat : ∫ x in cube xW (2 * H), vecDot (qh x - q x)
      ((ut.toFun x - integralAverage (cube xW (7 / 4 * H)) ut.toFun) •
        classicalGradient φ x) = 0)
    (hH2 : ∀ t : Fin d → H10Function (cube xW (7 / 4 * H)),
      |∫ x in cube xW (7 / 4 * H), vecDot (qh x - σ • pp) (fun i => (t i).toFun x) /
          volume.real (cube xW (7 / 4 * H))| ≤
        κ' * Real.sqrt (⨍ x in cube xW (7 / 4 * H), ∑ i, vecNormSq ((t i).grad x))) :
    |∫ x in cube xW (2 * H), φ x * vecDot (q x - σ • pp) (ut.grad x)| ≤
      κ' * Real.sqrt (volume.real (cube xW (7 / 4 * H))) *
        Real.sqrt (2 * d * B1 ^ 2 + 2 * d ^ 2 * B2 ^ 2 *
          ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2) *
        Real.sqrt (∫ x in cube xW (7 / 4 * H), vecNormSq (ut.grad x)) := by
  classical
  have hHp : 0 < 7 / 4 * H := by positivity
  have hW2c := IsotropicDrift.Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (2 * H)
  have hW'c :=
    IsotropicDrift.Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (7 / 4 * H)
  have hW'W2 : cube xW (7 / 4 * H) ⊆ cube xW (2 * H) := stage3_cube_mono (by linarith only [hH])
  have hW2top : volume (cube xW (2 * H)) < ⊤ := hW2c.isBoundedDomain.isBounded.measure_lt_top
  set c : ℝ := integralAverage (cube xW (7 / 4 * H)) ut.toFun with hc
  obtain ⟨ψ, hψ1, hψ2⟩ := stage3_cutoff_h10 hW2c ut c hφ hφc (hφs.trans hW'W2)
  have hφi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ z (basisVec i)) := fun i =>
    (hφ.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hφic : ∀ i, HasCompactSupport (fun z => fderiv ℝ φ z (basisVec i)) := fun i =>
    hφc.fderiv_apply ℝ _
  have hφis : ∀ i, tsupport (fun z => fderiv ℝ φ z (basisVec i)) ⊆ cube xW (7 / 4 * H) :=
    fun i => (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hφs
  have hex : ∀ i, ∃ t : H10Function (cube xW (7 / 4 * H)),
      (∀ x, t.toFun x = fderiv ℝ φ x (basisVec i) * (ut.toFun x - c)) ∧
      ∀ x, t.grad x = fderiv ℝ φ x (basisVec i) • ut.grad x +
        (ut.toFun x - c) • classicalGradient (fun z => fderiv ℝ φ z (basisVec i)) x := fun i =>
    stage3_cutoff_h10 hW'c (ut.restrict hW'c.isOpen hW'W2) c (hφi i) (hφic i) (hφis i)
  choose t ht1 ht2 using hex
  have hfin2 : IsFiniteMeasure (volume.restrict (cube xW (2 * H))) :=
    hW2c.isFiniteMeasure_volumeOn
  -- the vector field `τ = (ṽ - c) ∇φ`
  set τ : Vec d → Vec d := fun x => (ut.toFun x - c) • classicalGradient φ x with hτ
  have hτi : ∀ i x, τ x i = (ut.toFun x - c) * fderiv ℝ φ x (basisVec i) := fun i x => rfl
  have hτ2 : VecMemLp 2 (cube xW (2 * H)) τ := by
    intro i
    have hg : MemLp (fun x => fderiv ℝ φ x (basisVec i)) ⊤
        (volume.restrict (cube xW (2 * H))) :=
      ((hφi i).continuous).memLp_top_of_hasCompactSupport (hφic i) _
    have hf : MemLp (fun x => ut.toFun x - c) 2 (volume.restrict (cube xW (2 * H))) :=
      ut.memL2.sub (memLp_const _)
    have : MemLp ((fun x => fderiv ℝ φ x (basisVec i)) * fun x => ut.toFun x - c) 2
        (volume.restrict (cube xW (2 * H))) := hg.mul hf
    refine this.ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, hτi]
    ring
  have hτ0 : ∀ x, x ∉ cube xW (7 / 4 * H) → τ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hφs h)
    have : fderiv ℝ φ x = 0 := by
      have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
        (fun h => hx' (tsupport_fderiv_subset ℝ h))
      exact h
    funext i
    simp [hτi, this]
  have hqs : VecMemLp 2 (cube xW (2 * H)) (fun x => q x - σ • pp) := fun i =>
    (hq2 i).sub (memLp_const (σ * pp i))
  have hqhs : VecMemLp 2 (cube xW (2 * H)) (fun x => qh x - σ • pp) := fun i =>
    (hqh2 i).sub (memLp_const (σ * pp i))
  have hψL2 : VecMemLp 2 (cube xW (2 * H)) ψ.grad := ψ.gradMemL2
  have hdot : ∀ {X Y : Vec d → Vec d}, VecMemLp 2 (cube xW (2 * H)) X →
      VecMemLp 2 (cube xW (2 * H)) Y →
      IntegrableOn (fun x => vecDot (X x) (Y x)) (cube xW (2 * H)) := fun hX hY =>
    integrableOn_vecDot_of_memVectorL2On hX hY
  -- (A) the first part pairs to zero
  have hA : ∫ x in cube xW (2 * H), vecDot (q x - σ • pp) (ψ.grad x) = 0 := by
    have h1 : ∫ x in cube xW (2 * H), vecDot (q x - σ • pp) (ψ.grad x) =
        (∫ x in cube xW (2 * H), vecDot (q x) (ψ.grad x)) -
          σ * ∫ x in cube xW (2 * H), vecDot pp (ψ.grad x) := by
      rw [← integral_const_mul, ← integral_sub (hdot hq2 hψL2)
        ((hdot (fun i => memLp_const (pp i)) hψL2).const_mul σ)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [stage3_vecDot_sub_left, stage3_vecDot_smul_left]
    have h2 : ∫ x in cube xW (2 * H), vecDot pp (ψ.grad x) = 0 := by
      simp only [vecDot]
      rw [integral_finsetSum _ (fun i _ => (((ψ.gradMemL2 i).integrable (by norm_num)).const_mul
        (pp i)))]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul]
      have := PDE.H10Function.setIntegral_grad_eq_zero hW2top ψ i
      rw [this, mul_zero]
    rw [h1, h2, hq ψ]
    ring
  -- (D) `π (𝐪 - σp)·∇ṽ = (𝐪 - σp)·∇ψ - (𝐪 - σp)·τ`
  have hpt : ∀ x, φ x * vecDot (q x - σ • pp) (ut.grad x) =
      vecDot (q x - σ • pp) (ψ.grad x) - vecDot (q x - σ • pp) (τ x) := by
    intro x
    rw [hψ2 x, stage3_vecDot_add_right, stage3_vecDot_smul_right]
    ring
  have hD : ∫ x in cube xW (2 * H), φ x * vecDot (q x - σ • pp) (ut.grad x) =
      -∫ x in cube xW (2 * H), vecDot (q x - σ • pp) (τ x) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_sub (hdot hqs hψL2) (hdot hqs hτ2), hA]
    ring
  -- (B) flattening: replace `𝐪` by `𝐪̂`
  have hB : ∫ x in cube xW (2 * H), vecDot (q x - σ • pp) (τ x) =
      ∫ x in cube xW (2 * H), vecDot (qh x - σ • pp) (τ x) := by
    have h1 : ∫ x in cube xW (2 * H), vecDot (q x - σ • pp) (τ x) =
        (∫ x in cube xW (2 * H), vecDot (qh x - σ • pp) (τ x)) -
          ∫ x in cube xW (2 * H), vecDot (qh x - q x) (τ x) := by
      have hqq : VecMemLp 2 (cube xW (2 * H)) (fun x => qh x - q x) := fun i =>
        (hqh2 i).sub (hq2 i)
      rw [← integral_sub (hdot hqhs hτ2) (hdot hqq hτ2)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [← stage3_vecDot_sub_left]
      congr 1
      funext i
      simp
    rw [h1]
    have h2 : ∫ x in cube xW (2 * H), vecDot (qh x - q x) (τ x) = 0 := hflat
    rw [h2, sub_zero]
  -- (C) the support of `τ` lies in `W'`
  have hC : ∫ x in cube xW (2 * H), vecDot (qh x - σ • pp) (τ x) =
      ∫ x in cube xW (7 / 4 * H), vecDot (qh x - σ • pp) (fun i => (t i).toFun x) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hW2c.isOpen.measurableSet hW'W2
      (fun x hx => by rw [hτ0 x hx.2, stage3_vecDot_zero_right])]
    refine setIntegral_congr_fun hW'c.isOpen.measurableSet fun x _ => ?_
    have : (fun i => (t i).toFun x) = τ x := by
      funext i
      rw [ht1 i x, hτi]
      ring
    rw [this]
  -- (E) the bound
  have hvolpos : 0 < volume.real (cube xW (7 / 4 * H)) := by
    rw [Measure.real, IsotropicDrift.Foundations.PoincareForms.volume_cube xW hHp]
    rw [ENNReal.toReal_ofReal (by positivity)]
    positivity
  set G : ℝ := ∫ x in cube xW (7 / 4 * H), ∑ i, vecNormSq ((t i).grad x) with hG
  set E : ℝ := ∫ x in cube xW (7 / 4 * H), vecNormSq (ut.grad x) with hE
  set M : ℝ := ∫ x in cube xW (7 / 4 * H), vecDot (qh x - σ • pp) (fun i => (t i).toFun x) with hM
  have hI : ∫ x in cube xW (2 * H), φ x * vecDot (q x - σ • pp) (ut.grad x) = -M := by
    rw [hD, hB, hC]
  have hmain := hH2 t
  rw [integral_div, setAverage_eq, smul_eq_mul] at hmain
  have hG0 : 0 ≤ G := integral_nonneg fun x => Finset.sum_nonneg fun i _ => vecNormSq_nonneg _
  have hM1 : |M| ≤ κ' * Real.sqrt (volume.real (cube xW (7 / 4 * H))) * Real.sqrt G := by
    refine stage3_sqrt_arith hvolpos ?_
    rw [← abs_of_pos hvolpos, ← abs_div, abs_of_pos hvolpos]
    exact hmain
  -- the energy of the test fields
  have hutg : VecMemLp 2 (cube xW (7 / 4 * H)) ut.grad := fun i =>
    (ut.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hW'W2)
  have hutf : MemLp (fun x => ut.toFun x - c) 2 (volume.restrict (cube xW (7 / 4 * H))) :=
    (ut.memL2.sub (memLp_const _)).mono_measure (Measure.restrict_mono_set volume hW'W2)
  have hpt2 : ∀ x, ∑ i, vecNormSq ((t i).grad x) ≤
      2 * d * B1 ^ 2 * vecNormSq (ut.grad x) + 2 * d ^ 2 * B2 ^ 2 * (ut.toFun x - c) ^ 2 := by
    intro x
    have hi : ∀ i, vecNormSq ((t i).grad x) ≤
        2 * B1 ^ 2 * vecNormSq (ut.grad x) + 2 * (d * B2 ^ 2) * (ut.toFun x - c) ^ 2 := by
      intro i
      rw [ht2 i x]
      refine (stage3_normSq_comb _ _ _ _).trans ?_
      have h1 : (fderiv ℝ φ x (basisVec i)) ^ 2 ≤ B1 ^ 2 := by
        rw [← sq_abs (fderiv ℝ φ x (basisVec i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB1 x i) 2
      have h2 : vecNormSq (classicalGradient (fun z => fderiv ℝ φ z (basisVec i)) x) ≤
          d * B2 ^ 2 := stage3_normSq_le_of_coord _ fun j => hB2 x i j
      have h3 := vecNormSq_nonneg (ut.grad x)
      have h4 := sq_nonneg (ut.toFun x - c)
      nlinarith only [h1, h2, h3, h4]
    calc ∑ i, vecNormSq ((t i).grad x)
        ≤ ∑ _i : Fin d, (2 * B1 ^ 2 * vecNormSq (ut.grad x) +
          2 * (d * B2 ^ 2) * (ut.toFun x - c) ^ 2) := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hint1 : IntegrableOn (fun x => ∑ i, vecNormSq ((t i).grad x)) (cube xW (7 / 4 * H)) :=
    integrable_finsetSum _ fun i _ => stage3_integrableOn_vecNormSq (t i).gradMemL2
  have hint2 : IntegrableOn (fun x => vecNormSq (ut.grad x)) (cube xW (7 / 4 * H)) :=
    stage3_integrableOn_vecNormSq hutg
  have hint3 : IntegrableOn (fun x => (ut.toFun x - c) ^ 2) (cube xW (7 / 4 * H)) :=
    hutf.integrable_sq
  have hPo := stage3_poincare_cube_sq xW hHp (ut.restrict hW'c.isOpen hW'W2)
  have hG1 : G ≤ (2 * d * B1 ^ 2 + 2 * d ^ 2 * B2 ^ 2 *
      ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2) * E := by
    have h1 : G ≤ ∫ x in cube xW (7 / 4 * H),
        (2 * d * B1 ^ 2 * vecNormSq (ut.grad x) + 2 * d ^ 2 * B2 ^ 2 * (ut.toFun x - c) ^ 2) :=
      integral_mono hint1 ((hint2.const_mul _).add (hint3.const_mul _)) hpt2
    rw [integral_add (hint2.const_mul _) (hint3.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    have h2 : ∫ x in cube xW (7 / 4 * H), (ut.toFun x - c) ^ 2 ≤
        ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2 * E := hPo
    have h3 : 0 ≤ 2 * (d : ℝ) ^ 2 * B2 ^ 2 := by positivity
    nlinarith only [h1, h2, h3]
  have hE0 : 0 ≤ E := integral_nonneg fun x => vecNormSq_nonneg _
  have hK0 : 0 ≤ 2 * (d : ℝ) * B1 ^ 2 + 2 * d ^ 2 * B2 ^ 2 *
      ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2 := by positivity
  rw [hI, abs_neg]
  refine hM1.trans ?_
  have : Real.sqrt G ≤ Real.sqrt (2 * d * B1 ^ 2 + 2 * d ^ 2 * B2 ^ 2 *
      ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2) * Real.sqrt E := by
    rw [← Real.sqrt_mul hK0]
    exact Real.sqrt_le_sqrt hG1
  have hk := mul_nonneg hκ' (Real.sqrt_nonneg (volume.real (cube xW (7 / 4 * H))))
  calc κ' * Real.sqrt (volume.real (cube xW (7 / 4 * H))) * Real.sqrt G
      ≤ κ' * Real.sqrt (volume.real (cube xW (7 / 4 * H))) *
        (Real.sqrt (2 * d * B1 ^ 2 + 2 * d ^ 2 * B2 ^ 2 *
          ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2) * Real.sqrt E) :=
        mul_le_mul_of_nonneg_left this hk
    _ = _ := by ring

end IsotropicDrift.UpdateStage3

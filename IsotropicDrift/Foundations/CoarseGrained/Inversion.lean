/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import Mathlib.LinearAlgebra.Matrix.PosDef
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.WeakDerivative

/-!
# The inversion inequality

The paper, Lemma `l.cg`(a),(c) for a deterministic field: on a nonempty
bounded open set every admissible pair satisfies `⨍ X₁ · X₂' = p · q'`, hence with
`R(p,q) = (q,p)`
`|P · R P'| ≤ (P · A P)^{1/2} (P' · A P')^{1/2}`, so `A` is positive definite and
`R A⁻¹ R ≤ A`.
-/

public section

open MeasureTheory Matrix Filter

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

/-- The gradient of an `H¹₀(U)` function has vanishing integral. -/
theorem setIntegral_grad_h10_eq_zero (hUb : Bornology.IsBounded U)
    (φ : PDE.H10Function U) (i : Fin d) : ∫ x in U, φ.toH1Function.grad x i = 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  set D : ℕ → PDE.Vec d → ℝ := fun n x => fderiv ℝ (φ.approx n) x (PDE.basisVec i) with hD
  have hDmem : ∀ n, MemLp (D n) 2 (volume.restrict U) := fun n =>
    ((((φ.approx_smooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        ((φ.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict U
  have hzero : ∀ n, ∫ x in U, (1 : ℝ) * D n x = 0 := by
    intro n
    have h := PDE.HasWeakPartialDerivOn.of_contDiff (U := U) (i := i)
      (f := fun _ => (1 : ℝ)) contDiff_const (φ.approx n) (φ.approx_smooth n)
      (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)
    simpa [hD] using h
  have hlim := PDE.tendsto_setIntegral_mul_of_tendsto_eLpNorm (U := U)
    (g := fun _ => (1 : ℝ)) (h := D) (hlim := fun x => φ.toH1Function.grad x i)
    (memLp_const 1) hDmem (φ.toH1Function.gradMemL2 i) (φ.tendsto_approx_grad i)
  simp only [hzero] at hlim
  have h := tendsto_nhds_unique hlim tendsto_const_nhds
  simpa using h

/-- A solenoidal field with vanishing normal trace has vanishing integral. -/
theorem setIntegral_solenoidal_eq_zero (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero U g) (i : Fin d) :
    ∫ x in U, g x i = 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  set f : PDE.Vec d → ℝ := fun x => x i with hf
  have hsmooth : ContDiff ℝ 1 f := contDiff_apply ℝ ℝ i
  have hgrad : ∀ x j, fderiv ℝ f x (PDE.basisVec j) = if i = j then 1 else 0 := by
    intro x j
    have h : HasFDerivAt f
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
    rw [h.fderiv]
    simp [PDE.basisVec_apply]
  obtain ⟨R, hR⟩ := hUb.exists_norm_le
  have hfmem : MemLp f 2 (volume.restrict U) := by
    refine MemLp.of_bound hsmooth.continuous.aestronglyMeasurable R ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (norm_le_pi_norm x i).trans (hR x hx)
  set ψ : PDE.H1Function U :=
    { toFun := f
      grad := fun _ => Pi.single i 1
      memL2 := hfmem
      gradMemL2 := fun j => memLp_const _
      hasWeakGradient := fun j => by
        have h := PDE.HasWeakPartialDerivOn.of_contDiff (U := U) (i := j) hsmooth
        have heq : (fun x => fderiv ℝ f x (PDE.basisVec j)) =
            fun _ : PDE.Vec d => (Pi.single i (1 : ℝ) : PDE.Vec d) j := by
          funext x
          rw [hgrad, Pi.single_apply]
          simp only [eq_comm]
        rwa [heq] at h } with hψ
  have h := hg.2 ψ
  have heq : ∀ x, PDE.vecDot (g x) (ψ.grad x) = g x i := by
    intro x
    change g x ⬝ᵥ Pi.single i 1 = g x i
    rw [dotProduct_single_one]
  simpa only [heq] using h

/-- `⨍ X₁ · X₂' = p · q'` for admissible fields (`l.cg`(a)). -/
theorem setIntegral_vecDot_admissible (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (φ : PDE.H10Function U) {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero U g)
    (p q : PDE.Vec d) :
    ∫ x in U, PDE.vecDot (p + φ.toH1Function.grad x) (q + g x) =
      volume.real U * PDE.vecDot p q := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hφ : ∀ i, Integrable (fun x => φ.toH1Function.grad x i) (volume.restrict U) :=
    fun i => (φ.toH1Function.gradMemL2 i).integrable one_le_two
  have hgi : ∀ i, Integrable (fun x => g x i) (volume.restrict U) :=
    fun i => (hg.1 i).integrable one_le_two
  have hprod : ∀ i, Integrable (fun x => φ.toH1Function.grad x i * g x i)
      (volume.restrict U) := fun i =>
    (φ.toH1Function.gradMemL2 i).integrable_mul (hg.1 i)
  have hcross : Integrable (fun x => PDE.vecDot (g x) (φ.toH1Function.grad x))
      (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => (hg.1 i).integrable_mul (φ.toH1Function.gradMemL2 i)
  have hexp : ∀ x, PDE.vecDot (p + φ.toH1Function.grad x) (q + g x) =
      PDE.vecDot p q +
        (∑ i, (p i * g x i + q i * φ.toH1Function.grad x i)) +
        PDE.vecDot (g x) (φ.toH1Function.grad x) := by
    intro x
    simp only [PDE.vecDot, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmid : ∀ i, Integrable (fun x => p i * g x i + q i * φ.toH1Function.grad x i)
      (volume.restrict U) := fun i => ((hgi i).const_mul _).add ((hφ i).const_mul _)
  have hmidsum : Integrable
      (fun x => ∑ i, (p i * g x i + q i * φ.toH1Function.grad x i)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => hmid i
  have hfirst : Integrable (fun x => PDE.vecDot p q +
      ∑ i, (p i * g x i + q i * φ.toH1Function.grad x i)) (volume.restrict U) :=
    (integrable_const _).add hmidsum
  have hmidzero : ∫ x in U, ∑ i, (p i * g x i + q i * φ.toH1Function.grad x i) = 0 := by
    rw [integral_finsetSum _ fun i _ => hmid i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add ((hgi i).const_mul _) ((hφ i).const_mul _), integral_const_mul,
      integral_const_mul, setIntegral_solenoidal_eq_zero hU hUb hg i,
      setIntegral_grad_h10_eq_zero hUb φ i, mul_zero, mul_zero, add_zero]
  simp only [hexp]
  rw [integral_add hfirst hcross, integral_add (integrable_const _) hmidsum, hmidzero,
    hg.2 φ.toH1Function, setIntegral_const, smul_eq_mul, add_zero, add_zero]

private theorem two_mul_abs_le_blockMatrix {m : PDE.Mat d} {ν : ℝ} (hν : 0 < ν)
    (hell : ∀ ξ : PDE.Vec d,
      ν * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart m) ξ))
    (a b : PDE.Vec d) :
    2 * |a ⬝ᵥ b| ≤ Sum.elim a b ⬝ᵥ (blockMatrix m *ᵥ Sum.elim a b) := by
  have hs := isUnit_det_symmPart hν hell
  rw [dotProduct_blockMatrix_mulVec]
  set s := PDE.symmPart m with hsdef
  set k := PDE.skewPart m with hkdef
  set w := s⁻¹ *ᵥ (b - k *ᵥ a) with hw
  have hsw : s *ᵥ w = b - k *ᵥ a := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
  have hskew : a ⬝ᵥ (k *ᵥ a) = 0 := by
    have hkt : kᵀ = -k := PDE.matTranspose_skewPart m
    have h : a ⬝ᵥ (kᵀ *ᵥ a) = a ⬝ᵥ (k *ᵥ a) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hkt, neg_mulVec, dotProduct_neg] at h
    linarith only [h]
  have hb : b = s *ᵥ w + k *ᵥ a := by rw [hsw]; abel
  have hab : a ⬝ᵥ b = a ⬝ᵥ (s *ᵥ w) := by
    conv_lhs => rw [hb]
    rw [dotProduct_add, hskew, add_zero]
  have hsym : w ⬝ᵥ (s *ᵥ a) = a ⬝ᵥ (s *ᵥ w) := by
    have hst : sᵀ = s := (isSymm_symmPart m).eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hst, dotProduct_comm]
  have hpos : ∀ v : PDE.Vec d, 0 ≤ v ⬝ᵥ (s *ᵥ v) := fun v =>
    le_trans (mul_nonneg hν.le (PDE.vecNormSq_nonneg v)) (hell v)
  have hm := hpos (a - w)
  have hp := hpos (a + w)
  simp only [mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct, dotProduct_sub,
    dotProduct_add] at hm hp
  rw [← hsw, hab]
  have habs : |a ⬝ᵥ (s *ᵥ w)| ≤ (a ⬝ᵥ (s *ᵥ a) + w ⬝ᵥ (s *ᵥ w)) / 2 :=
    abs_le.2 ⟨by linarith only [hp, hsym], by linarith only [hm, hsym]⟩
  linarith only [habs]

private theorem abs_cross_le_blockMatrix {m : PDE.Mat d} {ν : ℝ} (hν : 0 < ν)
    (hell : ∀ ξ : PDE.Vec d,
      ν * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart m) ξ))
    (a b a' b' : PDE.Vec d) :
    |a ⬝ᵥ b' + a' ⬝ᵥ b| ≤
      (Sum.elim a b ⬝ᵥ (blockMatrix m *ᵥ Sum.elim a b) +
        Sum.elim a' b' ⬝ᵥ (blockMatrix m *ᵥ Sum.elim a' b')) / 2 := by
  have h1 := two_mul_abs_le_blockMatrix hν hell (a + a') (b + b')
  have h2 := two_mul_abs_le_blockMatrix hν hell (a - a') (b - b')
  have hadd : Sum.elim (a + a') (b + b') = Sum.elim a b + Sum.elim a' b' := by
    funext α
    cases α <;> rfl
  have hsub : Sum.elim (a - a') (b - b') = Sum.elim a b - Sum.elim a' b' := by
    funext α
    cases α <;> rfl
  rw [hadd] at h1
  rw [hsub] at h2
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub] at h1 h2
  have e1 := le_abs_self (a ⬝ᵥ b + a' ⬝ᵥ b + (a ⬝ᵥ b' + a' ⬝ᵥ b'))
  have e2 := neg_le_abs (a ⬝ᵥ b + a' ⬝ᵥ b + (a ⬝ᵥ b' + a' ⬝ᵥ b'))
  have e3 := le_abs_self (a ⬝ᵥ b - a' ⬝ᵥ b - (a ⬝ᵥ b' - a' ⬝ᵥ b'))
  have e4 := neg_le_abs (a ⬝ᵥ b - a' ⬝ᵥ b - (a ⬝ᵥ b' - a' ⬝ᵥ b'))
  exact abs_le.2 ⟨by linarith only [h1, h2, e2, e3], by linarith only [h1, h2, e1, e4]⟩

private theorem abs_le_sqrt_mul_sqrt_of_forall {x α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, 0 < t → |x| ≤ (t * α + β / t) / 2) : |x| ≤ √α * √β := by
  have degenerate : ∀ γ : ℝ, 0 ≤ γ → (∀ t : ℝ, 0 < t → |x| ≤ γ / t / 2) → x = 0 := by
    intro γ hγ hx
    by_contra hne
    have hx0 : 0 < |x| := abs_pos.2 hne
    have h1 := hx ((γ + 1) / |x|) (by positivity)
    rw [div_div_eq_mul_div, div_div, le_div_iff₀ (by positivity)] at h1
    have : 0 < |x| * (γ + 2) := mul_pos hx0 (by linarith only [hγ])
    nlinarith only [h1, this]
  rcases hα.eq_or_lt with hα0 | hα0
  · have : x = 0 := degenerate β hβ fun t ht => by
      simpa [← hα0] using h t ht
    rw [this, abs_zero]; positivity
  rcases hβ.eq_or_lt with hβ0 | hβ0
  · have : x = 0 := degenerate α hα fun t ht => by
      have h' := h t⁻¹ (inv_pos.2 ht)
      rwa [← hβ0, zero_div, add_zero, inv_mul_eq_div] at h'
    rw [this, abs_zero]; positivity
  have ha := Real.sqrt_pos.2 hα0
  have hb := Real.sqrt_pos.2 hβ0
  refine (h (√β / √α) (div_pos hb ha)).trans (le_of_eq ?_)
  have e1 : √β / √α * α = √α * √β := by
    rw [div_mul_eq_mul_div, div_eq_iff ha.ne', mul_right_comm, Real.mul_self_sqrt hα,
      mul_comm]
  have e2 : β / (√β / √α) = √α * √β := by
    rw [div_div_eq_mul_div, div_eq_iff hb.ne', mul_assoc, Real.mul_self_sqrt hβ, mul_comm]
  rw [e1, e2]
  ring

section Inversion

variable {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}

/-- The quadratic form of a coarse-grained matrix is nonnegative. -/
theorem coarseGrained_quadratic_nonneg (h : EllipticOn U c μ M)
    (hA : IsCoarseGrained U c A) (P : Fin d ⊕ Fin d → ℝ) : 0 ≤ P ⬝ᵥ (A *ᵥ P) := by
  obtain ⟨φ, g, hg, he⟩ := (hA.2 (P ∘ Sum.inl) (P ∘ Sum.inr)).1
  rw [Sum.elim_comp_inl_inr] at he
  have h0 : (0 : ℝ) ≤ (1 / 2) * (P ⬝ᵥ (A *ᵥ P)) := by
    rw [he, setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [h.elliptic] with x hx
    have hs := isUnit_det_symmPart h.pos hx
    refine mul_nonneg (by norm_num) ?_
    rw [dotProduct_blockMatrix_mulVec]
    set w := (PDE.symmPart (c x))⁻¹ *ᵥ
      (P ∘ Sum.inr + g x - PDE.skewPart (c x) *ᵥ (P ∘ Sum.inl + φ.toH1Function.grad x))
      with hw
    have hsw : PDE.symmPart (c x) *ᵥ w =
        P ∘ Sum.inr + g x - PDE.skewPart (c x) *ᵥ (P ∘ Sum.inl + φ.toH1Function.grad x) := by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]
    rw [← hsw]
    exact add_nonneg (le_trans (mul_nonneg h.pos.le (PDE.vecNormSq_nonneg _)) (hx _))
      (le_trans (mul_nonneg h.pos.le (PDE.vecNormSq_nonneg _)) (hx w))
  linarith only [h0]

private theorem abs_pairing_le_halves (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A)
    (p q p' q' : PDE.Vec d) :
    |p ⬝ᵥ q' + p' ⬝ᵥ q| ≤
      (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q) +
        Sum.elim p' q' ⬝ᵥ (A *ᵥ Sum.elim p' q')) / 2 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  obtain ⟨φ, g, hg, he⟩ := (hA.2 p q).1
  obtain ⟨φ', g', hg', he'⟩ := (hA.2 p' q').1
  set a : PDE.Vec d → PDE.Vec d := fun x => p + φ.toH1Function.grad x with ha
  set b : PDE.Vec d → PDE.Vec d := fun x => q + g x with hb
  set a' : PDE.Vec d → PDE.Vec d := fun x => p' + φ'.toH1Function.grad x with ha'
  set b' : PDE.Vec d → PDE.Vec d := fun x => q' + g' x with hb'
  have hmem : ∀ (r s : PDE.Vec d) (ψ : PDE.H10Function U) (k : PDE.Vec d → PDE.Vec d),
      IsSolenoidalZero U k → ∀ α, MemLp (fun x =>
        Sum.elim (r + ψ.toH1Function.grad x) (s + k x) α) 2 (volume.restrict U) := by
    intro r s ψ k hk α
    cases α with
    | inl i => exact (memLp_const (r i)).add (ψ.toH1Function.gradMemL2 i)
    | inr i => exact (memLp_const (s i)).add (hk.1 i)
  set Q : PDE.Vec d → ℝ := fun x =>
    Sum.elim (a x) (b x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (a x) (b x)) with hQ
  set Q' : PDE.Vec d → ℝ := fun x =>
    Sum.elim (a' x) (b' x) ⬝ᵥ (blockMatrix (c x) *ᵥ Sum.elim (a' x) (b' x)) with hQ'
  have hQi : Integrable Q (volume.restrict U) :=
    h.integrable_pairing (hmem p q φ g hg) (hmem p q φ g hg)
  have hQi' : Integrable Q' (volume.restrict U) :=
    h.integrable_pairing (hmem p' q' φ' g' hg') (hmem p' q' φ' g' hg')
  have hval : ∀ (F : PDE.Vec d → ℝ) (e : ℝ),
      (1 / 2) * e = ⨍ x in U, (1 / 2) * F x → ∫ x in U, F x = volume.real U * e := by
    intro F e hFe
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at hFe
    field_simp at hFe
    linarith only [hFe]
  have hI := hval Q _ he
  have hI' := hval Q' _ he'
  have hcross : ∀ (r s : PDE.Vec d → PDE.Vec d),
      (∀ i, MemLp (fun x => r x i) 2 (volume.restrict U)) →
      (∀ i, MemLp (fun x => s x i) 2 (volume.restrict U)) →
      Integrable (fun x => r x ⬝ᵥ s x) (volume.restrict U) := fun r s hr hs =>
    integrable_finsetSum _ fun i _ => (hr i).integrable_mul (hs i)
  have c1 := hcross a b' (fun i => hmem p q φ g hg (Sum.inl i))
    (fun i => hmem p' q' φ' g' hg' (Sum.inr i))
  have c2 := hcross a' b (fun i => hmem p' q' φ' g' hg' (Sum.inl i))
    (fun i => hmem p q φ g hg (Sum.inr i))
  have hint : ∫ x in U, (a x ⬝ᵥ b' x + a' x ⬝ᵥ b x) =
      volume.real U * (p ⬝ᵥ q' + p' ⬝ᵥ q) := by
    rw [integral_add c1 c2, mul_add]
    exact congrArg₂ (· + ·) (setIntegral_vecDot_admissible hU hUb φ hg' p q')
      (setIntegral_vecDot_admissible hU hUb φ' hg p' q)
  have hle : |∫ x in U, (a x ⬝ᵥ b' x + a' x ⬝ᵥ b x)| ≤ ∫ x in U, (Q x + Q' x) / 2 := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hQi.add hQi').div_const 2) ?_
    filter_upwards [h.elliptic] with x hx
    exact abs_cross_le_blockMatrix h.pos hx (a x) (b x) (a' x) (b' x)
  rw [integral_div, integral_add hQi hQi', hI, hI', hint, abs_mul,
    abs_of_pos hV, ← mul_add, mul_div_assoc] at hle
  exact le_of_mul_le_mul_left hle hV

/-- **Inversion inequality** (`l.cg`(c)):
`|P · R P'| ≤ (P · A P)^{1/2} (P' · A P')^{1/2}`, where `R` swaps the two blocks. -/
theorem coarseGrained_abs_pairing_swap_le (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A)
    (P P' : Fin d ⊕ Fin d → ℝ) :
    |P ⬝ᵥ (P' ∘ Sum.swap)| ≤ √(P ⬝ᵥ (A *ᵥ P)) * √(P' ⬝ᵥ (A *ᵥ P')) := by
  refine abs_le_sqrt_mul_sqrt_of_forall (coarseGrained_quadratic_nonneg h hA P)
    (coarseGrained_quadratic_nonneg h hA P') fun t ht => ?_
  set r : ℝ := √t with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ht
  have hrr : r * r = t := Real.mul_self_sqrt ht.le
  have key := abs_pairing_le_halves hU hUb hne h hA
    ((r • P) ∘ Sum.inl) ((r • P) ∘ Sum.inr) ((r⁻¹ • P') ∘ Sum.inl) ((r⁻¹ • P') ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr] at key
  have hlhs : ((r • P) ∘ Sum.inl) ⬝ᵥ ((r⁻¹ • P') ∘ Sum.inr) +
      ((r⁻¹ • P') ∘ Sum.inl) ⬝ᵥ ((r • P) ∘ Sum.inr) = P ⬝ᵥ (P' ∘ Sum.swap) := by
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, Sum.swap_inl, Sum.swap_inr]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> field_simp
  have hq : ∀ (s : ℝ) (R : Fin d ⊕ Fin d → ℝ),
      (s • R) ⬝ᵥ (A *ᵥ (s • R)) = s * s * (R ⬝ᵥ (A *ᵥ R)) := by
    intro s R
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlhs, hq, hq, ← mul_inv, hrr, inv_mul_eq_div] at key
  exact key

/-- A coarse-grained matrix of an elliptic field on a nonempty domain is positive
definite. -/
theorem coarseGrained_posDef (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 hA.1)
    fun P hP => ?_
  rw [star_trivial]
  refine lt_of_le_of_ne (coarseGrained_quadratic_nonneg h hA P) fun h0 => hP ?_
  have hle := coarseGrained_abs_pairing_swap_le hU hUb hne h hA P (P ∘ Sum.swap)
  have hsw : (P ∘ Sum.swap) ∘ Sum.swap = P := by
    funext α
    cases α <;> rfl
  rw [hsw, ← h0, Real.sqrt_zero, zero_mul] at hle
  exact dotProduct_self_eq_zero.1 (abs_nonpos_iff.1 hle)

/-- `R A⁻¹ R ≤ A` in quadratic-form sense (`l.cg`(c)). -/
theorem coarseGrained_swap_inv_quadratic_le (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M) (hA : IsCoarseGrained U c A)
    (P : Fin d ⊕ Fin d → ℝ) :
    (P ∘ Sum.swap) ⬝ᵥ (A⁻¹ *ᵥ (P ∘ Sum.swap)) ≤ P ⬝ᵥ (A *ᵥ P) := by
  have hdet : IsUnit A.det :=
    (isUnit_iff_isUnit_det A).1 (coarseGrained_posDef hU hUb hne h hA).isUnit
  set P' : Fin d ⊕ Fin d → ℝ := A⁻¹ *ᵥ (P ∘ Sum.swap) with hP'
  have hAP' : A *ᵥ P' = P ∘ Sum.swap := by
    rw [hP', mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hsw : P ⬝ᵥ (P' ∘ Sum.swap) = (P ∘ Sum.swap) ⬝ᵥ P' := by
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.swap_inl,
      Sum.swap_inr]
    exact add_comm _ _
  have hquad : P' ⬝ᵥ (A *ᵥ P') = (P ∘ Sum.swap) ⬝ᵥ P' := by
    rw [hAP', dotProduct_comm]
  have hy0 : 0 ≤ (P ∘ Sum.swap) ⬝ᵥ P' := by
    rw [← hquad]; exact coarseGrained_quadratic_nonneg h hA P'
  have hx0 := coarseGrained_quadratic_nonneg h hA P
  have hle := coarseGrained_abs_pairing_swap_le hU hUb hne h hA P P'
  rw [hsw, hquad, abs_of_nonneg hy0] at hle
  set y : ℝ := (P ∘ Sum.swap) ⬝ᵥ P' with hy
  rcases hy0.eq_or_lt with h0 | h0
  · rw [← h0]; exact hx0
  have hsy := Real.sqrt_pos.2 h0
  have h1 : √y ≤ √(P ⬝ᵥ (A *ᵥ P)) := by
    refine le_of_mul_le_mul_right ?_ hsy
    rwa [Real.mul_self_sqrt hy0]
  exact (Real.sqrt_le_sqrt_iff hx0).1 h1

end Inversion

end IsotropicDrift.Foundations

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Comparison
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import PDEFoundation.Sobolev.H1.Smooth
import Homogenization.Book.Ch02.Theorems.DoubledMu
import Homogenization.Book.Ch02.Theorems.DoubledResponse

/-!
# The minimizer is a pair of potentials

The paper, Lemma `l.cg`(a), Section 6: on a nonempty bounded open convex
set the minimizer `X = (p + ∇φ, q + g)` of `e.cg.def` is `X₁ = ∇u + ∇v`, `X₂ = c∇u - cᵗ∇v`
with `u, v ∈ H¹(U)` solving `∇·c∇u = 0 = ∇·cᵗ∇v` (tested with every `H¹₀(U)` function).
The proof goes through the `CoarseGraining` library (`Book.Ch02`), whose doubled-response
theory is bridged to `IsCoarseGrained` in `Comparison.lean`.
-/

public section

open MeasureTheory Matrix
open Homogenization.Book.Ch02

namespace IsotropicDrift.Foundations

variable {d : ℕ}

private def toLibH1' {U : Set (PDE.Vec d)} (u : PDE.H1Function U) : Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

private def ofLibH1' {U : Set (PDE.Vec d)} (u : Homogenization.H1Function U) : PDE.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

private def toLibH10' {U : Set (PDE.Vec d)} (u : PDE.H10Function U) :
    Homogenization.H10Function U where
  toH1Function := toLibH1' u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

private def ofLibH10' {U : Set (PDE.Vec d)} (u : Homogenization.H10Function U) :
    PDE.H10Function U where
  toH1Function := ofLibH1' u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

/-- The linear function `x ↦ p · x` on a bounded open convex set is an `H¹` function with
gradient `p`. -/
theorem exists_h1_linear {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (p : PDE.Vec d) :
    ∃ ℓ : PDE.H1Function U, ℓ.grad = fun _ => p := by
  have hbd : PDE.IsBoundedDomain U := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hUb
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx i => ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ C := hC x hx
      _ ≤ max C 1 := le_max_left _ _
  set f : PDE.Vec d → ℝ := fun x => ∑ i, p i * x i with hf
  have hf1 : ContDiff ℝ 1 f := by
    simp only [hf]
    fun_prop
  have hD : PDE.IsOpenBoundedConvexDomain U := ⟨hU, hbd, hconv⟩
  refine ⟨PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain hD hf1, ?_⟩
  rw [PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad]
  funext x i
  have hd : HasFDerivAt f (∑ j, p j • (ContinuousLinearMap.proj j : PDE.Vec d →L[ℝ] ℝ)) x := by
    simp only [hf]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (hasFDerivAt_apply j x).const_mul (p j)
  simp [PDE.classicalGradient, hd.fderiv, PDE.basisVec, Pi.single_apply]

private theorem blockEnergyDensityAt_eq' {U : Domain d} (a : CoeffOn U) (x y z : PDE.Vec d) :
    blockEnergyDensityAt a (y, z) x =
      (1 / 2 : ℝ) *
        (Sum.elim y z ⬝ᵥ (blockMatrix (a.toCoeffField x) *ᵥ Sum.elim y z)) := by
  have h : Homogenization.toFullBlockVec (y, z) = Sum.elim y z := by
    funext α
    cases α <;> rfl
  unfold blockEnergyDensityAt
  rw [← Homogenization.dotProduct_toFullBlockVec,
    Homogenization.toFullBlockVec_blockMatVecMul, toFullBlockMat_blockMatrixField, h]

private theorem doubledMuValue_admissible {U : Domain d} (a : CoeffOn U) (p q : PDE.Vec d)
    (φ : PDE.H10Function U.carrier) (g : PDE.Vec d → PDE.Vec d) :
    doubledMuValue U a
      { potential := fun x => p + φ.toH1Function.grad x, flux := fun x => q + g x } =
      ⨍ x in U.carrier, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (a.toCoeffField x) *ᵥ
            Sum.elim (p + φ.toH1Function.grad x) (q + g x))) := by
  rw [setAverage_eq, smul_eq_mul]
  change (volume.real U.carrier)⁻¹ * ∫ x in U.carrier, blockEnergyDensityAt a _ x = _
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact blockEnergyDensityAt_eq' a x _ _

private theorem isDoubledMuAdmissible_of {U : Domain d} (p q : PDE.Vec d)
    (φ : PDE.H10Function U.carrier) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U.carrier g) :
    IsDoubledMuAdmissible U (p, q)
      ({ potential := fun x => p + φ.toH1Function.grad x, flux := fun x => q + g x } :
        DoubledField d) := by
  refine ⟨?_, ?_⟩
  · have hsub : (fun x => p + φ.toH1Function.grad x - p) = φ.toH1Function.grad := by
      funext x
      simp
    change Homogenization.Book.Ch01.PotentialZeroTraceFieldOn U.carrier
      (fun x => p + φ.toH1Function.grad x - p)
    rw [hsub]
    exact ⟨MemLp.of_eval fun i => φ.toH1Function.gradMemL2 i, toLibH10' φ,
      Filter.EventuallyEq.rfl⟩
  · have hsub : (fun x => q + g x - q) = g := by
      funext x
      simp
    change Homogenization.Book.Ch01.SolenoidalZeroNormalTraceFieldOn U.carrier
      (fun x => q + g x - q)
    rw [hsub]
    exact ⟨MemLp.of_eval hg.1, fun ψ => hg.2 (ofLibH1' ψ)⟩

private theorem isDoubledMuMinimizer_of {U : Domain d} (a : CoeffOn U) (p q : PDE.Vec d)
    (φ : PDE.H10Function U.carrier) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U.carrier g)
    (hmin : ∀ e ∈ cgEnergies U.carrier a.toCoeffField p q,
      (⨍ x in U.carrier, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (a.toCoeffField x) *ᵥ
            Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    IsDoubledMuMinimizer U a (p, q)
      ({ potential := fun x => p + φ.toH1Function.grad x, flux := fun x => q + g x } :
        DoubledField d) := by
  refine ⟨isDoubledMuAdmissible_of p q φ hg, fun Y hY => ?_⟩
  rw [doubledMuValue_admissible]
  refine hmin _ ?_
  rw [cgEnergies_eq_doubledMuValueSet]
  exact ⟨Y, hY, rfl⟩

/-- **Library form of `l.cg`(a).**  A minimizing admissible pair is a pair of solutions. -/
theorem exists_solutions_of_isLeast {U : Domain d} (a : CoeffOn U) (p q : PDE.Vec d)
    (φ : PDE.H10Function U.carrier) {g : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U.carrier g)
    (hmin : ∀ e ∈ cgEnergies U.carrier a.toCoeffField p q,
      (⨍ x in U.carrier, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (a.toCoeffField x) *ᵥ
            Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    ∃ (v : Solution U a) (vStar : Solution U a.transpose),
      (∀ᵐ x ∂volume.restrict U.carrier,
        p + φ.toH1Function.grad x = v.toH1.grad x + vStar.toH1.grad x) ∧
      (∀ᵐ x ∂volume.restrict U.carrier,
        q + g x = PDE.matVecMul (a.toCoeffField x) (v.toH1.grad x) -
          PDE.matVecMul (a.transpose.toCoeffField x) (vStar.toH1.grad x)) := by
  set X : DoubledField d :=
    { potential := fun x => p + φ.toH1Function.grad x, flux := fun x => q + g x } with hXdef
  have hUb : Bornology.IsBounded U.carrier := U.isDomain.2.1.isBounded
  have : IsFiniteMeasure (volume.restrict U.carrier) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hX : IsDoubledMuMinimizer U a (p, q) X := isDoubledMuMinimizer_of a p q φ hg hmin
  have hvar := (doubledMuTheory U a).minimizer_first_variation (p, q) X hX
  have hU : IsOpen U.carrier := U.isDomain.1
  have hconv : Convex ℝ U.carrier := U.isDomain.2.2
  obtain ⟨ℓ, hℓ⟩ := exists_h1_linear hU hUb hconv p
  have hamb : IsDoubledAmbientField U X := by
    refine ⟨⟨?_, toLibH1' (ℓ + φ.toH1Function), ?_⟩, ⟨?_, ?_⟩⟩
    · exact MemLp.of_eval fun i => (memLp_const (p i)).add (φ.toH1Function.gradMemL2 i)
    · refine Filter.Eventually.of_forall fun x => ?_
      change p + φ.toH1Function.grad x = (ℓ + φ.toH1Function).grad x
      rw [PDE.H1Function.add_grad]
      show p + φ.toH1Function.grad x = ℓ.grad x + φ.toH1Function.grad x
      rw [hℓ]
    · exact MemLp.of_eval fun i => (memLp_const (q i)).add (hg.1 i)
    · intro ψ
      set ψ' : PDE.H10Function U.carrier := ofLibH10' ψ with hψ'
      have hgrad : ∀ i, Integrable (fun x => ψ'.toH1Function.grad x i) (volume.restrict U.carrier) :=
        fun i => (ψ'.toH1Function.gradMemL2 i).integrable one_le_two
      have h1 : ∫ x in U.carrier, PDE.vecDot q (ψ'.toH1Function.grad x) = 0 := by
        unfold PDE.vecDot
        rw [integral_finsetSum _ fun i _ => (hgrad i).const_mul (q i)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, setIntegral_grad_h10_eq_zero hUb ψ' i, mul_zero]
      have h2 : ∫ x in U.carrier, PDE.vecDot (g x) (ψ'.toH1Function.grad x) = 0 :=
        hg.2 ψ'.toH1Function
      have hi1 : Integrable (fun x => PDE.vecDot q (ψ'.toH1Function.grad x))
          (volume.restrict U.carrier) :=
        integrable_finsetSum _ fun i _ => (hgrad i).const_mul (q i)
      have hi2 : Integrable (fun x => PDE.vecDot (g x) (ψ'.toH1Function.grad x))
          (volume.restrict U.carrier) :=
        integrable_finsetSum _ fun i _ => (hg.1 i).integrable_mul (ψ'.toH1Function.gradMemL2 i)
      have hsplit : ∀ x, PDE.vecDot (q + g x) (ψ'.toH1Function.grad x) =
          PDE.vecDot q (ψ'.toH1Function.grad x) + PDE.vecDot (g x) (ψ'.toH1Function.grad x) := by
        intro x
        simp only [PDE.vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      change ∫ x in U.carrier, PDE.vecDot (q + g x) (ψ'.toH1Function.grad x) = 0
      simp only [hsplit]
      rw [integral_add hi1 hi2, h1, h2, add_zero]
  have hresp : IsDoubledResponseField U a X := ⟨hamb, hvar⟩
  obtain ⟨v, vStar, hv⟩ := ((doubledResponseTheory U a).response_space_by_solutions X).1 hresp
  exact ⟨v, vStar, hv.1, hv.2⟩

/-- Convex domain from set-level hypotheses. -/
noncomputable def domainOfConvex {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hne : U.Nonempty) : Domain d where
  carrier := U
  isDomain := by
    refine ⟨hU, ?_, hconv⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hUb
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx i => ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ C := hC x hx
      _ ≤ max C 1 := le_max_left _ _
  nonempty := hne

/-- **`l.cg`(a), potentials.**  Let `U` be a nonempty bounded open convex set and `(φ, g)` an
admissible pair with minimal energy.  Then there are `u, v ∈ H¹(U)` with
`X₁ = ∇u + ∇v`, `X₂ = c∇u - cᵗ∇v` a.e., and `∇·c∇u = 0 = ∇·cᵗ∇v` tested with every
`H¹₀(U)` function. -/
theorem exists_potentials_of_minimizer {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hne : U.Nonempty) {c : PDE.Vec d → PDE.Mat d}
    {μ M : ℝ} (h : EllipticOn U c μ M) (p q : PDE.Vec d) (φ : PDE.H10Function U)
    {g : PDE.Vec d → PDE.Vec d} (hg : IsSolenoidalZero U g)
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    ∃ u v : PDE.H1Function U,
      (∀ᵐ x ∂volume.restrict U, p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
      (∀ᵐ x ∂volume.restrict U, q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
      (∀ ψ : PDE.H10Function U,
        ∫ x in U, PDE.vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
      (∀ ψ : PDE.H10Function U,
        ∫ x in U, PDE.vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) := by
  set D : Domain d := domainOfConvex hU hUb hconv hne with hD
  obtain ⟨a, ha⟩ := exists_coeffOn_of_ellipticOn (U := D) h
  have hDU : D.carrier = U := rfl
  obtain ⟨v, vStar, hv1, hv2⟩ := exists_solutions_of_isLeast a p q φ hg (by
    rw [ha]; exact hmin)
  subst ha
  refine ⟨ofLibH1' v.toH1, ofLibH1' vStar.toH1, hv1, ?_, fun ψ => ?_, fun ψ => ?_⟩
  · filter_upwards [hv2] with x hx
    exact hx
  · exact v.isHarmonic.2 (toLibH10' ψ)
  · exact vStar.isHarmonic.2 (toLibH10' ψ)

theorem symmPart_add_skewPart (m : PDE.Mat d) : PDE.symmPart m + PDE.skewPart m = m := by
  ext i j
  simp only [PDE.symmPart, PDE.skewPart, Matrix.add_apply]
  ring

theorem transpose_eq_symmPart_sub_skewPart (m : PDE.Mat d) :
    mᵀ = PDE.symmPart m - PDE.skewPart m := by
  ext i j
  simp only [PDE.symmPart, PDE.skewPart, Matrix.sub_apply, Matrix.transpose_apply]
  ring

/-- Pointwise: `a = u + v`, `b = m u - mᵗ v` give `a - Θ = 2 v`. -/
theorem sub_cgTheta_eq (m : PDE.Mat d) (hs : IsUnit (PDE.symmPart m).det)
    (u v : PDE.Vec d) :
    (u + v) - cgTheta m (u + v) (m *ᵥ u - mᵀ *ᵥ v) = (2 : ℝ) • v := by
  have hb : (m *ᵥ u - mᵀ *ᵥ v) - PDE.skewPart m *ᵥ (u + v) = PDE.symmPart m *ᵥ (u - v) := by
    have e1 : m *ᵥ u = PDE.symmPart m *ᵥ u + PDE.skewPart m *ᵥ u := by
      rw [← add_mulVec, symmPart_add_skewPart]
    have e2 : mᵀ *ᵥ v = PDE.symmPart m *ᵥ v - PDE.skewPart m *ᵥ v := by
      rw [transpose_eq_symmPart_sub_skewPart m, sub_mulVec]
    rw [e1, e2, mulVec_add, mulVec_sub]
    abel
  have hΘ : cgTheta m (u + v) (m *ᵥ u - mᵀ *ᵥ v) = u - v := by
    unfold cgTheta
    rw [hb, mulVec_mulVec, nonsing_inv_mul _ hs, one_mulVec]
  rw [hΘ, two_smul]
  abel

/-- **`l.cg`(a).**  On a nonempty bounded open convex set there are an admissible pair of
minimal energy and `u, v ∈ H¹(U)` with `X₁ = ∇u + ∇v`, `X₂ = c∇u - cᵗ∇v`, both equations
tested with every `H¹₀(U)` function, and `P · A P = 2 p · q + 4 ⨍_U ∇v · s_c ∇v`. -/
theorem coarseGrained_minimizer_potentials {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hne : U.Nonempty)
    {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (p q : PDE.Vec d) :
    ∃ (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d), IsSolenoidalZero U g ∧
      (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
        ⨍ x in U, (1 / 2 : ℝ) *
          (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
            (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x))) ∧
      ∃ u v : PDE.H1Function U,
        (∀ᵐ x ∂volume.restrict U, p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
        (∀ᵐ x ∂volume.restrict U, q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
        (∀ ψ : PDE.H10Function U,
          ∫ x in U, PDE.vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
        (∀ ψ : PDE.H10Function U,
          ∫ x in U, PDE.vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) ∧
        Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q) =
          2 * (p ⬝ᵥ q) + 4 * ⨍ x in U, v.grad x ⬝ᵥ (PDE.symmPart (c x) *ᵥ v.grad x) := by
  obtain ⟨φ, g, hg, he⟩ := (hA.2 p q).1
  have hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e := by
    intro e he'
    rw [← he]
    exact (hA.2 p q).2 he'
  obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_potentials_of_minimizer hU hUb hconv hne h p q φ hg hmin
  refine ⟨φ, g, hg, he, u, v, h1, h2, h3, h4, ?_⟩
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  have hid := setIntegral_admissible_energy hU hUb h p q φ hg
  have hR : ∫ x in U, cgSymmNormSq (c x) ((p + φ.toH1Function.grad x) -
        cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) =
      4 * ∫ x in U, v.grad x ⬝ᵥ (PDE.symmPart (c x) *ᵥ v.grad x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, h.elliptic] with x hx1 hx2 hx3
    rw [hx1, hx2, sub_cgTheta_eq (c x) (isUnit_det_symmPart h.pos hx3)]
    unfold cgSymmNormSq
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hR] at hid
  rw [setAverage_eq, integral_const_mul, smul_eq_mul] at he
  rw [setAverage_eq, smul_eq_mul]
  have hV' : volume.real U ≠ 0 := hV.ne'
  field_simp at he ⊢
  linarith only [he, hid]

/-- **Uniqueness of the minimizer** (`l.cg`(a)): two admissible pairs of minimal energy agree
almost everywhere. -/
theorem minimizer_unique_ae {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hne : U.Nonempty)
    {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ} (h : EllipticOn U c μ M) (p q : PDE.Vec d)
    (φ φ' : PDE.H10Function U) {g g' : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (hg' : IsSolenoidalZero U g')
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e)
    (hmin' : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ'.toH1Function.grad x) (q + g' x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ'.toH1Function.grad x) (q + g' x)))) ≤ e) :
    (∀ᵐ x ∂volume.restrict U, φ.toH1Function.grad x = φ'.toH1Function.grad x) ∧
      ∀ᵐ x ∂volume.restrict U, g x = g' x := by
  set D : Domain d := domainOfConvex hU hUb hconv hne with hD
  obtain ⟨a, ha⟩ := exists_coeffOn_of_ellipticOn (U := D) h
  subst ha
  have h1 := isDoubledMuMinimizer_of a p q φ hg hmin
  have h2 := isDoubledMuMinimizer_of a p q φ' hg' hmin'
  obtain ⟨e1, e2⟩ := (doubledMuTheory D a).minimizer_unique_ae (p, q) _ _ h1 h2
  exact ⟨by filter_upwards [e1] with x hx; exact add_left_cancel hx,
    by filter_upwards [e2] with x hx; exact add_left_cancel hx⟩

end IsotropicDrift.Foundations

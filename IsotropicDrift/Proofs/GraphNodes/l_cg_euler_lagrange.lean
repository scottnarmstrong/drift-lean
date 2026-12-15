/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
public import IsotropicDrift.Foundations.CoarseGrained.Comparison
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrained.L2Spaces
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Proofs.GraphNodes.l_cg_a_lipschitz
import PDEFoundation.Sobolev.H1.Algebra
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Graph node `l.cg#euler-lagrange`

Section 6, on a bounded Lipschitz domain `U` (open, bounded, connected, nonempty, with
Lipschitz boundary; no convexity).  At the minimizer `X = (p + ∇φ, q + g)` of `e.cg.def`, with
`Θ = s⁻¹(X₂ - k X₁)`:

* the first variations say that `Θ` is orthogonal to `L²_sol,0(U)` and that `s X₁ + k Θ` is
  divergence free (`graphNode_cg_first_variation`);
* hence `Θ = ∇w₂` with `w₂ ∈ H¹(U)` (`graphNode_cg_theta_potential`), and `X₁ = ∇w₁` with
  `w₁ = p · x + φ`;
* with `u = (w₁ + w₂)/2`, `v = (w₁ - w₂)/2` one has `X₁ = ∇u + ∇v`, `X₂ = c∇u - cᵗ∇v`,
  `s X₁ + k Θ = c∇u + cᵗ∇v`, `∇·c∇u = 0 = ∇·cᵗ∇v` and `X₁ - Θ = 2∇v`
  (`graphNode_l_cg_euler_lagrange`).
-/

public section

open MeasureTheory Filter Set Matrix PDE
open scoped ENNReal Topology

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction IsotropicDrift.Foundations

variable {d : ℕ}

/-- `A_c (a, b) = (s a + k Θ, Θ)` with `Θ = s⁻¹(b - k a)`. -/
theorem graphNode_blockMatrix_mulVec (m : Mat d) (a b : Vec d) :
    blockMatrix m *ᵥ Sum.elim a b =
      Sum.elim (symmPart m *ᵥ a + skewPart m *ᵥ cgTheta m a b) (cgTheta m a b) := by
  have hk : (skewPart m)ᵀ = -skewPart m := matTranspose_skewPart m
  have h2 : -((symmPart m)⁻¹ * skewPart m) *ᵥ a + (symmPart m)⁻¹ *ᵥ b = cgTheta m a b := by
    unfold cgTheta
    rw [neg_mulVec, mulVec_sub, mulVec_mulVec]
    abel
  have h1 : (symmPart m + (skewPart m)ᵀ * (symmPart m)⁻¹ * skewPart m) *ᵥ a +
        -((skewPart m)ᵀ * (symmPart m)⁻¹) *ᵥ b =
      symmPart m *ᵥ a + skewPart m *ᵥ cgTheta m a b := by
    unfold cgTheta
    rw [hk, add_mulVec, neg_mul, neg_mul, neg_neg, neg_mulVec, mulVec_mulVec, mulVec_sub,
      mulVec_mulVec, mul_assoc]
    abel
  unfold blockMatrix
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [h1, h2]

/-- `s Θ = b - k a`. -/
theorem graphNode_symmPart_mulVec_theta (m : Mat d) (hs : IsUnit (symmPart m).det)
    (a b : Vec d) : symmPart m *ᵥ cgTheta m a b = b - skewPart m *ᵥ a := by
  unfold cgTheta
  rw [mulVec_mulVec, mul_nonsing_inv _ hs, one_mulVec]

private theorem graphNode_isSolenoidalZero_add_smul {U : Set (Vec d)} {g h : Vec d → Vec d}
    (hg : IsSolenoidalZero U g) (hh : IsSolenoidalZero U h) (t : ℝ) :
    IsSolenoidalZero U (fun x => g x + t • h x) := by
  refine ⟨fun i => (hg.1 i).add ((hh.1 i).const_mul t), fun ψ => ?_⟩
  have hint (k : Vec d → Vec d) (hk : IsSolenoidalZero U k) :
      Integrable (fun x => vecDot (k x) (ψ.grad x)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => (hk.1 i).integrable_mul (ψ.gradMemL2 i)
  have he : (fun x => vecDot (g x + t • h x) (ψ.grad x)) =
      fun x => vecDot (g x) (ψ.grad x) + t * vecDot (h x) (ψ.grad x) := by
    funext x
    change (g x + t • h x) ⬝ᵥ ψ.grad x = g x ⬝ᵥ ψ.grad x + t * (h x ⬝ᵥ ψ.grad x)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [he, integral_add (hint g hg) ((hint h hh).const_mul t), integral_const_mul, hg.2 ψ,
    hh.2 ψ, mul_zero, add_zero]

private theorem graphNode_eq_zero_of_quadratic_nonneg {B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * B + t ^ 2 * C) : B = 0 := by
  have hD : 0 < |C| + 1 := by positivity
  have h1 := h (-B / (|C| + 1))
  have h2 : -B / (|C| + 1) * B + (-B / (|C| + 1)) ^ 2 * C =
      (B ^ 2 / (|C| + 1) ^ 2) * (C - (|C| + 1)) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : C - (|C| + 1) < 0 := by linarith only [le_abs_self C]
  have h4 : B ^ 2 / (|C| + 1) ^ 2 ≤ 0 := by
    by_contra h5
    exact absurd h1 (not_le.mpr (mul_neg_of_pos_of_neg (not_le.mp h5) h3))
  have h6 : B ^ 2 ≤ 0 := by
    have := (div_le_iff₀ (pow_pos hD 2)).mp h4
    rwa [zero_mul] at this
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h6 (sq_nonneg B))

/-- The first variation of the energy at a minimizer, in the doubled variable. -/
private theorem graphNode_cg_variation {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    (p q : Vec d) (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e)
    (ψ : H10Function U) {k : Vec d → Vec d} (hk : IsSolenoidalZero U k) :
    ∫ x in U, Sum.elim (ψ.toH1Function.grad x) (k x) ⬝ᵥ
      (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)) = 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  rcases U.eq_empty_or_nonempty with hne | hne
  · have h0 : volume.restrict U = 0 := by rw [hne, Measure.restrict_empty]
    simp only [h0, integral_zero_measure]
  have hV : 0 < volume.real U :=
    ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hUb.measure_lt_top.ne
  set X : Vec d → Fin d ⊕ Fin d → ℝ := fun x =>
    Sum.elim (p + φ.toH1Function.grad x) (q + g x) with hX
  set Y : Vec d → Fin d ⊕ Fin d → ℝ := fun x =>
    Sum.elim (ψ.toH1Function.grad x) (k x) with hY
  have hXm : ∀ α, MemLp (fun x => X x α) 2 (volume.restrict U) :=
    memLp_admissible hUb p q φ hg
  have hYm : ∀ α, MemLp (fun x => Y x α) 2 (volume.restrict U) := by
    rintro (i | i)
    · exact ψ.toH1Function.gradMemL2 i
    · exact hk.1 i
  have hXX := h.integrable_pairing hXm hXm
  have hYX := h.integrable_pairing hYm hXm
  have hYY := h.integrable_pairing hYm hYm
  have key : ∀ t : ℝ, 0 ≤ t * (∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
      t ^ 2 * ((1 / 2) * ∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x)) := by
    intro t
    obtain ⟨χ, hχ⟩ := exists_h10_smul t ψ
    obtain ⟨φt, hφt⟩ := exists_h10_add φ χ
    have hgt := graphNode_isSolenoidalZero_add_smul hg hk t
    have hmem : (⨍ x in U, (1 / 2 : ℝ) *
        ((X x + t • Y x) ⬝ᵥ (blockMatrix (c x) *ᵥ (X x + t • Y x)))) ∈
        cgEnergies U c p q := by
      refine ⟨φt, fun x => g x + t • k x, hgt, ?_⟩
      refine setAverage_congr_fun hU.measurableSet (Eventually.of_forall fun x _ => ?_)
      have he : X x + t • Y x = Sum.elim (p + φt.toH1Function.grad x)
          (q + (g x + t • k x)) := by
        have hgr : φt.toH1Function.grad x =
            φ.toH1Function.grad x + t • ψ.toH1Function.grad x := by
          rw [hφt]
          dsimp only
          rw [hχ, H1Function.smul_grad]
        funext α
        rcases α with i | i
        · simp only [hX, hY, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, hgr, add_assoc]
        · simp only [hX, hY, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, add_assoc]
      rw [he]
    have hle := hmin _ hmem
    have hexp : ∀ x, (1 / 2 : ℝ) *
        ((X x + t • Y x) ⬝ᵥ (blockMatrix (c x) *ᵥ (X x + t • Y x))) =
        (1 / 2) * (X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
          (t * (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
            t ^ 2 * ((1 / 2) * (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x)))) := by
      intro x
      have hsym : X x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x) =
          Y x ⬝ᵥ (blockMatrix (c x) *ᵥ X x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_blockMatrix (c x)).eq,
          dotProduct_comm]
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
      simp only [smul_eq_mul]
      ring
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at hle
    have hle' := le_of_mul_le_mul_left hle (inv_pos.mpr hV)
    have hI : (∫ x in U, (1 / 2 : ℝ) *
        ((X x + t • Y x) ⬝ᵥ (blockMatrix (c x) *ᵥ (X x + t • Y x)))) =
        (∫ x in U, (1 / 2 : ℝ) * (X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x))) +
          (t * (∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
            t ^ 2 * ((1 / 2) * ∫ x in U, Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x))) := by
      simp_rw [hexp]
      have h1 : Integrable (fun x => (1 / 2 : ℝ) * (X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)))
          (volume.restrict U) := hXX.const_mul _
      have h2 : Integrable (fun x => t * (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)))
          (volume.restrict U) := hYX.const_mul _
      have h3 : Integrable (fun x => t ^ 2 * ((1 / 2) *
          (Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x)))) (volume.restrict U) :=
        (hYY.const_mul _).const_mul _
      rw [integral_add h1, integral_add h2 h3, integral_const_mul t, integral_const_mul (t ^ 2),
        integral_const_mul (1 / 2 : ℝ) (fun x => Y x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x))]
      exact h2.add h3
    rw [hI] at hle'
    exact le_add_iff_nonneg_right _ |>.mp hle'
  exact graphNode_eq_zero_of_quadratic_nonneg key

/-- The fields `F = s X₁ + k Θ` and `Θ` of a square integrable admissible pair are square
integrable. -/
theorem graphNode_cg_memLp_flux {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M) (p q : Vec d) (φ : H10Function U)
    {g : Vec d → Vec d} (hg : IsSolenoidalZero U g) :
    (∀ i, MemLp (fun x => (symmPart (c x) *ᵥ (p + φ.toH1Function.grad x) +
        skewPart (c x) *ᵥ cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) i) 2
        (volume.restrict U)) ∧
      ∀ i, MemLp (fun x => cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) i) 2
        (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  have hXm := memLp_admissible hUb p q φ hg
  have hZ : ∀ α, MemLp (fun x => (blockMatrix (c x) *ᵥ
      Sum.elim (p + φ.toH1Function.grad x) (q + g x)) α) 2 (volume.restrict U) := by
    intro α
    have hterm : ∀ β, MemLp (fun x => blockMatrix (c x) α β *
        Sum.elim (p + φ.toH1Function.grad x) (q + g x) β) 2 (volume.restrict U) :=
      fun β => (h.memLp_blockMatrix α β).mul (hXm β)
    exact memLp_finsetSum Finset.univ fun β _ => hterm β
  refine ⟨fun i => ?_, fun i => ?_⟩
  · refine (hZ (Sum.inl i)).ae_eq (Eventually.of_forall fun x => ?_)
    rw [graphNode_blockMatrix_mulVec]
    rfl
  · refine (hZ (Sum.inr i)).ae_eq (Eventually.of_forall fun x => ?_)
    rw [graphNode_blockMatrix_mulVec]
    rfl

/-- **First variations** (Section 6): at a minimizer, `s X₁ + k Θ` is divergence free
(tested with `H¹₀(U)`) and `Θ` is orthogonal to `L²_sol,0(U)`.  Here `U` is any bounded open
set. -/
theorem graphNode_cg_first_variation {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    (p q : Vec d) (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    (∀ ψ : H10Function U, ∫ x in U, vecDot
        (symmPart (c x) *ᵥ (p + φ.toH1Function.grad x) +
          skewPart (c x) *ᵥ cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x))
        (ψ.toH1Function.grad x) = 0) ∧
      ∀ k : Vec d → Vec d, IsSolenoidalZero U k →
        ∫ x in U, vecDot (cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) (k x) = 0 := by
  have hpt : ∀ (x : Vec d) (a b : Vec d),
      Sum.elim a b ⬝ᵥ (blockMatrix (c x) *ᵥ
        Sum.elim (p + φ.toH1Function.grad x) (q + g x)) =
      a ⬝ᵥ (symmPart (c x) *ᵥ (p + φ.toH1Function.grad x) +
          skewPart (c x) *ᵥ cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x)) +
        b ⬝ᵥ cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) := by
    intro x a b
    rw [graphNode_blockMatrix_mulVec, sumElim_dotProduct_sumElim]
  have hzero : IsSolenoidalZero U (fun _ => (0 : Vec d)) :=
    ⟨fun _ => MemLp.zero, fun ψ => by simp [vecDot]⟩
  obtain ⟨ψ0, hψ0⟩ := exists_h10_zero hU
  refine ⟨fun ψ => ?_, fun k hk => ?_⟩
  · have hv := graphNode_cg_variation hU hUb h p q φ hg hmin ψ hzero
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hv
    change _ ⬝ᵥ ψ.toH1Function.grad x = _
    rw [hpt, zero_dotProduct, add_zero, dotProduct_comm]
  · have hv := graphNode_cg_variation hU hUb h p q φ hg hmin ψ0 hk
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hv
    change _ ⬝ᵥ k x = _
    have h0 : ψ0.toH1Function.grad x = 0 := congrFun hψ0 x
    rw [hpt, h0, zero_dotProduct, zero_add, dotProduct_comm]

/-- **`Θ = ∇w₂`** (Section 6): on a bounded connected Lipschitz domain, a square
integrable field orthogonal to `L²_sol,0(U)` is the gradient of an `H¹(U)` function. -/
theorem graphNode_cg_theta_potential {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hL : HasLipschitzBoundary U) {Θ : Vec d → Vec d}
    (hΘ : ∀ i, MemLp (fun x => Θ x i) 2 (volume.restrict U))
    (horth : ∀ k : Vec d → Vec d, IsSolenoidalZero U k → ∫ x in U, vecDot (Θ x) (k x) = 0) :
    ∃ w : H1Function U, ∀ᵐ x ∂volume.restrict U, Θ x = w.grad x := by
  let G : Fin d → ScalarL2 U := fun i => (hΘ i).toLp _
  have hG : G ∈ graphNodeGradientRange U := by
    by_contra hnot
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
      (graphNodeGradientRange U).convex
      (graphNode_isClosed_gradientRange hU hUb hconn hne hL) hnot
    have hu0 : 0 < u := by
      have := hf 0 (graphNodeGradientRange U).zero_mem
      rwa [map_zero] at this
    have hvan : ∀ a ∈ graphNodeGradientRange U, f a = 0 := by
      intro a ha
      by_contra h0
      have h1 := hf ((u / f a) • a) ((graphNodeGradientRange U).smul_mem _ ha)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at h1
      exact lt_irrefl u h1
    let fi : Fin d → (ScalarL2 U →L[ℝ] ℝ) := fun i =>
      f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d => ScalarL2 U) i)
    let r : Fin d → ScalarL2 U := fun i =>
      (InnerProductSpace.toDual ℝ (ScalarL2 U)).symm (fi i)
    have hrep : ∀ a : Fin d → ScalarL2 U, f a = ∑ i, inner ℝ (r i) (a i) := by
      intro a
      conv_lhs => rw [← Finset.univ_sum_single a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = inner ℝ ((InnerProductSpace.toDual ℝ (ScalarL2 U)).symm (fi i)) (a i)
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    have hr : r ∈ solenoidalL2 U := by
      refine mem_solenoidalL2.2 fun ψ => ?_
      have hψ : (fun i => (ψ.gradMemL2 i).toLp _) ∈ graphNodeGradientRange U :=
        graphNode_mem_gradientRange.mpr ⟨ψ, fun i => (ψ.gradMemL2 i).coeFn_toLp⟩
      have h0 := hvan _ hψ
      rw [hrep] at h0
      rw [gradPairing_apply]
      have hi : ∀ i : Fin d, Integrable (fun x => (r i : Vec d → ℝ) x * ψ.grad x i)
          (volume.restrict U) := fun i => (Lp.memLp (r i)).integrable_mul (ψ.gradMemL2 i)
      unfold vecDot
      rw [integral_finsetSum _ fun i _ => hi i]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hc : ((ψ.gradMemL2 i).toLp _ : Vec d → ℝ) =ᵐ[volume.restrict U]
          fun x => ψ.grad x i := (ψ.gradMemL2 i).coeFn_toLp
      filter_upwards [hc] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hk := isSolenoidalZero_of_mem hr
    have h0 := horth _ hk
    have hfG : f G = 0 := by
      rw [hrep]
      have hi : ∀ i : Fin d, Integrable (fun x => Θ x i * (r i : Vec d → ℝ) x)
          (volume.restrict U) := fun i => (hΘ i).integrable_mul (Lp.memLp (r i))
      unfold vecDot at h0
      rw [integral_finsetSum _ fun i _ => hi i] at h0
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hc : (G i : Vec d → ℝ) =ᵐ[volume.restrict U] fun x => Θ x i := (hΘ i).coeFn_toLp
      filter_upwards [hc] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
    rw [hfG] at hu
    exact lt_asymm hu hu0
  obtain ⟨w, hw⟩ := graphNode_mem_gradientRange.mp hG
  refine ⟨w, ?_⟩
  have hc : ∀ i, (G i : Vec d → ℝ) =ᵐ[volume.restrict U] fun x => Θ x i :=
    fun i => (hΘ i).coeFn_toLp
  filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr hw] with x h1 h2
  funext i
  rw [← h1 i, h2 i]

/-- The linear function `x ↦ p · x` on a bounded open set is in `H¹` with gradient `p`. -/
theorem graphNode_exists_h1_linear {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (p : Vec d) :
    ∃ ℓ : H1Function U, ℓ.grad = fun _ => p := by
  obtain ⟨R, hR, hsub⟩ := hUb.subset_ball_lt 0 0
  obtain ⟨ℓ, hℓ⟩ := exists_h1_linear (U := Metric.ball (0 : Vec d) R) Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball _ _) p
  exact ⟨ℓ.restrict hU hsub, hℓ⟩

/-- **`l.cg#euler-lagrange`** (Section 6) on a bounded Lipschitz domain `U`: the
potentials of the minimizer `X = (p + ∇φ, q + g)`, with `Θ = s⁻¹(X₂ - k X₁)`. -/
theorem graphNode_l_cg_euler_lagrange {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (hL : HasLipschitzBoundary U) {c : Vec d → Mat d} {μ M : ℝ} (h : EllipticOn U c μ M)
    (p q : Vec d) (φ : H10Function U) {g : Vec d → Vec d} (hg : IsSolenoidalZero U g)
    (hmin : ∀ e ∈ cgEnergies U c p q,
      (⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) ≤ e) :
    ∃ w₁ w₂ u v : H1Function U,
      (∀ x, w₁.grad x = p + φ.toH1Function.grad x) ∧
      (∀ᵐ x ∂volume.restrict U,
        cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) = w₂.grad x) ∧
      (∀ x, u x = (w₁ x + w₂ x) / 2) ∧ (∀ x, v x = (w₁ x - w₂ x) / 2) ∧
      (∀ᵐ x ∂volume.restrict U, p + φ.toH1Function.grad x = u.grad x + v.grad x) ∧
      (∀ᵐ x ∂volume.restrict U, q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x) ∧
      (∀ᵐ x ∂volume.restrict U,
        symmPart (c x) *ᵥ (p + φ.toH1Function.grad x) +
            skewPart (c x) *ᵥ cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) =
          c x *ᵥ u.grad x + (c x)ᵀ *ᵥ v.grad x) ∧
      (∀ ψ : H10Function U,
        ∫ x in U, vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) = 0) ∧
      (∀ ψ : H10Function U,
        ∫ x in U, vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) = 0) ∧
      ∀ᵐ x ∂volume.restrict U,
        (p + φ.toH1Function.grad x) -
            cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) =
          (2 : ℝ) • v.grad x := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  set Θ : Vec d → Vec d := fun x =>
    cgTheta (c x) (p + φ.toH1Function.grad x) (q + g x) with hΘdef
  set F : Vec d → Vec d := fun x =>
    symmPart (c x) *ᵥ (p + φ.toH1Function.grad x) + skewPart (c x) *ᵥ Θ x with hFdef
  obtain ⟨hFm, hΘm⟩ := graphNode_cg_memLp_flux hUb h p q φ hg
  obtain ⟨hF, horth⟩ := graphNode_cg_first_variation hU hUb h p q φ hg hmin
  obtain ⟨w₂, hw₂⟩ := graphNode_cg_theta_potential hU hUb hconn hne hL (Θ := Θ) hΘm horth
  obtain ⟨ℓ, hℓ⟩ := graphNode_exists_h1_linear hU hUb p
  set w₁ : H1Function U := ℓ + φ.toH1Function with hw₁def
  have hw₁ : ∀ x, w₁.grad x = p + φ.toH1Function.grad x := fun x => by
    rw [hw₁def, H1Function.add_grad]
    exact congrArg (· + φ.toH1Function.grad x) (congrFun hℓ x)
  set u : H1Function U := (2⁻¹ : ℝ) • (w₁ + w₂) with hudef
  set v : H1Function U := (2⁻¹ : ℝ) • (w₁ - w₂) with hvdef
  have hugrad : ∀ x, u.grad x = (2⁻¹ : ℝ) • (w₁.grad x + w₂.grad x) := fun x => by
    rw [hudef, H1Function.smul_grad, H1Function.add_grad]
  have hvgrad : ∀ x, v.grad x = (2⁻¹ : ℝ) • (w₁.grad x - w₂.grad x) := fun x => by
    rw [hvdef, H1Function.smul_grad, H1Function.sub_grad]
  have hall : ∀ᵐ x ∂volume.restrict U,
      p + φ.toH1Function.grad x = u.grad x + v.grad x ∧
      q + g x = c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x ∧
      F x = c x *ᵥ u.grad x + (c x)ᵀ *ᵥ v.grad x ∧
      (p + φ.toH1Function.grad x) - Θ x = (2 : ℝ) • v.grad x := by
    filter_upwards [hw₂, h.elliptic] with x hx he
    have hs := isUnit_det_symmPart h.pos he
    have h1 : u.grad x = (2⁻¹ : ℝ) • ((p + φ.toH1Function.grad x) + Θ x) := by
      rw [hugrad, hw₁, ← hx]
    have h2 : v.grad x = (2⁻¹ : ℝ) • ((p + φ.toH1Function.grad x) - Θ x) := by
      rw [hvgrad, hw₁, ← hx]
    have hsum : u.grad x + v.grad x = p + φ.toH1Function.grad x := by
      rw [h1, h2]
      module
    have hdiff : u.grad x - v.grad x = Θ x := by
      rw [h1, h2]
      module
    have hsΘ : symmPart (c x) *ᵥ Θ x =
        (q + g x) - skewPart (c x) *ᵥ (p + φ.toH1Function.grad x) :=
      graphNode_symmPart_mulVec_theta (c x) hs _ _
    have hcu : c x *ᵥ u.grad x =
        symmPart (c x) *ᵥ u.grad x + skewPart (c x) *ᵥ u.grad x := by
      rw [← add_mulVec, symmPart_add_skewPart]
    have hcv : (c x)ᵀ *ᵥ v.grad x =
        symmPart (c x) *ᵥ v.grad x - skewPart (c x) *ᵥ v.grad x := by
      rw [transpose_eq_symmPart_sub_skewPart (c x), sub_mulVec]
    have hX₂ : c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x = q + g x := by
      have e : c x *ᵥ u.grad x - (c x)ᵀ *ᵥ v.grad x =
          symmPart (c x) *ᵥ (u.grad x - v.grad x) +
            skewPart (c x) *ᵥ (u.grad x + v.grad x) := by
        rw [hcu, hcv, mulVec_sub, mulVec_add]
        abel
      rw [e, hdiff, hsum, hsΘ, sub_add_cancel]
    have hF' : c x *ᵥ u.grad x + (c x)ᵀ *ᵥ v.grad x = F x := by
      have e : c x *ᵥ u.grad x + (c x)ᵀ *ᵥ v.grad x =
          symmPart (c x) *ᵥ (u.grad x + v.grad x) +
            skewPart (c x) *ᵥ (u.grad x - v.grad x) := by
        rw [hcu, hcv, mulVec_sub, mulVec_add]
        abel
      rw [e, hdiff, hsum]
    refine ⟨hsum.symm, hX₂.symm, hF'.symm, ?_⟩
    rw [h2, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul]
  -- the two equations
  have hX₂zero : ∀ ψ : H10Function U,
      ∫ x in U, vecDot (q + g x) (ψ.toH1Function.grad x) = 0 := by
    intro ψ
    have hgrad : ∀ i, Integrable (fun x => ψ.toH1Function.grad x i) (volume.restrict U) :=
      fun i => (ψ.toH1Function.gradMemL2 i).integrable one_le_two
    have h1 : ∫ x in U, vecDot q (ψ.toH1Function.grad x) = 0 := by
      unfold vecDot
      rw [integral_finsetSum _ fun i _ => (hgrad i).const_mul (q i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, setIntegral_grad_h10_eq_zero hUb ψ i, mul_zero]
    have hi1 : Integrable (fun x => vecDot q (ψ.toH1Function.grad x)) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => (hgrad i).const_mul (q i)
    have hi2 : Integrable (fun x => vecDot (g x) (ψ.toH1Function.grad x))
        (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => (hg.1 i).integrable_mul (ψ.toH1Function.gradMemL2 i)
    have hsplit : ∀ x, vecDot (q + g x) (ψ.toH1Function.grad x) =
        vecDot q (ψ.toH1Function.grad x) + vecDot (g x) (ψ.toH1Function.grad x) :=
      fun x => add_dotProduct _ _ _
    simp only [hsplit]
    rw [integral_add hi1 hi2, h1, hg.2 ψ.toH1Function, add_zero]
  have hX₂int : ∀ ψ : H10Function U, Integrable
      (fun x => vecDot (q + g x) (ψ.toH1Function.grad x)) (volume.restrict U) :=
    fun ψ => integrable_finsetSum _ fun i _ =>
      (((memLp_const (q i)).add (hg.1 i)).integrable_mul (ψ.toH1Function.gradMemL2 i))
  have hFint : ∀ ψ : H10Function U, Integrable
      (fun x => vecDot (F x) (ψ.toH1Function.grad x)) (volume.restrict U) :=
    fun ψ => integrable_finsetSum _ fun i _ =>
      (hFm i).integrable_mul (ψ.toH1Function.gradMemL2 i)
  refine ⟨w₁, w₂, u, v, hw₁, hw₂, fun x => ?_, fun x => ?_, hall.mono fun x hx => hx.1,
    hall.mono fun x hx => hx.2.1, hall.mono fun x hx => hx.2.2.1, fun ψ => ?_, fun ψ => ?_,
    hall.mono fun x hx => hx.2.2.2⟩
  · rw [hudef, H1Function.smul_toFun, H1Function.add_toFun]
    exact inv_mul_eq_div _ _
  · rw [hvdef, H1Function.smul_toFun, H1Function.sub_toFun]
    exact inv_mul_eq_div _ _
  · have he : ∫ x in U, vecDot (c x *ᵥ u.grad x) (ψ.toH1Function.grad x) =
        ∫ x in U, (2⁻¹ : ℝ) * (vecDot (F x) (ψ.toH1Function.grad x) +
          vecDot (q + g x) (ψ.toH1Function.grad x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hall] with x hx
      have e : c x *ᵥ u.grad x = (2⁻¹ : ℝ) • (F x + (q + g x)) := by
        rw [hx.2.2.1, hx.2.1]
        module
      change (c x *ᵥ u.grad x) ⬝ᵥ ψ.toH1Function.grad x =
        2⁻¹ * (F x ⬝ᵥ ψ.toH1Function.grad x + (q + g x) ⬝ᵥ ψ.toH1Function.grad x)
      rw [e, smul_dotProduct, add_dotProduct, smul_eq_mul]
    have hF0 : ∫ x in U, vecDot (F x) (ψ.toH1Function.grad x) = 0 := hF ψ
    rw [he, integral_const_mul, integral_add (hFint ψ) (hX₂int ψ), hF0, hX₂zero ψ, add_zero,
      mul_zero]
  · have he : ∫ x in U, vecDot ((c x)ᵀ *ᵥ v.grad x) (ψ.toH1Function.grad x) =
        ∫ x in U, (2⁻¹ : ℝ) * (vecDot (F x) (ψ.toH1Function.grad x) -
          vecDot (q + g x) (ψ.toH1Function.grad x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hall] with x hx
      have e : (c x)ᵀ *ᵥ v.grad x = (2⁻¹ : ℝ) • (F x - (q + g x)) := by
        rw [hx.2.2.1, hx.2.1]
        module
      change ((c x)ᵀ *ᵥ v.grad x) ⬝ᵥ ψ.toH1Function.grad x =
        2⁻¹ * (F x ⬝ᵥ ψ.toH1Function.grad x - (q + g x) ⬝ᵥ ψ.toH1Function.grad x)
      rw [e, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    have hF0 : ∫ x in U, vecDot (F x) (ψ.toH1Function.grad x) = 0 := hF ψ
    rw [he, integral_const_mul, integral_sub (hFint ψ) (hX₂int ψ), hF0, hX₂zero ψ, sub_zero,
      mul_zero]

end IsotropicDrift.GraphNodes

end

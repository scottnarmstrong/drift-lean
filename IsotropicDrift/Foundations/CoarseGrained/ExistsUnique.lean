/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
import IsotropicDrift.Foundations.CoarseGrained.Minimization

/-!
# Existence and uniqueness of the coarse-grained matrix

The paper, Definition `d.cg` and Lemma `l.cg`(a) (Section 6):
on a bounded open set the minimum in `e.cg.def` is attained and is a symmetric quadratic
form in `P`, so the coarse-grained matrix exists and is unique.  No convexity, connectedness
or boundary regularity of `U` is used.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

/-- The corrections `∇H¹₀(U) × L²_sol,0(U)`. -/
private noncomputable def corrections (hU : IsOpen U) : Submodule ℝ (DoubledL2 U) :=
  (potentialL2 hU).comap (LinearMap.pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inl i)).toLinearMap) ⊓
    (solenoidalL2 U).comap (LinearMap.pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inr i)).toLinearMap)

private theorem mem_corrections {hU : IsOpen U} {X : DoubledL2 U} :
    X ∈ corrections hU ↔
      (fun i => X (Sum.inl i)) ∈ potentialL2 hU ∧
        (fun i => X (Sum.inr i)) ∈ solenoidalL2 U :=
  Iff.rfl

private theorem isClosed_corrections (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    IsClosed (corrections hU : Set (DoubledL2 U)) := by
  refine IsClosed.inter ((isClosed_potentialL2 hU hUb).preimage ?_)
    ((isClosed_solenoidalL2 U).preimage ?_)
  · exact continuous_pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inl i)).continuous
  · exact continuous_pi fun i =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ScalarL2 U) (Sum.inr i)).continuous

section Constant

variable [IsFiniteMeasure (volume.restrict U)]

/-- The constant doubled field with value `P`. -/
private noncomputable def constField (P : Fin d ⊕ Fin d → ℝ) : DoubledL2 U :=
  WithLp.toLp 2 fun α => (memLp_const (P α)).toLp (fun _ : PDE.Vec d => P α)

private theorem coeFn_constField (P : Fin d ⊕ Fin d → ℝ) (α : Fin d ⊕ Fin d) :
    ((constField (U := U) P) α : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun _ => P α :=
  (memLp_const (P α)).coeFn_toLp

private noncomputable def constFieldLinear : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] DoubledL2 U where
  toFun := constField
  map_add' P Q := by
    refine PiLp.ext fun α => ?_
    exact MemLp.toLp_add (memLp_const (P α)) (memLp_const (Q α))
  map_smul' a P := by
    refine PiLp.ext fun α => ?_
    exact MemLp.toLp_const_smul a (memLp_const (P α))

private theorem constField_eq_sum (P : Fin d ⊕ Fin d → ℝ) :
    constField (U := U) P = ∑ β, P β • constField (Pi.single β 1) := by
  change constFieldLinear P = ∑ β, P β • constFieldLinear (U := U) (Pi.single β 1)
  conv_lhs => rw [pi_eq_sum_univ' P]
  simp only [map_sum, map_smul]

/-- The `L²` class `constField P + v` is represented by the admissible field built from a
potential and a solenoidal representative of `v`. -/
private theorem admissible_ae_eq (p q : PDE.Vec d) (v : DoubledL2 U)
    (φ : PDE.H10Function U) (g : PDE.Vec d → PDE.Vec d)
    (hφ : ∀ i, (v (Sum.inl i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x => φ.toH1Function.grad x i)
    (hg : ∀ i, (v (Sum.inr i) : PDE.Vec d → ℝ) =ᵐ[volume.restrict U] fun x => g x i)
    (α : Fin d ⊕ Fin d) :
    (fun x => Sum.elim (p + φ.toH1Function.grad x) (q + g x) α)
      =ᵐ[volume.restrict U] ((constField (U := U) (Sum.elim p q) + v) α : PDE.Vec d → ℝ) := by
  have hadd : ((constField (U := U) (Sum.elim p q) + v) α : PDE.Vec d → ℝ) =ᵐ[volume.restrict U]
      fun x => (constField (U := U) (Sum.elim p q) α : PDE.Vec d → ℝ) x +
        (v α : PDE.Vec d → ℝ) x :=
    Lp.coeFn_add _ _
  have hc := coeFn_constField (U := U) (Sum.elim p q) α
  cases α with
  | inl i =>
    filter_upwards [hadd, hc, hφ i] with x e1 e2 e3
    rw [e1, e2, e3]
    rfl
  | inr i =>
    filter_upwards [hadd, hc, hg i] with x e1 e2 e3
    rw [e1, e2, e3]
    rfl

end Constant

/-- The averaged energy of an admissible field is the energy form of its `L²` class. -/
private theorem setAverage_energy {μ M : ℝ} (h : EllipticOn U c μ M) (Y : DoubledL2 U)
    (V : PDE.Vec d → Fin d ⊕ Fin d → ℝ)
    (hV : ∀ α, (fun x => V x α) =ᵐ[volume.restrict U] (Y α : PDE.Vec d → ℝ)) :
    (⨍ x in U, (1 / 2 : ℝ) * (V x ⬝ᵥ (blockMatrix (c x) *ᵥ V x))) =
      (1 / 2 : ℝ) * ((volume.real U)⁻¹ * h.form Y Y) := by
  rw [setAverage_eq, integral_const_mul, h.form_apply hV hV, smul_eq_mul]
  ring

/-- Coarse-grained matrices exist on bounded open sets. -/
theorem exists_isCoarseGrained {μ M : ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (h : EllipticOn U c μ M) :
    ∃ A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ, IsCoarseGrained U c A := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  obtain ⟨Z, hZ⟩ := exists_linear_minimizer h.form h.form_comm h.coercivity_pos
    h.form_coercive (corrections hU) (isClosed_corrections hU hUb)
    (fun β => constField (Pi.single β 1))
  refine ⟨Matrix.of fun α β => (volume.real U)⁻¹ * h.form (Z α) (Z β), ?_, fun p q => ?_⟩
  · refine Matrix.IsSymm.ext fun α β => ?_
    simp only [of_apply]
    rw [h.form_comm]
  obtain ⟨hmem, hmin⟩ := hZ (Sum.elim p q)
  rw [← constField_eq_sum] at hmem hmin
  rw [dotProduct_gram_mulVec]
  set X : DoubledL2 U := ∑ β, Sum.elim p q β • Z β with hX
  have hXu : constField (U := U) (Sum.elim p q) + (X - constField (U := U) (Sum.elim p q)) = X :=
    add_sub_cancel _ _
  constructor
  · obtain ⟨hpot, hsol⟩ := mem_corrections.1 hmem
    obtain ⟨φ, hφ⟩ := hpot
    refine ⟨φ, fun x i => ((X - constField (U := U) (Sum.elim p q)) (Sum.inr i) : PDE.Vec d → ℝ) x,
      isSolenoidalZero_of_mem hsol, ?_⟩
    have hV := admissible_ae_eq p q (X - constField (U := U) (Sum.elim p q)) φ
      (fun x i => ((X - constField (U := U) (Sum.elim p q)) (Sum.inr i) : PDE.Vec d → ℝ) x) hφ
      (fun i => Filter.EventuallyEq.rfl)
    rw [hXu] at hV
    exact (setAverage_energy h X _ hV).symm
  · rintro e ⟨φ, g, hg, rfl⟩
    set v : DoubledL2 U := WithLp.toLp 2 (Sum.elim
      (fun i => (φ.toH1Function.gradMemL2 i).toLp _) (fun i => (hg.1 i).toLp _)) with hv
    have hvW : v ∈ corrections hU :=
      mem_corrections.2 ⟨toLp_mem_potentialL2 hU φ, toLp_mem_solenoidalL2 hg⟩
    have hV := admissible_ae_eq p q v φ g
      (fun i => (φ.toH1Function.gradMemL2 i).coeFn_toLp) (fun i => (hg.1 i).coeFn_toLp)
    refine le_of_le_of_eq ?_ (setAverage_energy h _ _ hV).symm
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin _ ?_)
      (inv_nonneg.2 measureReal_nonneg)) (by norm_num)
    rwa [add_sub_cancel_left]

/-- **Well-definedness of the coarse-grained matrix** (`d.cg`, `l.cg`(a)). -/
theorem existsUnique_coarseGrained {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : AEStronglyMeasurable c (volume.restrict U))
    {M μ : ℝ} (hμ : 0 < μ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)) :
    ∃! A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ, A.IsSymm ∧ ∀ p q : PDE.Vec d,
      IsLeast
        {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d,
          ((∀ i : Fin d, MemLp (fun x => g x i) 2 (volume.restrict U)) ∧
            ∀ ψ : PDE.H1Function U, ∫ x in U, PDE.vecDot (g x) (ψ.grad x) = 0) ∧
          e = ⨍ x in U, (1 / 2 : ℝ) *
            dotProduct (Sum.elim (p + φ.grad x) (q + g x))
              (Matrix.mulVec
                (Matrix.fromBlocks
                  (PDE.symmPart (c x) +
                    (PDE.skewPart (c x)).transpose * (PDE.symmPart (c x))⁻¹ * PDE.skewPart (c x))
                  (-((PDE.skewPart (c x)).transpose * (PDE.symmPart (c x))⁻¹))
                  (-((PDE.symmPart (c x))⁻¹ * PDE.skewPart (c x)))
                  (PDE.symmPart (c x))⁻¹)
                (Sum.elim (p + φ.grad x) (q + g x)))}
        ((1 / 2 : ℝ) * dotProduct (Sum.elim p q) (Matrix.mulVec A (Sum.elim p q))) := by
  obtain ⟨A, hA⟩ := exists_isCoarseGrained hU hUb ⟨hc, hμ, hM, hell⟩
  exact ⟨A, hA, fun B hB => IsCoarseGrained.unique hB hA⟩

end IsotropicDrift.Foundations

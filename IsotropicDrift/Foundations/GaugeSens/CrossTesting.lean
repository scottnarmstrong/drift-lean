/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsCGData
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Cross-testing minimizers of the cube energy

The paper, Section 12.
-/

public section

open Matrix MeasureTheory

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

private theorem solZero_add_smul_sub {g g' : PDE.Vec d → PDE.Vec d}
    (hg : IsSolZero Q g) (hg' : IsSolZero Q g') (t : ℝ) :
    IsSolZero Q (fun x => g x + t • (g' x - g x)) := by
  refine ⟨fun i => (hg.1 i).add (((hg'.1 i).sub (hg.1 i)).const_smul t), fun ψ => ?_⟩
  have hi {f : PDE.Vec d → PDE.Vec d} (hf : IsSolZero Q f) :
      Integrable (fun x => f x ⬝ᵥ ψ.grad x) (volume.restrict Q) :=
    integrable_finsetSum _ fun i _ => (hf.1 i).integrable_mul (ψ.gradMemL2 i)
  change (∫ x in Q, (g x + t • (g' x - g x)) ⬝ᵥ ψ.grad x) = 0
  simp only [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  change (∫ x in Q, (fun x => g x ⬝ᵥ ψ.grad x) x +
    t * ((fun x => g' x ⬝ᵥ ψ.grad x) - fun x => g x ⬝ᵥ ψ.grad x) x) = 0
  rw [integral_add (hi hg) (((hi hg').sub (hi hg)).const_mul t), integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi hg') (hi hg)]
  change (∫ x in Q, PDE.vecDot (g x) (ψ.grad x)) +
    t * ((∫ x in Q, PDE.vecDot (g' x) (ψ.grad x)) -
      (∫ x in Q, PDE.vecDot (g x) (ψ.grad x))) = 0
  rw [hg.2 ψ, hg'.2 ψ]
  ring

private theorem nonneg_quadratic_linear_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * (t * t) + b * t) : b = 0 := by
  have hd : discrim a b 0 ≤ 0 := discrim_le_zero fun t => by simpa only [add_zero] using h t
  rw [discrim, mul_zero, sub_zero, pow_two] at hd
  exact mul_self_eq_zero.mp (le_antisymm hd (mul_self_nonneg b))

private theorem quadratic_expand (m : Mat2 d) (hm : m.IsSymm)
    (X W : Fin d ⊕ Fin d → ℝ) (t : ℝ) :
    (X + t • W) ⬝ᵥ (m *ᵥ (X + t • W)) =
      X ⬝ᵥ (m *ᵥ X) + (2 * t) * (W ⬝ᵥ (m *ᵥ X)) +
        (t * t) * (W ⬝ᵥ (m *ᵥ W)) := by
  have h : X ⬝ᵥ (m *ᵥ W) = W ⬝ᵥ (m *ᵥ X) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hm.eq, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h]
  ring

/-- Section 12, a minimizer tested against any admissible field at the same load. -/
theorem coarse_grained_cross_test (hc : IsCGData Q c) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix Q c A) (p q : PDE.Vec d)
    (φ φ' : PDE.H10Function Q) {g g' : PDE.Vec d → PDE.Vec d}
    (hg : IsSolZero Q g) (hg' : IsSolZero Q g')
    (hmin : cgEnergy Q c (fun x => p + φ.grad x) (fun x => q + g x) =
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q))) :
    vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) =
      ⨍ x in Q, (cgBlock (c x) *ᵥ vec2 (p + φ.grad x) (q + g x)) ⬝ᵥ
        vec2 (p + φ'.grad x) (q + g' x) := by
  obtain ⟨_, hQb, μ, M, he⟩ := isCGData_iff_exists_ellipticOn.mp hc
  let X := fun x => vec2 (p + φ.grad x) (q + g x)
  let Y := fun x => vec2 (p + φ'.grad x) (q + g' x)
  let W := fun x => Y x - X x
  let QX := fun x => X x ⬝ᵥ (cgBlock (c x) *ᵥ X x)
  let QW := fun x => W x ⬝ᵥ (cgBlock (c x) *ᵥ W x)
  let B := fun x => W x ⬝ᵥ (cgBlock (c x) *ᵥ X x)
  have hX : ∀ i, MemLp (fun x => X x i) 2 (volume.restrict Q) :=
    memLp_admissible hQb p q φ hg
  have hY : ∀ i, MemLp (fun x => Y x i) 2 (volume.restrict Q) :=
    memLp_admissible hQb p q φ' hg'
  have hW : ∀ i, MemLp (fun x => W x i) 2 (volume.restrict Q) :=
    fun i => (hY i).sub (hX i)
  have hQX : Integrable QX (volume.restrict Q) := he.integrable_pairing hX hX
  have hQW : Integrable QW (volume.restrict Q) := he.integrable_pairing hW hW
  have hB : Integrable B (volume.restrict Q) := he.integrable_pairing hW hX
  have hval : (⨍ x in Q, QX x) = vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) := by
    change (⨍ x in Q, (1 / 2 : ℝ) * QX x) = _ at hmin
    rw [average_const_mul] at hmin
    linarith only [hmin]
  have hpert (t : ℝ) :
      (⨍ x in Q, QX x) ≤
        ⨍ x in Q, (X x + t • W x) ⬝ᵥ (cgBlock (c x) *ᵥ (X x + t • W x)) := by
    obtain ⟨δ, hδ⟩ := exists_h10_sub φ' φ
    obtain ⟨δt, hδt⟩ := exists_h10_smul t δ
    obtain ⟨ψ, hψ⟩ := exists_h10_add φ δt
    let k := fun x => g x + t • (g' x - g x)
    have hk : IsSolZero Q k := solZero_add_smul_sub hg hg' t
    have hψgrad (x : PDE.Vec d) : ψ.grad x = φ.grad x + t • (φ'.grad x - φ.grad x) := by
      rw [hψ, hδt, PDE.H1Function.smul_grad, hδ, PDE.H1Function.sub_grad]
    have hfield (x : PDE.Vec d) : vec2 (p + ψ.grad x) (q + k x) = X x + t • W x := by
      rw [hψgrad]
      funext i
      cases i <;>
        simp only [X, Y, W, k, vec2_eq_sumElim, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Sum.elim_inl, Sum.elim_inr, smul_eq_mul, add_sub_add_left_eq_sub, add_assoc]
    have hle := (hA.2 p q).2 (show cgEnergy Q c (fun x => p + ψ.grad x)
        (fun x => q + k x) ∈ _ from ⟨ψ, k, hk, rfl⟩)
    rw [← hval] at hle
    unfold cgEnergy at hle
    simp_rw [hfield] at hle
    rw [average_const_mul] at hle
    linarith only [hle]
  have hb : (⨍ x in Q, B x) = 0 := by
    have hz : 2 * (⨍ x in Q, B x) = 0 := by
      apply nonneg_quadratic_linear_zero (a := ⨍ x in Q, QW x)
      intro t
      have h := hpert t
      have hsym (x : PDE.Vec d) : (cgBlock (c x)).IsSymm := isSymm_blockMatrix (c x)
      simp_rw [quadratic_expand _ (hsym _)] at h
      change (⨍ x in Q, QX x) ≤
        ⨍ x in Q, ((QX + fun x => (2 * t) * B x) + fun x => (t * t) * QW x) x at h
      rw [setAverage_add (hQX.add (hB.const_mul _)) (hQW.const_mul _),
        setAverage_add hQX (hB.const_mul _), average_const_mul, average_const_mul] at h
      linarith only [h]
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hsum (x : PDE.Vec d) : (cgBlock (c x) *ᵥ X x) ⬝ᵥ Y x = (QX + B) x := by
    change _ = _ + (Y x - X x) ⬝ᵥ (cgBlock (c x) *ᵥ X x)
    rw [dotProduct_comm, sub_dotProduct]
    change _ = X x ⬝ᵥ (cgBlock (c x) *ᵥ X x) + _
    ring
  change _ = ⨍ x in Q, (cgBlock (c x) *ᵥ X x) ⬝ᵥ Y x
  simp_rw [hsum]
  rw [setAverage_add hQX hB, hb, add_zero, hval]

/-- Section 12, `e.S.diff`. Each minimizer is tested with the other
coefficient's admissible trial field at the common load. -/
theorem coarse_grained_cross_test_sub {cPlus cMinus : PDE.Vec d → PDE.Mat d}
    (hcPlus : IsCGData Q cPlus) (hcMinus : IsCGData Q cMinus) {APlus AMinus : Mat2 d}
    (hAPlus : IsCoarseGrainedMatrix Q cPlus APlus)
    (hAMinus : IsCoarseGrainedMatrix Q cMinus AMinus) (p q : PDE.Vec d)
    (φPlus φMinus ψPlus ψMinus : PDE.H10Function Q)
    {gPlus gMinus kPlus kMinus : PDE.Vec d → PDE.Vec d}
    (hgPlus : IsSolZero Q gPlus) (hgMinus : IsSolZero Q gMinus)
    (hkPlus : IsSolZero Q kPlus) (hkMinus : IsSolZero Q kMinus)
    (hminPlus : cgEnergy Q cPlus (fun x => p + φPlus.grad x) (fun x => q + gPlus x) =
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (APlus *ᵥ vec2 p q)))
    (hminMinus : cgEnergy Q cMinus (fun x => p + φMinus.grad x) (fun x => q + gMinus x) =
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (AMinus *ᵥ vec2 p q))) :
    vec2 p q ⬝ᵥ ((APlus - AMinus) *ᵥ vec2 p q) =
      ⨍ x in Q,
        (cgBlock (cPlus x) *ᵥ vec2 (p + φPlus.grad x) (q + gPlus x)) ⬝ᵥ
            vec2 (p + ψMinus.grad x) (q + kMinus x) -
          (cgBlock (cMinus x) *ᵥ vec2 (p + φMinus.grad x) (q + gMinus x)) ⬝ᵥ
            vec2 (p + ψPlus.grad x) (q + kPlus x) := by
  obtain ⟨_, hbPlus, _, _, hePlus⟩ := isCGData_iff_exists_ellipticOn.mp hcPlus
  obtain ⟨_, hbMinus, _, _, heMinus⟩ := isCGData_iff_exists_ellipticOn.mp hcMinus
  let f := fun x => (cgBlock (cPlus x) *ᵥ vec2 (p + φPlus.grad x) (q + gPlus x)) ⬝ᵥ
    vec2 (p + ψMinus.grad x) (q + kMinus x)
  let g := fun x => (cgBlock (cMinus x) *ᵥ vec2 (p + φMinus.grad x) (q + gMinus x)) ⬝ᵥ
    vec2 (p + ψPlus.grad x) (q + kPlus x)
  have hf : Integrable f (volume.restrict Q) := by
    unfold f
    simp_rw [dotProduct_comm (cgBlock _ *ᵥ _)]
    exact hePlus.integrable_pairing
      (memLp_admissible hbPlus p q ψMinus hkMinus) (memLp_admissible hbPlus p q φPlus hgPlus)
  have hg : Integrable g (volume.restrict Q) := by
    unfold g
    simp_rw [dotProduct_comm (cgBlock _ *ᵥ _)]
    exact heMinus.integrable_pairing
      (memLp_admissible hbMinus p q ψPlus hkPlus) (memLp_admissible hbMinus p q φMinus hgMinus)
  change _ = ⨍ x in Q, (f - g) x
  rw [sub_mulVec, dotProduct_sub, setAverage_sub hf hg]
  rw [coarse_grained_cross_test hcPlus hAPlus p q φPlus ψMinus hgPlus hkMinus hminPlus,
    coarse_grained_cross_test hcMinus hAMinus p q φMinus ψPlus hgMinus hkPlus hminMinus]

end IsotropicDrift.Foundations.GaugeSens

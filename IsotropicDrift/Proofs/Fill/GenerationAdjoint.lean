/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.GenerationLp
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Adjoint composition in reverse generation order

The adjoint of the sum of local corrections is the sum of the
local adjoint corrections. Thus the field step order is reversed,
with the same disjoint-ball estimates within each generation.
-/

public section

open Set Filter MeasureTheory PDE PDE.DGNM
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem fill_dot_sub_left (a b c : Vec d) :
    vecDot (a - b) c = vecDot a c - vecDot b c := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem fill_dot_sum_left {ι : Type*} (I : Finset ι) (G : ι → Vec d) (Z : Vec d) :
    vecDot (∑ i ∈ I, G i) Z = ∑ i ∈ I, vecDot (G i) Z := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, vecDot_zero_left]
  | insert i J hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left, ih]

/-- Compose the adjoint steps of the first `j` generations in reverse order. -/
@[expose] noncomputable def fillAdjointThrough (I : Finset (Label d))
    (step : Label d → (Vec d → Vec d) → Vec d → Vec d) :
    ℕ → (Vec d → Vec d) → Vec d → Vec d
  | 0, Z => Z
  | j + 1, Z => fillAdjointThrough I step j (fillGeneration I step j Z)

/-- A disjoint-ball step bound passes to the reverse composition with
one factor per generation. -/
theorem fillAdjointThrough_vecLpNorm_le {t : ℝ≥0∞}
    (ht₀ : t ≠ 0) (htTop : t ≠ ⊤)
    (I : Finset (Label d)) (step : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (B : Label d → Set (Vec d))
    (hB : ∀ β ∈ I, MeasurableSet (B β)) (hBU : ∀ β ∈ I, B β ⊆ U)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hoff : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (hstepMem : ∀ β ∈ I, ∀ w, VecMemLp t U w → VecMemLp t U (step β w))
    (hbound : ∀ β ∈ I, ∀ w, VecMemLp t U w →
      vecLpNorm t (B β) (step β w) ≤ C * vecLpNorm t (B β) w)
    (j : ℕ) {w : Vec d → Vec d} (hw : VecMemLp t U w) :
    VecMemLp t U (fillAdjointThrough I step j w) ∧
      vecLpNorm t U (fillAdjointThrough I step j w) ≤ C ^ j * vecLpNorm t U w := by
  induction j generalizing w with
  | zero => exact ⟨hw, by rw [fillAdjointThrough, pow_zero, one_mul]⟩
  | succ j ih =>
    obtain ⟨hm, hn⟩ := fillGeneration_vecLpNorm_le ht₀ htTop I step B hB hBU hdisj hC j hw
      (fun β hβ => hoff β hβ _) (fun β hβ _ => hstepMem β hβ _ hw)
      (fun β hβ _ => hbound β hβ _ hw)
    obtain ⟨h, he⟩ := ih hm
    refine ⟨h, he.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_right hn _

private theorem fillGeneration_pair_left (I : Finset (Label d))
    (step : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (j : ℕ) {Y Z : Vec d → Vec d}
    (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z)
    (hStep : ∀ β ∈ I, β.generation = j → VecMemLp 2 U (step β Y)) :
    (∫ x in U, vecDot (fillGeneration I step j Y x) (Z x)) =
      (∫ x in U, vecDot (Y x) (Z x)) +
        ∑ β ∈ I.filter (fun β => β.generation = j),
          ((∫ x in U, vecDot (step β Y x) (Z x)) - ∫ x in U, vecDot (Y x) (Z x)) := by
  let J := I.filter fun β => β.generation = j
  let f := fun x => vecDot (Y x) (Z x)
  let g := fun β x => vecDot (step β Y x) (Z x)
  have he (x : Vec d) : vecDot (fillGeneration I step j Y x) (Z x) =
      f x + ∑ β ∈ J, (g β x - f x) := by
    rw [fillGeneration, vecDot_add_left, fill_dot_sum_left]
    exact congrArg (f x + ·) (Finset.sum_congr rfl fun _ _ => fill_dot_sub_left _ _ _)
  have hf : Integrable f (volumeOn U) := integrableOn_vecDot_of_memVectorL2On hY hZ
  have hg (β : Label d) (hβ : β ∈ J) : Integrable (g β) (volumeOn U) :=
    integrableOn_vecDot_of_memVectorL2On
      (hStep β (Finset.mem_filter.mp hβ).1 (Finset.mem_filter.mp hβ).2) hZ
  have hI : ∀ β ∈ J, Integrable (fun x => g β x - f x) (volumeOn U) :=
    fun β hβ => (hg β hβ).sub hf
  rw [show (fun x => vecDot (fillGeneration I step j Y x) (Z x)) = _ from funext he,
    integral_add hf (integrable_finsetSum _ hI), integral_finsetSum _ hI]
  exact congrArg (fun t => (∫ x in U, f x) + t)
    (Finset.sum_congr rfl fun β hβ => integral_sub (hg β hβ) hf)

/-- Step pairings imply the pairing through the generation composition,
provided the local maps preserve square-integrable data. -/
theorem fillAdjointThrough_pair
    (I : Finset (Label d))
    (L R : Label d → (Vec d → Vec d) → Vec d → Vec d)
    (hL : ∀ β ∈ I, ∀ Y, VecMemLp 2 U Y → VecMemLp 2 U (L β Y))
    (hR : ∀ β ∈ I, ∀ Z, VecMemLp 2 U Z → VecMemLp 2 U (R β Z))
    (hLocal : ∀ β ∈ I, ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L β Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R β Z x))
    (j : ℕ) {Y Z : Vec d → Vec d} (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z) :
    (∫ x in U, vecDot (fillThrough I L j Y x) (Z x)) =
      ∫ x in U, vecDot (Y x) (fillAdjointThrough I R j Z x) := by
  have hGen (k : ℕ) {V W : Vec d → Vec d} (hV : VecMemLp 2 U V) (hW : VecMemLp 2 U W) :
      (∫ x in U, vecDot (fillGeneration I L k V x) (W x)) =
        ∫ x in U, vecDot (V x) (fillGeneration I R k W x) := by
    have hc (X Y : Vec d → Vec d) :
        (∫ x in U, vecDot (X x) (Y x)) = ∫ x in U, vecDot (Y x) (X x) :=
      integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)
    rw [fillGeneration_pair_left I L k hV hW (fun β hβ _ => hL β hβ V hV),
      hc V (fillGeneration I R k W), fillGeneration_pair_left I R k hW hV (fun β hβ _ => hR β hβ W hW),
      hc W V]
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl fun β hβ => congrArg (· - (∫ x in U, vecDot (V x) (W x)))
      ((hLocal β (Finset.mem_filter.mp hβ).1 V W hV hW).trans (hc V (R β W)))
  have hLm (k : ℕ) : VecMemLp 2 U (fillThrough I L k Y) := by
    induction k with
    | zero => exact hY
    | succ k ih =>
      exact fillGeneration_vecMemLp I L k ih (fun β hβ _ => hL β hβ _ ih)
  induction j generalizing Z with
  | zero => rfl
  | succ j ih =>
    rw [fillThrough, fillAdjointThrough, hGen j (hLm j) hZ]
    exact ih (fillGeneration_vecMemLp I R j hZ (fun β hβ _ => hR β hβ _ hZ))

end IsotropicDrift.Construction

end

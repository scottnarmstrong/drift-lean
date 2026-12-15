/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Ambient.MatrixPerturbation

/-!
# The coercivity floor on the exterior used for truncation

The floor in Section 11 holds on the distinguished hole and on the
part of the exterior outside the removed set, by Section 11.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE

variable {d : ℕ} {p : ConstructionParams d} {C : ℝ} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ}
  {Dρ : Vec d → Vec d} {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}

/-- The floor of Section 11 extends to the complement of the other
closed holes inside the equation ball, as required at Section 11. -/
theorem patch_floor_on_exterior (hD : D ∈ holeSet H)
    (hp : PatchHyp p C n H tr D a ρ Dρ h Dh)
    (hU : ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩) ⊆
      ⋃ D' ∈ holeSet H, D'.carrier)
    (hC : 1 ≤ C) (hr : 1 ≤ p.S.r n) (hδ : 0 ≤ p.K.delta1 p.α)
    (hcontrast : p.K.cEff ≤ 1 / 16) :
    let B := eBall D.rootCenter (1.8 * D.rootRadius)
    let K' := closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier)
    ∀ᵐ x ∂volume.restrict (B \ K'), ∀ v : Vec d,
      (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α)) * vecNormSq v ≤
        vecDot v (matVecMul (symmPart ((gaugedCoeff a ρ h x).transpose)) v) := by
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  let K' := closure (⋃ D' ∈ {D' ∈ holeSet H | D' ≠ D}, D'.carrier)
  let U := ballsSet (dilatedBalls p n H ⟨tr % 8, Nat.mod_lt _ (by decide)⟩)
  let lam := (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α))
  have ho : IsOpen D.carrier := by
    obtain ⟨x, _, he⟩ := hD.1
    rw [← he]
    apply IsOpen.connectedComponentIn
    exact isOpen_iUnion fun Q => isOpen_iUnion fun _ => eBall_isOpen Q.center Q.radius
  have hUo : IsOpen U := isOpen_iUnion fun β => isOpen_iUnion fun _ => eBall_isOpen β.center β.radius
  have hBm : MeasurableSet B := (eBall_isOpen _ _).measurableSet
  have hEm : MeasurableSet (B \ K') := hBm.diff isClosed_closure.measurableSet
  obtain ⟨_, _, _, _, _, _, _, _, _, hfloor, hclose⟩ := hp
  have hfloor' := (ae_restrict_iff' (μ := volume) ho.measurableSet).mp hfloor
  have hclose' := (ae_restrict_iff' (μ := volume) (hBm.diff hUo.measurableSet)).mp hclose
  have hRpow : p.S.r n ^ (-(p.K.delta1 p.α)) ≤ 1 := by
    rw [← Real.rpow_zero (p.S.r n)]
    exact Real.rpow_le_rpow_of_exponent_le hr (neg_nonpos.mpr hδ)
  have hlam : lam ≤ 1 - 2 * p.K.cEff := by
    have hCpos : 0 < 2 * C := mul_pos (by norm_num) (zero_lt_one.trans_le hC)
    change (2 * C)⁻¹ * _ ≤ _
    calc
      _ ≤ (2 * C)⁻¹ * 1 := mul_le_mul_of_nonneg_left hRpow (inv_nonneg.mpr hCpos.le)
      _ ≤ 1 / 2 := by
        rw [mul_one, inv_eq_one_div, div_le_div_iff₀ hCpos (by norm_num)]
        linarith only [hC]
      _ ≤ _ := by linarith only [hcontrast]
  filter_upwards [ae_restrict_of_ae hfloor', ae_restrict_of_ae hclose', ae_restrict_mem hEm]
    with x hxf hxc hx v
  rw [symmPart_transpose_eq]
  by_cases hxD : x ∈ D.carrier
  · exact hxf hxD v
  · have hxU : x ∉ U := by
      intro hxU
      obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.mp (hU hxU)
      have hne : D' ≠ D := fun he => hxD (he ▸ hxD')
      exact hx.2 (subset_closure (mem_iUnion₂_of_mem
        (show D' ∈ {D' ∈ holeSet H | D' ≠ D} from ⟨hD', hne⟩) hxD'))
    have hpert : IsMatrixPerturbationLE (2 * p.K.cEff) (gaugedCoeff a ρ h x) 1 :=
      hxc ⟨hx.1, hxU⟩
    rw [Truncation.vecDot_matVecMul_symmPart]
    exact (mul_le_mul_of_nonneg_right hlam (vecNormSq_nonneg _)).trans
      (one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hpert v)

end IsotropicDrift.Foundations.PatchCore

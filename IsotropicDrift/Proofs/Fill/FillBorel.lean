/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Proofs.Fill.FillKit
import IsotropicDrift.Proofs.Fill.BorelScalar
import IsotropicDrift.Proofs.Fill.BorelField
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Proofs.KitMisc.Partition

/-!
# p.fill

The Borel dependence of the four operators of p.fill on the labels and the input (Section 8), at every parameter set, and Proposition `p.fill` with one choice of kit
constants and of the operators.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The Borel clause of p.fill**: the interior fill, its field operators and the component
fill depend measurably on the labels and the input, at every parameter set. -/
theorem fillBorelSpec_fill (hd : 3 ≤ d) (p : ConstructionParams d) :
    FillBorelSpec p fillPhi (fillL hd) (fillLs hd) fillPhiD := by
  intro n
  refine ⟨fun Ω => ⟨fillPhi_borel p n Ω, fillL_borel hd p n Ω⟩, ?_, fun U hU => ?_⟩
  · have h := fillPhiD_borel p n (U := univ) isOpen_univ
      {a | let D := fillBalls a.1 3.6
        FillHypII p n a.1 D ∧ FillDomPhi D (fun x => a.2 x ())}
      (fun a ha => by
        rw [univ_inter]
        exact ha)
    simpa only [univ_inter] using h
  · exact fillPhiD_borel p n hU.1 _ (fun a ha => ⟨ha.1, ha.2.1⟩)

/-- **Proposition `p.fill`** (Section 8). -/
theorem p_fill (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ (Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ)
      (Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d)
      (ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ), ∀ p,
        FillISpec κ p Φf Lf Lsf ∧ FillIISpec κ p ΦD ∧ FillBorelSpec p Φf Lf Lsf ΦD := by
  obtain ⟨C, R, hC, hR, M, h⟩ := fillSpec_of_thresholds hd
  obtain ⟨Φ, hΦ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := IsotropicDrift.Proofs.KitMisc.exists_partitionProfile d
  let κ : KitConstants d :=
    { mollifier := Φ
      mollifier_spec := hΦ
      partition := π
      partition_spec := hπ
      C := C
      one_le_C := hC
      cStar := 1
      cStar_pos := one_pos
      RStar := R
      RStar_pos := one_pos.trans_le hR
      gStar := 1
      gStar_pos := one_pos
      vStar := 1
      vStar_pos := one_pos
      mThr := M }
  refine ⟨κ, fillPhi, fillL hd, fillLs hd, fillPhiD, fun p => ?_⟩
  obtain ⟨hI, hII⟩ := h κ le_rfl le_rfl (fun _ _ => le_rfl) p
  exact ⟨hI, hII, fillBorelSpec_fill hd p⟩

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Sweep.SweepSpec
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Proofs.KitMisc.Partition

/-!
# Proposition `p.sweep`

Existence of kit constants and skew potentials with the properties of Section 8: choose the
kit constants after the constant `C(d)` of `p_sweep_spec`, with the standing thresholds large
enough for the geometry of `p.enlargement`.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.sweep`** (Section 8). -/
theorem p_sweep (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ SQ SΘ : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ →
      SweepDomain → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d,
      ∀ p, SweepSpec κ p SQ SΘ := by
  obtain ⟨C, hC, hspec⟩ := IsotropicDrift.Proofs.Sweep.p_sweep_spec hd
  obtain ⟨Φ, hΦ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := IsotropicDrift.Proofs.KitMisc.exists_partitionProfile d
  let κ : KitConstants d :=
    { mollifier := Φ
      mollifier_spec := hΦ
      partition := π
      partition_spec := hπ
      C := max C 1
      one_le_C := le_max_right _ _
      cStar := 1
      cStar_pos := one_pos
      RStar := 100000001
      RStar_pos := by norm_num
      gStar := 1
      gStar_pos := one_pos
      vStar := 1
      vStar_pos := one_pos
      mThr := IsotropicDrift.Proofs.Sweep.sweepMThr d }
  exact ⟨κ, _, _, hspec κ (le_max_left _ _) le_rfl (fun _ _ => le_rfl)⟩

end IsotropicDrift.Construction

end

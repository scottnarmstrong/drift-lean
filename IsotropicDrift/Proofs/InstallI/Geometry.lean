/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood

/-!
# Geometry of the new region (Section 13, `p.install`(i))

For an admitted group `γ` and a candidate `α ∈ γ`, the ball `B_{3.5 r̂_α}(x_α)` lies in
`B_{1.26 R_rep}(x_γ)` and `θ_γ = 1` on it, by `(c), (d)` of `d.admission`
(`repair_isolation`, `old_radii`).
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- `B_{3.5 r̂_α}(x_α) ⊆ B_{1.26 R_rep}(x_γ)` and `θ_γ = 1` there (Section 13). -/
theorem install_new_region_geometry (hd : 3 ≤ d) :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, 0 < γ.radius ∧ ∀ α ∈ γ.ancestry,
        eBall α.center (3.5 * (cRad d * α.radius)) ⊆ eBall γ.center (1.26 * γ.radius) ∧
        ∀ x ∈ eBall α.center (3.5 * (cRad d * α.radius)), c.theta n γ x = 1 := by
  refine forParameters_imp₂ (forParameters_imp₂ admission_mergeInputs repair_isolation
    (fun _ h1 h2 => And.intro h1 h2)) old_radii ?_
  intro p ⟨hin, hiso⟩ hold c hc n hn hH hc5 γ hγ
  obtain ⟨_, _, _, hGroup⟩ := hin c hc n hn hH hc5
  obtain ⟨_, _, _, _, hball, hcap⟩ := hiso c hc n hn hH hc5
  have hold' := (hold c hc n hn hH hc5).2
  have hgrp : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
  have hR : 0 < γ.radius := c.install_radius_pos n (by omega) hγ
  refine ⟨hR, fun α hα => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨h4, h5, _⟩ := hball γ hgrp α hα
    have hx' : vecEuclideanNorm (x - α.center) < 3.5 * (cRad d * α.radius) := hx
    have hn0 := vecEuclideanNorm_nonneg (x - α.center)
    have hr : 0 < cRad d * α.radius := by linarith only [hx', hn0]
    have hx4 : x ∈ eBall α.center (4 * (cRad d * α.radius)) := by
      change vecEuclideanNorm (x - α.center) < 4 * (cRad d * α.radius)
      linarith only [hx', hr]
    have h6 := h5 (h4 hx4)
    change vecEuclideanNorm (x - γ.center) ≤ γ.radius at h6
    change vecEuclideanNorm (x - γ.center) < 1.26 * γ.radius
    linarith only [h6, hR]
  · intro x hx
    obtain ⟨hcand, _, _⟩ := RepairCtx.group_ancestor c hGroup hgrp hα
    have hphi := (hold' α hcand).1 x hx
    have hfin : γ.ancestry.Finite := Set.finite_of_encard_le_coe (hcap γ hgrp).2
    unfold RepairCtx.theta
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin,
      Finset.prod_eq_zero (hfin.mem_toFinset.mpr hα) (by rw [hphi, sub_self]), sub_zero]

end IsotropicDrift.Construction

end

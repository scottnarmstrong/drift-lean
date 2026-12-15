/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.SweepInstall.Geometry
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Probability.ContactGeometry

/-!
# Components of `𝒰_t` meeting `B̄` lie in `B_{1.51 R_rep}(x_γ)` (Section 13, last sentence)

A component of `𝒰_t = 𝒲_7` through a point of `B̄_{1.50 R}(x_γ)` has a root `R_D` with
`D ⊆ B_{(1+10√g) R_D.radius}(R_D.center)` (`d.attached`(ii), `p.enlargement`(a)). If the root belongs
to an old label, its radius is `≤ 1.51 C_attach r̃_β` with `r̃_β` tiny compared to `R`; if it belongs
to a new label `α` of a group `γ'`, it is `B_{1.50 r̃_α}(x_α)`, which lies in `W_γ'`; the repair
balls being disjoint, `γ' = γ`.
-/

public section

open PDE Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem ballsSet_dilatedBalls' (p : ConstructionParams d) (n : ℕ)
    (H : Set (Label d)) (i : Fin 8) :
    ballsSet (dilatedBalls p n H i) = wSet n H i := by
  unfold ballsSet dilatedBalls wSet ballsUnion
  ext x
  simp only [mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.toLabel, ⟨B, hB, rfl⟩, hx⟩

private theorem mem_wBalls_seven_top {n : ℕ} {H : Set (Label d)} {B : LBall d}
    (hB : B ∈ wBalls n H 7) (hk : B.label.generation = n + 1) :
    B ∈ newTop n H 1.50 := by
  have htop : ∀ B ∈ newTop n H 1.50, B.label.generation = n + 1 := by
    rintro _ ⟨β, ⟨_, hβ⟩, rfl⟩
    exact hβ
  have h7 : wBalls n H 7 = rebuildPhase n (n + 1) (newTop n H 1.50) (wBalls n H 6) := rfl
  rw [h7, rebuildPhase_eq _ _ _ _ htop] at hB
  rcases hB with hB | ⟨Q, _, hgen, hreb⟩
  · exact hB
  · exact (Nat.lt_irrefl _ (hreb.1 ▸ (hk ▸ hgen))).elim

private theorem mem_closedEBall_of_mem_closure {z y : Vec d} {r : ℝ}
    (h : y ∈ closure (eBall z r)) : vecEuclideanNorm (y - z) ≤ r := by
  have hc : IsClosed {y : Vec d | vecEuclideanNorm (y - z) ≤ r} :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  exact closure_minimal (fun y hy => (show vecEuclideanNorm (y - z) < r from hy).le) hc h

private theorem two_le_cRad' : (2 : ℝ) ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

private theorem sqrt_le_tenth {g : ℝ} (hg : g ≤ 1 / 100) : Real.sqrt g ≤ 1 / 10 := by
  calc Real.sqrt g ≤ Real.sqrt ((1 / 10) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hg])
    _ = 1 / 10 := Real.sqrt_sq (by norm_num)

/-- **The component condition of the inward sweep** (Section 13, last sentence): for an admitted group
`γ`, every component of `𝒰_t = ⋃ B` (the `𝒲_7` balls of `ℋ_t`) through a point of `B̄_{1.50 R}(x_γ)`
lies in `B_{1.51 R}(x_γ)`. -/
theorem sweepInstall_components :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n,
        ∀ x ∈ ballsSet (dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩) ∩
            closure (eBall γ.center (1.50 * γ.radius)),
          connectedComponentIn (ballsSet (dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩)) x ⊆
            eBall γ.center (1.51 * γ.radius) := by
  refine forParameters_imp₂ sweepInstall_geometry sweepInstall_geometry
    (fun p h _ => ?_)
  intro c hc n hn hH hc5 γ hγ x hx
  obtain ⟨hadm, hF, hg, hgeo⟩ := h c hc n hn hH hc5
  obtain ⟨hγpos, -, -, hold, -⟩ := hgeo γ hγ
  have hgeo' := hgeo
  subst p
  rw [ballsSet_dilatedBalls'] at hx ⊢
  obtain ⟨hxW, hxcl⟩ := hx
  have hxγ := mem_closedEBall_of_mem_closure hxcl
  set H := c.nextLabels n with hHdef
  set D := connectedComponentIn (wSet n H 7) x with hD
  have hxD : x ∈ D := mem_connectedComponentIn hxW
  have hDmem : D ∈ components (ballsUnion (wBalls n H 7)) := ⟨x, hxW, rfl⟩
  obtain ⟨hatt⟩ : Nonempty (IsAttachedUnion c.p.S H (varthetaD d) (wBalls n H 7)) :=
    ⟨(hF.attached 7)⟩
  obtain ⟨⟨R, hR, -⟩, hDsub⟩ := (hatt.2.2.1 D hDmem)
  have hDsub' := hDsub R hR
  have hbd := hF.bounds 7 R hR.1
  have hsq := sqrt_le_tenth hg
  have hcoef : 1 + 10 * Real.sqrt (gHole c.p.S) ≤ 2 := by linarith only [hsq]
  have hRrad : 0 ≤ R.radius := (hF.radius_pos 7 R hR.1).le
  rcases hbd.label_mem with hold' | ⟨γ', hγ', α, hα, hlab⟩
  · -- old root
    intro y hy
    have hρ : (1 + 10 * Real.sqrt (gHole c.p.S)) * R.radius ≤ 2 * (1.51 * cAttach d * R.label.radius) :=
      mul_le_mul hcoef hbd.radius_upper hRrad (by norm_num)
    have hlab := hold R.label hold'
    have hxR : vecEuclideanNorm (x - R.center) < (1 + 10 * Real.sqrt (gHole c.p.S)) * R.radius :=
      hDsub' hxD
    have hyR : vecEuclideanNorm (y - R.center) < (1 + 10 * Real.sqrt (gHole c.p.S)) * R.radius :=
      hDsub' hy
    have h1 := vecEuclideanNorm_add_le (y - R.center) (R.center - x)
    have h2 := vecEuclideanNorm_add_le (y - x) (x - γ.center)
    rw [sub_add_sub_cancel] at h1 h2
    rw [vecEuclideanNorm_sub_comm R.center x] at h1
    change vecEuclideanNorm (y - γ.center) < 1.51 * γ.radius
    have hc0 : 0 ≤ cAttach d * R.label.radius := by
      have := enlargement_cAttach_one_le d
      have := (hH.1.1 R.label hold').1.le
      positivity
    nlinarith only [h1, h2, hxR, hyR, hρ, hlab, hxγ, hc0, hγpos]
  · -- new root, belonging to a new label of the admitted group `γ'`
    have hgen : R.label.generation = n + 1 := by rw [hlab]
    have htop := mem_wBalls_seven_top hR.1 hgen
    obtain ⟨β, -, hβ⟩ := htop
    have hl : β = R.label := congrArg LBall.label hβ
    have hcen : β.center = R.center := congrArg LBall.center hβ
    have hr : 1.50 * β.radius = R.radius := congrArg LBall.radius hβ
    have hcenter : R.center = α.center := by
      rw [← hcen, hl, hlab]
    have hrad : R.radius = 1.50 * α.radius := by
      rw [← hr, hl, hlab]
    obtain ⟨hγ'pos, -, -, -, hball, -⟩ := hgeo' γ' hγ'
    have hαpos : 0 < α.radius := by
      have := hF.radius_pos 7 R hR.1
      rw [hrad] at this
      linarith only [this]
    have hDα : D ⊆ closedEBall γ'.center γ'.radius := by
      intro y hy
      have hyR := hDsub' hy
      have hcRad := two_le_cRad' (d := d)
      have hyα : y ∈ eBall α.center (4 * (cRad d * α.radius)) := by
        change vecEuclideanNorm (y - α.center) < _
        rw [hcenter, hrad] at hyR
        have hyR : vecEuclideanNorm (y - α.center) < _ := hyR
        have h1 : (1 + 10 * Real.sqrt (gHole c.p.S)) * (1.50 * α.radius) ≤ 2 * (1.50 * α.radius) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        have h2 : 3 * α.radius ≤ 4 * (cRad d * α.radius) := by nlinarith only [hcRad, hαpos]
        linarith only [hyR, h1, h2]
      exact hball α hα hyα
    have hxγ' : x ∈ repairBall γ' := by
      have := hDα hxD
      change vecEuclideanNorm (x - γ'.center) < 2 * γ'.radius
      have : vecEuclideanNorm (x - γ'.center) ≤ γ'.radius := this
      linarith only [this, hγ'pos]
    have hxγ2 : x ∈ repairBall γ := by
      change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
      linarith only [hxγ, hγpos]
    have hγeq : γ' = γ := by
      by_contra hne
      exact Set.disjoint_left.mp (c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n
        hγ'.2.1 hγ.2.1 hne) hxγ' hxγ2
    subst hγeq
    intro y hy
    have : vecEuclideanNorm (y - γ'.center) ≤ γ'.radius := hDα hy
    change vecEuclideanNorm (y - γ'.center) < 1.51 * γ'.radius
    linarith only [this, hγ'pos]

end IsotropicDrift.Construction

end

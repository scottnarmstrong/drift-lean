/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasMass.RunLocal
public import IsotropicDrift.Proofs.UpdateMeasMass.CellDet
public import IsotropicDrift.Proofs.UpdateMeasMass.FillLocal
public import IsotropicDrift.Proofs.UpdateMeasMass.Window
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UpdateCleanCell.Excess

/-!
# The cell mass is determined by the realization on `x_W + 0.4 D_ν □₀` (Section 11)

Two realizations of the realization space which agree almost everywhere through level `m_n` on a
window containing the enlargements of the data read by `Y_W` have the same cell masses: they have
the same mask on `2W`, the same coefficient, labels near `2W` and hence free fill, and the same
residual `f_ν` on `B_{3s}(x_W)`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ}

/-- A label whose `3.6`-ball meets the tripled cell is centred in `x_W + 8H □₀`. -/
theorem center_mem_of_ball_meets {xW : Vec d} {H : ℝ} {β : Label d}
    (hρ : 3.6 * (cRad d * β.radius) ≤ H)
    (h : (eBall β.center (3.6 * (cRad d * β.radius)) ∩ cube xW (3 * (2 * H))).Nonempty) :
    β.center ∈ cube xW (8 * H) := by
  obtain ⟨z, hzb, hzc⟩ := h
  intro i _
  have h1 : ‖z - β.center‖ < 3.6 * (cRad d * β.radius) :=
    lt_of_le_of_lt (norm_le_vecEuclideanNorm _) hzb
  have h2 : |z i - β.center i| ≤ ‖z - β.center‖ := by
    have := norm_le_pi_norm (z - β.center) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have h3 := hzc i (mem_univ i)
  have h4 := abs_le.1 (h2.trans h1.le)
  have h5 := h3.1
  have h6 := h3.2
  simp only at h5 h6 ⊢
  constructor <;> linarith only [h4.1, h4.2, h5, h6, hρ, h1]

/-- The data of the cell which the mass reads lie in the window `V`, and the window is read through
the update data. -/
theorem cellMass_transfer_of_agree {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (F : SubLocScales κ p kit) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {run : Run d} {n ν : ℕ} (hd : 0 < d)
    (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    {π : Vec d → ℝ} (hπ : PartitionSpec π) (hkit : kit.partition = π)
    (hgeo : ∀ (xW : Vec d) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      (∀ β ∈ H, 0 < cRad d * β.radius ∧ cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6) ∧
        fillComponents H (cube xW (2 * p.rShifted (n + 1))) ⊆
          cube xW (3 * (2 * p.rShifted (n + 1))))
    (hfdet : ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ν ≤ nSub d →
      ∀ ω ω' : RealSpace d p.Lam,
        SubLocRealAgree (p.S.m n) (thicken (subLocReach p n ν +
          1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n) U) ω.1 ω'.1 →
        ∀ᵐ x ∂(volume.restrict U), run.subResid n ω.1 ν x = run.subResid n ω'.1 ν x)
    (hν : ν ≤ nSub d) (xW : Vec d)
    (hscale : Real.sqrt d * p.rShifted (n + 1) ≤ 3 * substepScale p n ν)
    {V : Set (Vec d)}
    (hV1 : thicken (30 * p.S.r n) (thicken (subLocMaskReach p n)
      (cube xW (8 * p.rShifted (n + 1)))) ⊆ V)
    (hV2 : thicken (subLocReach p n ν +
      1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n)
      (eBall xW (3 * substepScale p n ν)) ⊆ V)
    (ω ω' : RealSpace d p.Lam) (hag : SubLocRealAgree (p.S.m n) V ω.1 ω'.1)
    {Y : Vec d}
    (h : IsCellMass p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n)
      (run.state n ω.1) ω.1 (run.subResid n ω.1 ν) xW Y) :
    IsCellMass p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω'.1).mask n)
      (run.state n ω'.1) ω'.1 (run.subResid n ω'.1 ν) xW Y := by
  classical
  set H := p.rShifted (n + 1) with hHdef
  have hHpos : 0 < H := rShifted_pos p (n + 1)
  obtain ⟨hm, hr, hr0⟩ := subLoc_scale_mono_upTo p
  -- the open bounded set `W` and the agreement below the update
  set W : Set (Vec d) := cube xW (8 * H) with hW
  have hWo : IsOpen W := Foundations.PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded W :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW (8 * H)).isBoundedDomain.isBounded
  have hMo : IsOpen (thicken (subLocMaskReach p n) W) := subLoc_isOpen_thicken _ hWo
  have hAB := subLoc_agreeBelow_of_realAgree_upTo hRun hInd (ω := ω) (ω' := ω') hMo
    (subLoc_isBounded_thicken _ hWb) (hm n) (hr n) hr0 (hag.mono hV1 le_rfl)
  have hdata := (F.data_of_agreeBelow_upTo hRun hInd ω.2 ω'.2 hWo hAB).1
  have hcubeW : cube xW (2 * H) ⊆ W := UpdateCleanCell.cube_mono_side (by linarith only [hHpos])
  have hmeasC : MeasurableSet (cube xW (2 * H)) :=
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  obtain ⟨hrad, hA⟩ := hgeo xW _ ((hInd n le_rfl).h2 ω.1 ω.2).1
  obtain ⟨hrad', hA'⟩ := hgeo xW _ ((hInd n le_rfl).h2 ω'.1 ω'.2).1
  have hρ : ∀ (G : Set (Label d)), (∀ β ∈ G, 0 < cRad d * β.radius ∧
      cRad d * β.radius ≤ H / 10 ^ 6) → ∀ β ∈ G, 3.6 * (cRad d * β.radius) ≤ H := by
    intro G hG β hβ
    have := (hG β hβ).2
    have h6 : H / 10 ^ 6 ≤ H := div_le_self hHpos.le (by norm_num)
    linarith only [this, h6, hHpos]
  have hfill : ∀ j : Fin d, freeFill kit (run.state n ω.1).labels xW (2 * H) (fun y => y j) =
      freeFill kit (run.state n ω'.1).labels xW (2 * H) (fun y => y j) := fun j =>
    freeFill_eq_of_agree kit (V := W) (fun y => y j) hA hA'
      (fun β hβ => by
        rcases hβ with hβ | hβ
        · exact mul_pos (by norm_num) (hrad β hβ).1
        · exact mul_pos (by norm_num) (hrad' β hβ).1)
      (fun β hβ hne => by
        rcases hβ with hβ | hβ
        · exact center_mem_of_ball_meets (hρ _ hrad β hβ) hne
        · exact center_mem_of_ball_meets (hρ _ hrad' β hβ) hne)
      (fun β hβ => hdata.labels β hβ)
  have hBo : IsOpen (eBall xW (3 * substepScale p n ν)) := isOpen_eBall _ _
  have hfB := hfdet _ hBo (Foundations.MeasFields.isBounded_eBall _ _) hν ω ω' (hag.mono hV2 le_rfl)
  have hcb : cube xW (2 * H) ⊆ eBall xW (3 * substepScale p n ν) :=
    cube_subset_eBall xW hd hHpos hscale
  exact isCellMass_transfer p kit hπ hkit n ν hHpos
    (fun x hx => hdata.mask x (hcubeW hx)) hfB
    (ae_restrict_of_ae_restrict_of_subset hcb hfB)
    ((ae_restrict_iff' hmeasC).2 (hdata.coeff.mono fun x hx hxc => hx (hcubeW hxc))) hfill h

theorem cellMass_eq_of_agree {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (F : SubLocScales κ p kit) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Realization d} {run : Run d} {n ν : ℕ} (hd : 0 < d)
    (hRun : IsRunUpTo p kit P X run n)
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    {π : Vec d → ℝ} (hπ : PartitionSpec π) (hkit : kit.partition = π)
    (hgeo : ∀ (xW : Vec d) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      (∀ β ∈ H, 0 < cRad d * β.radius ∧ cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6) ∧
        fillComponents H (cube xW (2 * p.rShifted (n + 1))) ⊆
          cube xW (3 * (2 * p.rShifted (n + 1))))
    (hfdet : ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ν ≤ nSub d →
      ∀ ω ω' : RealSpace d p.Lam,
        SubLocRealAgree (p.S.m n) (thicken (subLocReach p n ν +
          1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n) U) ω.1 ω'.1 →
        ∀ᵐ x ∂(volume.restrict U), run.subResid n ω.1 ν x = run.subResid n ω'.1 ν x)
    (hν : ν ≤ nSub d) (xW : Vec d)
    (hscale : Real.sqrt d * p.rShifted (n + 1) ≤ 3 * substepScale p n ν)
    {V : Set (Vec d)}
    (hV1 : thicken (30 * p.S.r n) (thicken (subLocMaskReach p n)
      (cube xW (8 * p.rShifted (n + 1)))) ⊆ V)
    (hV2 : thicken (subLocReach p n ν +
      1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n)
      (eBall xW (3 * substepScale p n ν)) ⊆ V)
    (ω ω' : RealSpace d p.Lam) (hag : SubLocRealAgree (p.S.m n) V ω.1 ω'.1)
    (hsolu : ∀ (ω : RealSpace d p.Lam), ∀ (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d)
      (u' : Vec d → ℝ) (Du' : Vec d → Vec d),
      IsCellSolution p kit n (run.state n ω.1) ω.1 xW j u Du →
      IsCellSolution p kit n (run.state n ω.1) ω.1 xW j u' Du' →
      Du =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] Du')
    {Y Y' : Vec d}
    (h : IsCellMass p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n)
      (run.state n ω.1) ω.1 (run.subResid n ω.1 ν) xW Y)
    (h' : IsCellMass p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω'.1).mask n)
      (run.state n ω'.1) ω'.1 (run.subResid n ω'.1 ν) xW Y') : Y = Y' :=
  UpdateD.isCellMass_unique p kit hπ hkit n ν _ _ ω'.1 _ xW (UpdateConcentration.rShifted_pos p (n + 1))
    (hsolu ω')
    (cellMass_transfer_of_agree F hd hRun hInd hπ hkit hgeo hfdet hν xW hscale hV1 hV2 ω ω' hag h) h'

end IsotropicDrift.Proofs.UpdateMeasMass

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
import IsotropicDrift.Proofs.RecordsBorelInstall.Windows

/-!
# Almost everywhere invariance of the inward input of `p.sweep` (Section 8, Section 13)

If `J` is an admissible input of `p.sweep` on the inward domain `B'` with its canonical active union
and `J' = J` almost everywhere on `B'`, then `J'` is admissible with the same active union
(`activeUnion_inward_congr`).  The skew primitive `𝐏_γ` is then determined almost everywhere on
`B` by the class of the current `𝐉_γ` on `B'` (`p.sweep`(iv)).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction PDE
open scoped ENNReal

variable {d : ℕ}

/-- The canonical active union of the inward domain depends on `J` only through its class on `B'`,
if the components of `V` meeting `closure B` lie in `B'`. -/
theorem recInst_activeUnion_inward_congr {Us Vs : Set (Label d)} {z : Vec d} {R R' : ℝ}
    {J J' : Vec d → Vec d}
    (hcomponent : ∀ x ∈ ballsSet Vs ∩ closure (eBall z R),
      connectedComponentIn (ballsSet Vs) x ⊆ eBall z R')
    (hJ : J =ᵐ[volume.restrict (eBall z R')] J') :
    activeUnion Us Vs z R (.inward R') J = activeUnion Us Vs z R (.inward R') J' := by
  let V := ballsSet (sweepRelevantBalls z R (.inward R') Vs)
  have hsub : V ⊆ ballsSet Vs := by
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ.1, hxβ⟩
  have heq (x : Vec d) (hx : x ∈ V ∩ closure (eBall z R)) :
      (∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)) =
      ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
        ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d) := by
    have hc := (connectedComponentIn_mono x hsub).trans (hcomponent x ⟨hsub hx.1, hx.2⟩)
    apply lintegral_congr_ae
    have hj : J =ᵐ[volume.restrict (ballsSet Us ∩ connectedComponentIn V x)] J' :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right.trans hc)) hJ
    exact hj.mono fun _ hy => congrArg (fun v => ENNReal.ofReal (vecEuclideanNorm v) ^ (2 * d)) hy
  have hactive : {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J y)) ^ (2 * d)} =
      {x ∈ V ∩ closure (eBall z R) | 0 < ∫⁻ y in ballsSet Us ∩
      connectedComponentIn V x, ENNReal.ofReal (vecEuclideanNorm (J' y)) ^ (2 * d)} := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, heq x hx ▸ h⟩, fun ⟨hx, h⟩ => ⟨hx, (heq x hx).symm ▸ h⟩⟩
  change (⋃ x ∈ _, connectedComponentIn V x) = ⋃ x ∈ _, connectedComponentIn V x
  rw [hactive]

/-- `IsDivFreeOn` depends only on the class of the field on the set. -/
private theorem recInst_isDivFreeOn_congr {S : Set (Vec d)} {J J' : Vec d → Vec d}
    (h : IsDivFreeOn S J) (hJ : J =ᵐ[volume.restrict S] J') : IsDivFreeOn S J' := by
  refine ⟨LocallyIntegrableOn.congr hJ h.1, fun φ hφ hc hs => ?_⟩
  rw [← h.2 φ hφ hc hs]
  refine integral_congr_ae ?_
  filter_upwards [hJ] with x hx
  rw [hx]

/-- **The inward input of `p.sweep` is invariant under almost everywhere changes of `J` on `B'`.** -/
theorem recInst_sweepInput_inward_congr {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ R' : ℝ}
    {J J' : Vec d → Vec d}
    (h : SweepInput Us Vs x₀ ρ (.inward R') (activeUnion Us Vs x₀ ρ (.inward R') J) J)
    (hJ : J =ᵐ[volume.restrict (eBall x₀ R')] J') :
    SweepInput Us Vs x₀ ρ (.inward R') (activeUnion Us Vs x₀ ρ (.inward R') J') J' := by
  obtain ⟨⟨hρ, hmem, hdiv, hρR, hcomp⟩, hact, -⟩ := h
  have hsetB : MeasurableSet (eBall x₀ R') := (recInst_isOpen_eBall _ _).measurableSet
  have hU : activeUnion Us Vs x₀ ρ (.inward R') J = activeUnion Us Vs x₀ ρ (.inward R') J' :=
    recInst_activeUnion_inward_congr hcomp hJ
  have hmem' : VecMemLp (2 * d : ℕ) (sweepBprime x₀ (.inward R')) J' :=
    fun i => (hmem i).ae_eq (hJ.mono fun x hx => by rw [hx])
  refine ⟨⟨hρ, hmem', recInst_isDivFreeOn_congr hdiv hJ, hρR, hcomp⟩, ?_, fun h => SweepDomain.noConfusion h⟩
  obtain ⟨F, hF1, hF2, hVA⟩ := hact
  refine ⟨F, hF1, fun x hx hxa => hF2 x hx ?_, hU ▸ hVA⟩
  obtain ⟨y, hy, hysub, hpos⟩ := hxa
  refine ⟨y, hy, hysub, ?_⟩
  have hCsub : connectedComponentIn (ballsSet Vs) x ⊆ eBall x₀ R' := hcomp x hx
  have hae : ∀ᵐ z ∂(volume : Measure (Vec d)), z ∈ eBall x₀ R' → J z = J' z :=
    (ae_restrict_iff' hsetB).1 hJ
  have hset : {z | z ∈ connectedComponentIn (ballsSet Us) y ∧ J z ≠ 0} =ᵐ[volume]
      {z | z ∈ connectedComponentIn (ballsSet Us) y ∧ J' z ≠ 0} := by
    filter_upwards [hae] with z hz
    have hzC : z ∈ connectedComponentIn (ballsSet Us) y →  z ∈ eBall x₀ R' := fun hzy =>
      hCsub (hysub hzy)
    change (z ∈ connectedComponentIn (ballsSet Us) y ∧ J z ≠ 0) =
      (z ∈ connectedComponentIn (ballsSet Us) y ∧ J' z ≠ 0)
    by_cases hzy : z ∈ connectedComponentIn (ballsSet Us) y
    · rw [hz (hzC hzy)]
    · simp [hzy]
  rw [measure_congr hset]
  exact hpos

end IsotropicDrift.Proofs.RecordsBorelInstall

end

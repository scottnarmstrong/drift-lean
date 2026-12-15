/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RecordsLocalFields.Cutoffs
import IsotropicDrift.Proofs.RecordsLocal.LocalSearch
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords

/-!
# The sweep primitives `𝐏_γ` near `U` (Section 13)

The balls of `𝒱^new_t` and `𝒰_t` meeting `B_{1.8 R_rep}(x_γ)` depend on the labels near it
(Proposition `p.enlargement`(d)), and so does the canonical active union of Proposition `p.sweep`.
By the locality clause of `p.sweep`(iv), the sweep primitives of two witnesses whose currents agree
a.e. on `B_{1.8 R_rep}(x_γ)` agree a.e. on `B_{1.50 R_rep}(x_γ)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Equal families of labelled balls meeting `E` give equal families of labels meeting `E`. -/
private theorem reclocF_labelsMeeting_toLabel {E : Set (PDE.Vec d)} {W W' : Set (LBall d)}
    (h : ballsMeeting E W = ballsMeeting E W') :
    labelsMeeting E (LBall.toLabel '' W) = labelsMeeting E (LBall.toLabel '' W') := by
  have key {W W' : Set (LBall d)} (h : ballsMeeting E W = ballsMeeting E W') :
      labelsMeeting E (LBall.toLabel '' W) ⊆ labelsMeeting E (LBall.toLabel '' W') := by
    rintro β ⟨⟨B, hB, rfl⟩, hm⟩
    have hB' : B ∈ ballsMeeting E W := ⟨hB, hm⟩
    rw [h] at hB'
    exact ⟨⟨B, hB'.1, rfl⟩, hm⟩
  exact Subset.antisymm (key h) (key h.symm)

/-- A union of balls, restricted to a set `C ⊆ E`, only sees the balls meeting `E`. -/
private theorem reclocF_ballsSet_inter {E C : Set (PDE.Vec d)} {Bs Bs' : Set (Label d)}
    (h : labelsMeeting E Bs = labelsMeeting E Bs') (hC : C ⊆ E) :
    ballsSet Bs ∩ C = ballsSet Bs' ∩ C := by
  have key {Bs Bs' : Set (Label d)} (h : labelsMeeting E Bs = labelsMeeting E Bs') :
      ballsSet Bs ∩ C ⊆ ballsSet Bs' ∩ C := by
    rintro y ⟨hy, hyC⟩
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    have hβ' : β ∈ labelsMeeting E Bs := ⟨hβ, y, hyβ, hC hyC⟩
    rw [h] at hβ'
    exact ⟨mem_iUnion₂.mpr ⟨β, hβ'.1, hyβ⟩, hyC⟩
  exact Subset.antisymm (key h) (key h.symm)

/-- The canonical active union of the inward case depends only on the balls meeting `B'` and on
the values of the current a.e. on `B'`, when the components of `V` through `closure B` lie in `B'`
(Section 8). -/
theorem reclocF_activeUnion_congr {Us Us' Vs Vs' : Set (Label d)} {x₀ : PDE.Vec d} {ρ ρ' : ℝ}
    (hU : sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Us =
      sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Us')
    (hV : sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Vs =
      sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Vs')
    (hcomp : ∀ x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ),
      connectedComponentIn (ballsSet Vs) x ⊆ eBall x₀ ρ')
    {J J' : PDE.Vec d → PDE.Vec d} (hJ : ∀ᵐ x ∂volume.restrict (eBall x₀ ρ'), J x = J' x) :
    activeUnion Us Vs x₀ ρ (SweepDomain.inward ρ') J =
      activeUnion Us' Vs' x₀ ρ (SweepDomain.inward ρ') J' := by
  unfold activeUnion
  dsimp only
  rw [← hV]
  set V := ballsSet (sweepRelevantBalls x₀ ρ (SweepDomain.inward ρ') Vs) with hVdef
  have hsub : V ⊆ ballsSet Vs := by
    intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨β, hβ.1, hyβ⟩
  have hint (x : PDE.Vec d) (hx : x ∈ V ∩ closure (eBall x₀ ρ)) :
      (∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
          ENNReal.ofReal (PDE.vecEuclideanNorm (J y)) ^ (2 * d)) =
        ∫⁻ y in ballsSet Us' ∩ connectedComponentIn V x,
          ENNReal.ofReal (PDE.vecEuclideanNorm (J' y)) ^ (2 * d) := by
    have hC : connectedComponentIn V x ⊆ eBall x₀ ρ' :=
      (connectedComponentIn_mono x hsub).trans (hcomp x ⟨hsub hx.1, hx.2⟩)
    have hset : ballsSet Us ∩ connectedComponentIn V x =
        ballsSet Us' ∩ connectedComponentIn V x := reclocF_ballsSet_inter hU hC
    rw [← hset]
    refine lintegral_congr_ae ?_
    refine (ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hC) hJ).mono ?_
    intro y hy
    simp only [hy]
  have hidx : {x | x ∈ V ∩ closure (eBall x₀ ρ) ∧ 0 <
        ∫⁻ y in ballsSet Us ∩ connectedComponentIn V x,
          ENNReal.ofReal (PDE.vecEuclideanNorm (J y)) ^ (2 * d)} =
      {x | x ∈ V ∩ closure (eBall x₀ ρ) ∧ 0 <
        ∫⁻ y in ballsSet Us' ∩ connectedComponentIn V x,
          ENNReal.ofReal (PDE.vecEuclideanNorm (J' y)) ^ (2 * d)} := by
    ext x
    exact and_congr_right fun hx => by rw [hint x hx]
  rw [hidx]

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

/-- The balls of `𝒲_i` on `ℋ_t` relevant for the sweep of a group meeting `U` are the same for
both histories (`p.enlargement`(d), Section 13). -/
theorem reclocF_relevantBalls_eq (hn : 8 ≤ n)
    (henl : ∀ (H : Set (Label d)), IsAdmissibleHierarchy c.p.S (n + 1) H →
      ∀ H' : Set (Label d), IsAdmissibleHierarchy c.p.S (n + 1) H' →
      10000 * c.p.S.r n ≤ c.p.S.r (n + 1) → ∀ E : Set (PDE.Vec d),
      (∀ z ∈ E, ∀ β : Label d, PDE.vecEuclideanNorm (β.center - z) ≤ 0.45 * c.p.S.r (n + 1) →
        (β ∈ H ↔ β ∈ H')) →
      ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i))
    (hadm : IsAdmissibleHierarchy c.p.S (n + 1) (c.nextLabels n))
    (hadm' : IsAdmissibleHierarchy c.p.S (n + 1) (c'.nextLabels n))
    {γ : GroupBall d} (hγ : γ ∈ c.groups (c.activeAfter n) n)
    (hm : (repairBall γ ∩ U).Nonempty) (i : Fin 8) :
    sweepRelevantBalls γ.center (1.50 * γ.radius) (SweepDomain.inward (1.8 * γ.radius))
        (dilatedBalls c.p n (c.nextLabels n) i) =
      sweepRelevantBalls γ.center (1.50 * γ.radius) (SweepDomain.inward (1.8 * γ.radius))
        (dilatedBalls c'.p n (c'.nextLabels n) i) := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have h0 := ((A.sizes hn).2.2 γ hγ).1
  have hsep : 10000 * c.p.S.r n ≤ c.p.S.r (n + 1) :=
    A.scales.ten_thousand_le n (lt_of_lt_of_le (by norm_num) A.dim)
  refine reclocF_labelsMeeting_toLabel (henl _ hadm _ hadm' hsep
    (eBall γ.center (1.8 * γ.radius)) (fun z hz β hβ => ?_) i)
  have hzB : z ∈ repairBall γ := by
    have h1 : PDE.vecEuclideanNorm (z - γ.center) < 1.8 * γ.radius := hz
    change PDE.vecEuclideanNorm (z - γ.center) < 2 * γ.radius
    linarith only [h1, h0]
  have hzn := A.reclocF_repairBall_near hn hγ hm hzB
  have hβn : RecNear U (0.49 * c.p.S.r (n + 1)) β.center :=
    hzn.step hβ (by linarith only [hT])
  constructor
  · intro h
    exact A.reclocF_nextLabels_mem h hβn
  · intro h
    refine A.symm.reclocF_nextLabels_mem h ?_
    rwa [A.radius_eq]

end RecordsAgree

end IsotropicDrift.Construction

end

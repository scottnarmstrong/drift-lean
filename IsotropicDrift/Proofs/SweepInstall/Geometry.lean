/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.Sweep.PairFacts
import IsotropicDrift.Proofs.SweepInstall.QuotientFar
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Repair.InputScales

/-!
# Geometry of the repair groups used by the inward sweep (Section 13)

For an admitted group `γ`: positive radius, every old label is tiny compared to `R_rep`, far points are
at quotient distance about the Euclidean one, and the balls `B_{4 r̂_α}(x_α)` of its candidates lie in
`B̄_{R_rep}(x_γ)`. The hierarchy `ℋ_t` is admissible and carries the geometry facts of `p.sweep`.
Inputs: `repair_sizes`, `repair_isolation`, `old_radii`, `new_generation` and `d.attached`.
-/

public section

open PDE Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem forParameters_of_sepThreshold {Ψ : ConstructionParams d → Prop} (R : ℝ)
    (h : ∀ (K : DimensionalConstants d) (E : ExtraConstants d) (α : ℝ), R ≤ K.rSep → 1 < α →
      α ≤ d / 2 → ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ η Lam : ℝ, 1 ≤ Lam →
        Lam ≤ 1 + η → Ψ ⟨K, E, α, S, η, Lam⟩) : ForParameters Ψ := by
  unfold ForParameters EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop R] with rSep hrSep
  iterate 5
    apply Eventually.of_forall
    intro
  intro K _ _ hK _ _ E _ _ _ α hα hd
  obtain ⟨M, hM⟩ := h K E α (hK ▸ hrSep) hα hd
  filter_upwards [eventually_ge_atTop M] with m hm
  apply Eventually.of_forall
  intro η S hS Lam hLam hLamη
  exact hM S (hS ▸ hm) η Lam hLam hLamη

private theorem two_le_cRad' : (2 : ℝ) ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

private theorem cRad_nonneg' : 0 ≤ cRad d := (by norm_num : (0 : ℝ) ≤ 2).trans two_le_cRad'

/-- Scale thresholds used in this file. -/
private theorem sweepInstall_scales :
    ForParameters fun (p : ConstructionParams d) =>
      3 ≤ d ∧ gHole p.S ≤ 1 / 100 ∧
      (∀ n : ℕ, 4000 * cAttach d ≤ p.S.r n ^ (0.25 * p.K.tau p.α)) ∧
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S (n + 1) H →
        SweepPairFacts p.S n H) ∧
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ (z x : Vec d) (s : ℝ),
        (∀ β ∈ H, 4000 * (cRad d * β.radius) ≤ s) → s ≤ vecEuclideanNorm (x - z) →
        0.99 * vecEuclideanNorm (x - z) ≤ quotientDistBalls
          ((fun β : Label d => (β.center, (4 * cRad d) * β.radius)) '' H) x z := by
  apply forParameters_of_sepThreshold (100000002 * (2 * cRad d * cAttach d))
  intro K E α hSep hα hαd
  have hd := repair_dim_ge_three hα hαd
  have ht := K.tau_pos hα
  have hA : 0 ≤ 2 * cRad d * cAttach d := by
    have := enlargement_cAttach_one_le d
    have := cRad_nonneg' (d := d)
    positivity
  obtain ⟨M₁, h₁⟩ := sweepPairFacts_threshold hd hSep hα
  obtain ⟨M₂, h₂⟩ := enlargement_gHole_threshold (K := K) hα (ε := 1 / 100) (by norm_num)
  obtain ⟨M₃, h₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (4000 * cAttach d)
    (show 0 < 0.25 * K.tau α by positivity)
  obtain ⟨M₄, h₄⟩ := quotientFar_threshold (K := K) hd hα (by linarith only [hSep, hA])
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun S hS η Lam _ _ => ?_⟩
  obtain ⟨hS₁, hS₂, hS₃, hS₄⟩ : M₁ ≤ S.mBase ∧ M₂ ≤ S.mBase ∧ M₃ ≤ S.mBase ∧ M₄ ≤ S.mBase := by
    simpa only [max_le_iff, and_assoc] using hS
  exact ⟨hd, h₂ S hS₂, h₃ S hS₃, fun n H hH => h₁ S hS₁ n H hH, h₄ S hS₄⟩

/-- **Geometry of the repair groups for the inward sweep** (Section 13; from `repair_sizes`,
`repair_isolation`, `old_radii`, `new_generation`, `d.attached`). -/
theorem sweepInstall_geometry :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) ∧
      SweepPairFacts p.S n (c.nextLabels n) ∧ gHole p.S ≤ 1 / 100 ∧
      ∀ γ ∈ c.admitted n, 0 < γ.radius ∧ γ.ancestry.Nonempty ∧
        (∀ x, 1.49 * γ.radius ≤ vecEuclideanNorm (x - γ.center) →
          0.99 * vecEuclideanNorm (x - γ.center) ≤ distN c.p (c.st n).labels x γ.center) ∧
        (∀ β ∈ (c.st n).labels, 9 * (cAttach d * β.radius) ≤ 0.01 * γ.radius) ∧
        (∀ α ∈ γ.ancestry,
          eBall α.center (4 * (cRad d * α.radius)) ⊆ closedEBall γ.center γ.radius) ∧
        γ.ancestry.Finite ∧ ∀ α ∈ γ.ancestry, 0 < α.radius := by
  refine forParameters_imp₂ (forParameters_imp₂ repair_sizes repair_isolation
    (fun _ => And.intro)) (forParameters_imp₂ (forParameters_imp₂ old_radii new_generation
    (fun _ => And.intro)) sweepInstall_scales (fun _ => And.intro)) ?_
  intro p ⟨hsizes, hisol⟩ ⟨⟨hold, hnew⟩, hd, hg, hc₄, hpair, hfar⟩ c hc n hn hH hc5
  obtain ⟨_, hsizeCand, hsizeGroup⟩ := hsizes c hc n hn hH hc5
  obtain ⟨_, _, _, _, hball, hcount⟩ := hisol c hc n hn hH hc5
  obtain ⟨hold₁, _⟩ := hold c hc n hn hH hc5
  obtain ⟨hadm, -, -⟩ := hnew c hc n hn hH hc5
  subst p
  refine ⟨hadm, hpair _ _ hadm, hg, fun γ hγ => ?_⟩
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  have hr := hierarchy_radius_pos c.p.S n
  have hr1 := hierarchy_radius_one_le c.p.S n
  have ht := c.p.K.tau_pos c.p.S.one_lt_alpha
  obtain ⟨hcand, -, hrec⟩ := contactGroup_candidate_data hγ
  obtain ⟨q, ⟨co, hco, -⟩, -⟩ := hrec
  obtain ⟨α₀, hα₀, -⟩ := mem_iUnion₂.mp hco
  have hgs := hsizeGroup γ hγ.2.1
  have hγpos : 0 < γ.radius :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) (hgs.1.trans hgs.2.1)
  have hαle (α : CandBall d) (hα : α ∈ γ.ancestry) : α.radius ≤ γ.radius := by
    refine ((hsizeCand α (hcand α hα).1).2.1.trans ?_).trans (hgs.1.trans hgs.2.1)
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [ht])
  have hsmall (β : Label d) (hβ : β ∈ (c.st n).labels) :
      cRad d * β.radius ≤ r ^ (-(0.25 * τ)) * γ.radius :=
    ((hold₁ β hβ α₀ (hcand α₀ hα₀).1).1.trans (hold₁ β hβ α₀ (hcand α₀ hα₀).1).2).trans
      (mul_le_mul_of_nonneg_left (hαle α₀ hα₀) (Real.rpow_nonneg hr.le _))
  have hrinv : 4000 * cAttach d * r ^ (-(0.25 * τ)) ≤ 1 := by
    calc
      _ ≤ r ^ (0.25 * τ) * r ^ (-(0.25 * τ)) :=
        mul_le_mul_of_nonneg_right (hc₄ n) (Real.rpow_nonneg hr.le _)
      _ = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hrinv₀ : 0 ≤ r ^ (-(0.25 * τ)) := Real.rpow_nonneg hr.le _
  have hAt := enlargement_cAttach_one_le d
  have hRad := two_le_cRad' (d := d)
  have hβ₀ (β : Label d) (hβ : β ∈ (c.st n).labels) : 0 ≤ β.radius := (hH.1.1 β hβ).1.le
  have h4000 (β : Label d) (hβ : β ∈ (c.st n).labels) :
      4000 * (cRad d * β.radius) ≤ 1.49 * γ.radius := by
    have h1 : 4000 * (cRad d * β.radius) ≤ 4000 * (r ^ (-(0.25 * τ)) * γ.radius) :=
      mul_le_mul_of_nonneg_left (hsmall β hβ) (by norm_num)
    have h2 : 4000 * r ^ (-(0.25 * τ)) ≤ 1 := by
      have : 4000 * r ^ (-(0.25 * τ)) ≤ 4000 * cAttach d * r ^ (-(0.25 * τ)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hAt) hrinv₀
      linarith only [this, hrinv]
    nlinarith only [h1, h2, hγpos]
  refine ⟨hγpos, ⟨α₀, hα₀⟩, fun x hx => ?_, fun β hβ => ?_, fun α hα => ?_,
    Set.finite_of_encard_le_coe (hcount γ hγ.2.1).2, fun α hα => ?_⟩
  · exact hfar n _ hH γ.center x _ h4000 hx
  · have h1 : cAttach d * β.radius ≤ cAttach d * (cRad d * β.radius) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hβ₀ β hβ) (by linarith only [hRad]))
        (by linarith only [hAt])
    have h2 : cAttach d * (cRad d * β.radius) ≤ cAttach d * (r ^ (-(0.25 * τ)) * γ.radius) :=
      mul_le_mul_of_nonneg_left (hsmall β hβ) (by linarith only [hAt])
    have h3 : 900 * cAttach d * r ^ (-(0.25 * τ)) ≤ 1 := by
      have : 900 * cAttach d * r ^ (-(0.25 * τ)) ≤ 4000 * cAttach d * r ^ (-(0.25 * τ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (by linarith only [hAt])) hrinv₀
      linarith only [this, hrinv]
    have h4 : cAttach d * (r ^ (-(0.25 * τ)) * γ.radius) =
        (cAttach d * r ^ (-(0.25 * τ))) * γ.radius := by ring
    nlinarith only [h1, h2, h3, h4, hγpos]
  · obtain ⟨h₁, h₂, -⟩ := hball γ hγ.2.1 α hα
    exact h₁.trans h₂
  · exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hr _) (hierarchy_radius_pos c.p.S _))
      (hsizeCand α (hcand α hα).1).1

end IsotropicDrift.Construction

end

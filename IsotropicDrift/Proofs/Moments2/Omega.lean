/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments2.AnchorBound
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.Scales.Entrance
import PDEFoundation.Ambient.Basis

/-!
# The sets `Ĥ_k`, `Ω_k` and the volume bound (Section 14)

`Ĥ_k` is the union of the closed balls `B̄_{3.1 r̂_β}(x_β)`, `β ∈ ℋ_k`, and `Ω_k` its
complement. Here `𝒰_k ⊆ ⋃𝒟_k ⊆ Ĥ_k`, `|ρ_k - 1| ≤ c_eff/2` on `Ω_k`, and
`|B ∖ Ω_k| ≤ 10⁻³|B|` for every ball of radius `s ∈ [r_k/4, r_k]`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `Ĥ(ℋ') = ⋃_{β ∈ ℋ'} B̄_{3.1 r̂_β}(x_β)`; `Ĥ_k` is `momHhat (upTo ℋ_n k)`. -/
@[expose] def momHhat (H : Set (Label d)) : Set (Vec d) :=
  ⋃ β ∈ H, closedEBall β.center (3.1 * (cRad d * β.radius))

/-- `Ω_k = ℝ^d ∖ Ĥ_k` for the hierarchy `ℋ`. -/
@[expose] def momOmega (H : Set (Label d)) (k : ℕ) : Set (Vec d) := (momHhat (upTo H k))ᶜ

/-- `Ω_{k'} ⊆ Ω_k` for `k ≤ k'`. -/
theorem momOmega_anti (H : Set (Label d)) {k k' : ℕ} (h : k ≤ k') :
    momOmega H k' ⊆ momOmega H k := by
  refine compl_subset_compl.mpr fun x hx => ?_
  obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨β, ⟨hβ.1, hβ.2.trans h⟩, hx⟩

/-- Restriction of an admissible hierarchy to the generations at most `k ≤ n`. -/
theorem mom_admissible_upTo {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n k : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) :
    IsAdmissibleHierarchy S k (upTo H k) := by
  have hsub : upTo H k ⊆ H := fun β hβ => hβ.1
  refine ⟨⟨fun β hβ => ⟨(hH.1.1 β hβ.1).1, (hH.1.1 β hβ.1).2.1, hβ.2⟩, fun T hT => ?_⟩,
    fun β hβ β' hβ' => hH.2.1 β hβ.1 β' hβ'.1, fun β hβ => hH.2.2.1 β hβ.1, fun j y => ?_⟩
  · exact (hH.1.2 T hT).subset fun β hβ => ⟨hβ.1.1, hβ.2⟩
  · refine le_trans (encard_le_encard ?_) (hH.2.2.2 j y)
    rintro β ⟨hβ, h⟩
    exact ⟨hβ.1, h⟩

/-- `Ĥ_k = ∅` for `k ≤ 8`. -/
theorem momHhat_early {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n k : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (hk : k ≤ 8) :
    momHhat (upTo H k) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨β, hβ, _⟩ := mem_iUnion₂.mp hx
  have h9 := (hH.1.1 β hβ.1).2.1
  have h := hβ.2
  omega

/-- `Ω_k` is open. -/
theorem momOmega_isOpen {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    (hα : 1 < α) {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (k : ℕ) :
    IsOpen (momOmega H k) := by
  have hcR : 0 ≤ cRad d := by unfold cRad; positivity
  have h := mom_isClosed_closed_balls hα hH (θ := 3.1 * cRad d)
    (mul_nonneg (by norm_num) hcR) (H' := upTo H k) (fun β hβ => hβ.1)
  simp only [mul_assoc] at h
  exact h.isOpen_compl

/-- **The labels of `ℋ_k`** (Section 14): along a run, the labels of the stage-`k`
state are those of `ℋ_n` of generation at most `k`. -/
theorem mom_labels_upTo {p : ConstructionParams d} {kit : Kit d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {N : ℕ}
    (hrun : IsRunUpTo p kit P X run N) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {n : ℕ} (hn : n ≤ N) {k : ℕ} (hk : k ≤ n) :
    (run.state k ω).labels = upTo (run.state n ω).labels k := by
  have step (m : ℕ) (hm : m < N) : ∀ β : Label d, β ∈ (run.state (m + 1) ω).labels ↔
      β ∈ (run.state m ω).labels ∨
        β ∈ (RepairCtx.ofRun p (good p kit run) run ω).newLabels m := fun β => by
    rw [(hrun.step m hm ω hω).2.1]; rfl
  have hnew (m : ℕ) (β : Label d)
      (hβ : β ∈ (RepairCtx.ofRun p (good p kit run) run ω).newLabels m) :
      β.generation = m + 1 := by
    obtain ⟨_, _, _, _, rfl⟩ := hβ
    rfl
  have hgen (m : ℕ) (hm : m ≤ N) : ∀ β ∈ (run.state m ω).labels, β.generation ≤ m := by
    induction m with
    | zero =>
        intro β hβ
        rw [hrun.state_zero] at hβ
        exact absurd hβ (notMem_empty _)
    | succ m ih =>
        intro β hβ
        rcases (step m hm β).mp hβ with h | h
        · exact (ih (by omega) β h).trans m.le_succ
        · exact (hnew m β h).le
  induction n with
  | zero =>
      obtain rfl : k = 0 := by omega
      refine Subset.antisymm (fun β hβ => ⟨hβ, hgen 0 hn β hβ⟩) fun β hβ => hβ.1
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · rw [ih (by omega) (by omega)]
        ext β
        constructor
        · rintro ⟨hβ, hβk⟩
          exact ⟨(step m hn β).mpr (Or.inl hβ), hβk⟩
        · rintro ⟨hβ, hβk⟩
          rcases (step m hn β).mp hβ with h | h
          · exact ⟨h, hβk⟩
          · have := hnew m β h
            omega
      · obtain rfl : k = m + 1 := by omega
        exact Subset.antisymm (fun β hβ => ⟨hβ, hgen _ hn β hβ⟩) fun β hβ => hβ.1

/-- **The density on `Ω_k`** (Section 14): by (H3) at stage `k`, `𝒰_k ⊆ Ĥ_k` and
continuity, `|ρ_k - 1| ≤ c_eff/2` on `Ω_k`. -/
theorem mom_density_on_omega (hd : 0 < d) {p : ConstructionParams d} {k n : ℕ}
    (st : State d) {H : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H)
    (hU : removedSet p k st.labels ⊆ momHhat (upTo H k))
    (hρ : Continuous st.fields.rho)
    (h3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p k st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((k : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ) :
    ∀ x ∈ momOmega H k, |st.fields.rho x - 1| ≤ p.K.cEff / 2 := by
  have ho := momOmega_isOpen p.S.one_lt_alpha hH k
  refine mom_le_of_ae_le ho (g := fun y => |st.fields.rho y - 1|)
    ((hρ.sub continuous_const).abs) ?_
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [h3] with x hx hxΩ
  have h1 := hx (fun h => hxΩ (hU h)) (basisVec ⟨0, hd⟩)
  rw [vecEuclideanNorm_basisVec, mul_one] at h1
  have h2 := (vecEuclideanNorm_nonneg _).trans h1
  have h3' : (0 : ℝ) ≤ 2 ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg zero_le_two _
  have h4 := mul_nonneg p.K.cEff_pos.le h3'
  linarith only [h2, h4]

/-- `r_k^{2.1τ} r_{k-8} ≤ r_k^{1-1.82τ}` (Section 14, by `l.entrance`(a)). -/
theorem mom_scale_volume {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hα : 1 < α) (hm : 40 ≤ S.mBase) {k : ℕ} (hk : 8 ≤ k) :
    S.r k ^ (2.1 * K.tau α) * S.r (k - 8) ≤ S.r k ^ (1 - 1.82 * K.tau α) := by
  have ht := mom_tau_pos K hα
  have he (j : ℕ) : Scales.radius (K.tau α) S.mBase (j + 2) = S.r j := by
    rw [Scales.radius, ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  have h := ((Scales.entrance_a ht (mom_tau_le K α) hm).2.1 (k + 2) (by omega)).2
  rw [show k + 2 - 8 = k - 8 + 2 by omega, he, he] at h
  have hr := hierarchy_radius_pos S k
  calc
    _ ≤ S.r k ^ (2.1 * K.tau α) * S.r k ^ (1 - 3.92 * K.tau α) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le _)
    _ = S.r k ^ (2.1 * K.tau α + (1 - 3.92 * K.tau α)) := (Real.rpow_add hr _ _).symm
    _ = _ := by congr 1; ring

private theorem mom_sum_le_tsum_subtype {Q : ℕ → Prop} (f : ℕ → ℝ≥0∞) (s : Finset ℕ)
    (hs : ∀ k ∈ s, Q k) : ∑ k ∈ s, f k ≤ ∑' k : {k : ℕ // Q k}, f k.1 := by
  classical
  have e : ∑ k ∈ s, f k = ∑ k ∈ s.subtype Q, f k.1 := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hs]
  rw [e]
  exact ENNReal.sum_le_tsum _

/-- **The volume bound** (Section 14): at a large base exponent, for every admissible
hierarchy, every `k` and every ball `B` of radius `s ∈ [r_k/4, r_k]`,
`|B ∖ Ω_k| ≤ 10⁻³|B|`. -/
theorem mom_volume_bound_threshold {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) : ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (k : ℕ) (y : Vec d) (s : ℝ), S.r k / 4 ≤ s → s ≤ S.r k →
        volume (eBall y s \ momOmega H k) ≤
          ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall y s) := by
  have hSep : 0 ≤ K.rSep := by
    refine le_trans ?_ K.rSep_ge
    unfold cRad; positivity
  obtain ⟨N₁, h₁⟩ := hierarchy_covered_fraction_threshold (K := K) hd hSep hα
  obtain ⟨N₂, h₂⟩ := mom_scale_thresholds K hd hα
  refine ⟨max (max N₁ N₂) 40, fun S hS n H hH k y s hs1 hs2 => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨⟨hS1, hS2⟩, hS40⟩ := hS
  have hrk := hierarchy_radius_pos S k
  have hs : 0 < s := lt_of_lt_of_le (div_pos hrk (by norm_num)) hs1
  have hdiff : eBall y s \ momOmega H k = eBall y s ∩ momHhat (upTo H k) := by
    rw [momOmega, sdiff_eq, compl_compl]
  rw [hdiff]
  rcases le_or_gt k 8 with hk | hk
  · rw [momHhat_early hH hk, inter_empty, measure_empty]
    exact bot_le
  obtain ⟨kmax, hkmax, _⟩ := kMax_existsUnique_at_scales hd S s hs
  have hcR : 0 < cRad d := by unfold cRad; positivity
  have hcA : 1 ≤ cAttach d := by
    unfold cAttach mAttach
    exact one_le_pow₀ (by
      have := Real.sqrt_nonneg (2 * ((d : ℝ) + 1))
      linarith only [this])
  -- every generation `9 ≤ j ≤ k` satisfies the hypothesis of `l.hierarchy`(c)
  have hgood (j : ℕ) (hj : j ∈ Finset.Icc 9 k) :
      9 ≤ j ∧ (j < kmax ∨ S.r j ≤ s) := by
    obtain ⟨h9, hjk⟩ := Finset.mem_Icc.mp hj
    refine ⟨h9, ?_⟩
    rcases Nat.lt_or_ge j k with hlt | hge
    · right
      have hmono : S.r j ≤ S.r (k - 1) := hierarchy_radius_mono S (by omega)
      have hL := (h₂ S hS2).2.2.2.2.1 (k - 1)
      have hr1 := hierarchy_radius_pos S (k - 1)
      rw [ScaleParameters.bigL, show k - 1 + 1 = k by omega, le_div_iff₀ hr1] at hL
      have hsd : 1 ≤ Real.sqrt d :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
      have h4 : 4 * S.r (k - 1) ≤ S.r k := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hr1.le) hL
        linarith only [hsd]
      linarith only [hmono, h4, hs1]
    · left
      have hj' : j = k := by omega
      have hcond : KMaxCondition S s (k + 1) := by
        have hv := mom_scale_volume S hα hS40 (show 8 ≤ k by omega)
        have h1 : S.r k ^ (1 - 1.82 * K.tau α) ≤ S.r k := by
          have ht := mom_tau_pos K hα
          have h := Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S k)
            (show 1 - 1.82 * K.tau α ≤ 1 by linarith only [ht])
          rwa [Real.rpow_one] at h
        have h2 : S.r k ≤ 10 * cRad d * s := by
          have h30 : (1 : ℝ) ≤ cRad d := by
            unfold cRad
            have : (0 : ℝ) ≤ 12 ^ d := by positivity
            linarith only [this]
          have a := mul_le_mul_of_nonneg_right h30 hs.le
          linarith only [a, hs1, hs]
        change S.r (k + 1 - 1) ^ (2.1 * K.tau α) * S.r (k + 1 - 9) ≤ 10 * cRad d * s
        rw [show k + 1 - 1 = k by omega, show k + 1 - 9 = k - 8 by omega]
        exact hv.trans (h1.trans h2)
      rcases hkmax with ⟨_, _, hmax⟩ | ⟨_, hnone⟩
      · have := hmax (k + 1) (by omega) hcond
        omega
      · exact absurd hcond (hnone (k + 1) (by omega))
  have hcover : eBall y s ∩ momHhat (upTo H k) ⊆ ⋃ j ∈ Finset.Icc 9 k,
      eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = j},
        eBall β.center (6 * cAttach d * (cRad d * β.radius)) := by
    rintro x ⟨hx, hxH⟩
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxH
    have h9 := (hH.1.1 β hβ.1).2.1
    refine mem_iUnion₂.mpr ⟨β.generation, Finset.mem_Icc.mpr ⟨h9, hβ.2⟩, hx,
      mem_iUnion₂.mpr ⟨β, ⟨hβ.1, rfl⟩, ?_⟩⟩
    have hr : 0 < cRad d * β.radius := mul_pos hcR (hH.1.1 β hβ.1).1
    refine lt_of_le_of_lt hxβ (mul_lt_mul_of_pos_right ?_ hr)
    linarith only [hcA]
  have hB0 := volume_eBall_pos y hs
  have hBt := volume_eBall_ne_top y s
  have hsum := (h₁ S hS1 n H hH y s hs kmax hkmax).2
  have hfrac (j : ℕ) : volume (eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = j},
        eBall β.center (6 * cAttach d * (cRad d * β.radius))) ≤
      coveredFraction H y s j ^ (1 / (2 * (d : ℝ))) * volume (eBall y s) := by
    have hle : coveredFraction H y s j ≤ 1 := by
      unfold coveredFraction
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_left)
    have hexp : 1 / (2 * (d : ℝ)) ≤ 1 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      rw [div_le_one (by linarith only [hd1])]
      linarith only [hd1]
    have hpow : coveredFraction H y s j ≤
        coveredFraction H y s j ^ (1 / (2 * (d : ℝ))) := by
      have h := ENNReal.rpow_le_rpow_of_exponent_ge hle hexp
      rwa [ENNReal.rpow_one] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_left hpow _)
    exact (ENNReal.div_mul_cancel hB0 hBt).symm
  calc
    volume (eBall y s ∩ momHhat (upTo H k))
        ≤ ∑ j ∈ Finset.Icc 9 k, volume (eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = j},
            eBall β.center (6 * cAttach d * (cRad d * β.radius))) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc 9 k,
          coveredFraction H y s j ^ (1 / (2 * (d : ℝ))) * volume (eBall y s) :=
      Finset.sum_le_sum fun j _ => hfrac j
    _ = (∑ j ∈ Finset.Icc 9 k, coveredFraction H y s j ^ (1 / (2 * (d : ℝ)))) *
          volume (eBall y s) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left
      ((mom_sum_le_tsum_subtype (Q := fun j => 9 ≤ j ∧ (j < kmax ∨ S.r j ≤ s))
        (fun j => coveredFraction H y s j ^ (1 / (2 * (d : ℝ)))) _ hgood).trans hsum) _

end IsotropicDrift.Construction

end

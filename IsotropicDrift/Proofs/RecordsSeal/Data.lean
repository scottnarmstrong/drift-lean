/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.RecordsSeal.MergeData
public import IsotropicDrift.Proofs.RecordsSeal.InCore
public import IsotropicDrift.Proofs.RecordsSeal.ScalesMerge
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# `p.records`, steps 3–4: the data of the merges and of the holes from the library facts (Section 13)

`MergeData` and `HoleData` at a history `c` from `admission_mergeInputs`, the scale facts of
`ScalesMerge` and `ScalesWindow`, the roots of the holes (`hole_roots`) and the count of the raw clusters.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `MergeData` from the library facts. -/
theorem recordsSeal_mergeData (hd : 3 ≤ d) (c : RepairCtx d) {n : ℕ} {z : Fin d → ℤ} (hn : 8 ≤ n)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels) (hcount : LabelCountFive c.p.S (c.st n).labels)
    (hin : IsMergeInput (uCore c.p n) (c.coreInputs (c.activeAfter n) n))
    (hscale : ((c.p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW0 n * uCore c.p n + 4 * uCore c.p n <
        c.p.S.r (n + 1) / 2) ∧
      ∀ j < n + 1 - max 9 (n - 3),
        (40 * c.p.S.r (n + 1) +
          4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * uCore c.p n) +
          2 * ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
            ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * uCore c.p n) +
            4 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * uCore c.p n)) ≤
          58 * c.p.S.r (n + 1)) ∧
        ((c.p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ c.p.capW1 n *
            ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * uCore c.p n) +
          3 * ((28 : ℝ) ^ (c.p.capW0 n - 1 + j * (c.p.capW1 n - 1)) * uCore c.p n) <
          c.p.S.r (max 9 (n - 3) + j) / 2))
    (hcnt : ∀ h, h ≤ n → n ≤ h + 8 →
      {S | c.IsRawSites h S ∧
        (c.clusterSet h S ∩ cube (latticePoint z) (58 * c.p.S.r (n + 1))).Nonempty}.encard <
          c.p.S.capN (h + 8)) :
    MergeData c n z (uCore c.p n) (c.p.S.r (n + 1)) (c.p.S.capN (n + 1 + 3)) := by
  have hd0 : 0 < d := by omega
  have hr0 := hierarchy_radius_pos c.p.S n
  refine ⟨hn, recordsSeal_uCore_nonneg c.p n, hierarchy_radius_pos c.p.S (n + 1), ?_,
    fun h => UpdateRecords.bRad_pos c hd0 h (hierarchy_radius_pos c.p.S h), hin, hH, ?_, hcount,
    hscale.1, ?_, ?_, ?_, ?_, hcnt, fun j hj => (hscale.2 j hj).1, fun j hj => (hscale.2 j hj).2⟩
  · intro q hq
    exact (UpdateRecords.activeAfter_record hq).1
  · exact le_max_right _ _
  · unfold ConstructionParams.capW0; omega
  · unfold ConstructionParams.capW1
    have : 3 ≤ 3 ^ d := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd0
    have h2 : 18 * (20 + c.p.S.capN (n + 1 + 3)) ≤ 6 * 3 ^ d * (20 + c.p.S.capN (n + 1 + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (by omega) h2
  · intro h h1 h2
    exact UpdateRecords.capN_monotone c.p.S (by omega)
  · intro j hj
    exact UpdateRecords.capN_monotone c.p.S (by omega)

/-- `HoleData` from the roots of the holes (`hole_roots`, `HoleFacts`), `L_n ≥ 8` and the window of
the old labels. -/
theorem recordsSeal_holeData (hd : 0 < d) (c : RepairCtx d) {n : ℕ}
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hroots : ∀ D ∈ holes c.p (c.st n).labels,
      (∃ β ∈ (c.st n).labels, D.rootCenter = β.center ∧ D.rootRadius = 3 * (cRad d * β.radius) ∧
        HasRootGeneration (obstacleBalls 2.50 (holeList (c.st n).labels)) D β.generation) ∧
      D.rootRadius ≤ c.p.S.r n ∧ eBall D.rootCenter D.rootRadius ⊆ D.carrier ∧
        D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hrad4 : ∀ D ∈ holes c.p (c.st n).labels, D.rootRadius ≤ c.p.S.r n / 4)
    (hsucc : 8 * c.p.S.r n ≤ c.p.S.r (n + 1))
    (hwin : 100 * (c.p.S.r (n - 5) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n - 4)) ≤
      c.p.S.r (n - 8) ^ (1 - 0.25 * c.p.K.tau c.p.α)) :
    HoleData c n (c.p.S.r (n + 1)) := by
  have hr0 := hierarchy_radius_pos c.p.S n
  have ht := c.p.K.tau_pos c.p.S.one_lt_alpha
  refine ⟨fun D hD => ?_, fun D hD => ?_, fun β hβ => ?_, fun β hβ hk => ?_⟩
  · obtain ⟨⟨β, hβ, hc, hr, -⟩, -, -, hout⟩ := hroots D hD
    exact ⟨hout, β, hβ, hc, hr⟩
  · have := hrad4 D hD
    linarith only [this, hsucc, hr0]
  · exact ⟨(hH.1.1 β hβ).2.1, (hH.1.1 β hβ).2.2⟩
  · obtain ⟨hpos, h9, hgn⟩ := hH.1.1 β hβ
    have hb := (hH.2.2.1 β hβ).2
    have hm := oldRadius_mono c.p.S (show 1 ≤ β.generation by omega) (show β.generation ≤ n - 4 by omega)
    rw [show n - 4 - 1 = n - 5 by omega] at hm
    have hY : cRad d * β.radius ≤ c.p.S.r (n - 5) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n - 4) :=
      hb.trans hm
    have hR8 : c.p.S.r (n - 8) ^ (1 - 0.25 * c.p.K.tau c.p.α) ≤ c.p.S.r (n - 8) := by
      conv_rhs => rw [← Real.rpow_one (c.p.S.r (n - 8))]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le c.p.S _) (by linarith only [ht])
    have hsq : (1 : ℝ) ≤ Real.sqrt d := by
      rw [Real.one_le_sqrt]; exact_mod_cast hd
    have hr8 := hierarchy_radius_pos c.p.S (n - 8)
    have : c.bRad (n - 8) = 66 * Real.sqrt d * c.p.S.r (n - 8) := rfl
    rw [this]
    nlinarith only [hY, hwin, hR8, hsq, hr8]

/-- `M = min{γ_*, r_{t-9}^{-.25τ}}` is at least `r_{n-8}^{-.25τ}`. -/
theorem recordsSeal_M_ge (S : ScaleParameters K α) {n : ℕ} (hn : 8 ≤ n) :
    S.r (n - 8) ^ (-(0.25 * K.tau α)) ≤
      min (gammaStar S) (S.r (n + 1 - 9) ^ (-(0.25 * K.tau α))) := by
  have ht := K.tau_pos S.one_lt_alpha
  refine le_min ?_ (by rw [show n + 1 - 9 = n - 8 by omega])
  unfold gammaStar
  rw [show -(K.tau α) / 4 = -(0.25 * K.tau α) by ring]
  exact Real.rpow_le_rpow_of_nonpos (hierarchy_radius_pos S 0) (hierarchy_radius_mono S (Nat.zero_le _))
    (by linarith only [ht])

/-- `hS1` of `recordsSeal_T3_second` from the window of the old labels. -/
theorem recordsSeal_hS1 (hd : 0 < d) (c : RepairCtx d) {n : ℕ} (hn : 8 ≤ n)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hwin : 100 * (c.p.S.r (n - 5) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n - 4)) ≤
      c.p.S.r (n - 8) ^ (1 - 0.25 * c.p.K.tau c.p.α)) :
    ∀ β ∈ (c.st n).labels, β.generation + 4 ≤ n →
      6.06 * (cRad d * β.radius) ≤
        min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) *
          c.bRad (n - 8) := by
  intro β hβ hk
  obtain ⟨hpos, h9, hgn⟩ := hH.1.1 β hβ
  have hb := (hH.2.2.1 β hβ).2
  have hm := oldRadius_mono c.p.S (show 1 ≤ β.generation by omega) (show β.generation ≤ n - 4 by omega)
  rw [show n - 4 - 1 = n - 5 by omega] at hm
  have hY := hb.trans hm
  have hr8 := hierarchy_radius_pos c.p.S (n - 8)
  have hsq : (1 : ℝ) ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast hd
  have hMge := recordsSeal_M_ge c.p.S hn
  have hsplit : c.p.S.r (n - 8) ^ (1 - 0.25 * c.p.K.tau c.p.α) =
      c.p.S.r (n - 8) ^ (-(0.25 * c.p.K.tau c.p.α)) * c.p.S.r (n - 8) := by
    rw [← Real.rpow_add_one hr8.ne']; congr 1; ring
  have hMpos : 0 ≤ c.p.S.r (n - 8) ^ (-(0.25 * c.p.K.tau c.p.α)) := Real.rpow_nonneg hr8.le _
  have : c.bRad (n - 8) = 66 * Real.sqrt d * c.p.S.r (n - 8) := rfl
  rw [this]
  have h1 : c.p.S.r (n - 8) ^ (-(0.25 * c.p.K.tau c.p.α)) * c.p.S.r (n - 8) ≤
      min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) *
        (66 * Real.sqrt d * c.p.S.r (n - 8)) := by
    have hM0 := hMpos.trans hMge
    calc _ ≤ min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) *
          c.p.S.r (n - 8) := mul_le_mul_of_nonneg_right hMge hr8.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hsq, hr8]) hM0
  nlinarith only [hY, hwin, hsplit, h1, hMpos, hr8]

/-- `hS2` of `recordsSeal_T3_second` from the window of the new labels. -/
theorem recordsSeal_hS2 (c : RepairCtx d) {n : ℕ} (hn : 8 ≤ n)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels)
    (hwin : ∀ k : ℕ, 8 ≤ k → c.p.S.r (k - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r k ≤
      c.p.S.r k ^ (1.85 * c.p.K.tau c.p.α) * c.p.S.r (k - 8)) :
    ∀ β ∈ (c.st n).labels, n < β.generation + 4 → ∀ β' ∈ (c.st n).labels,
      β.generation < β'.generation → 6.06 * (cRad d * β.radius) ≤
        min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) *
          (6 * (cRad d * β'.radius)) := by
  intro β hβ hk β' hβ' hlt
  obtain ⟨hpos, h9, hgn⟩ := hH.1.1 β hβ
  obtain ⟨hpos', h9', hgn'⟩ := hH.1.1 β' hβ'
  have ht := c.p.K.tau_pos c.p.S.one_lt_alpha
  have hb1 := (hH.2.2.1 β hβ).2
  have hb2 := (hH.2.2.1 β' hβ').1
  set k := β.generation with hkdef
  have hrk : 0 < c.p.S.r k := hierarchy_radius_pos c.p.S k
  have hr8 := hierarchy_radius_pos c.p.S (k - 8)
  -- the lower bound for the radius of the later label
  have hlow : c.p.S.r k ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (k - 8) ≤ β'.radius :=
    le_trans (mul_le_mul (Real.rpow_le_rpow hrk.le (hierarchy_radius_mono c.p.S (by omega))
      (by positivity)) (hierarchy_radius_mono c.p.S (by omega)) hr8.le
      (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hb2
  have hwk := hwin k (by omega)
  have hcr : 2 ≤ cRad d := UpdateRecords.two_le_cRad d
  have hMge : c.p.S.r k ^ (-(0.25 * c.p.K.tau c.p.α)) ≤
      min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) := by
    refine le_trans ?_ (recordsSeal_M_ge c.p.S hn)
    exact Real.rpow_le_rpow_of_nonpos (hierarchy_radius_pos c.p.S _)
      (hierarchy_radius_mono c.p.S (by omega)) (by linarith only [ht])
  set M := min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) with hM
  have hMk : 0 ≤ c.p.S.r k ^ (-(0.25 * c.p.K.tau c.p.α)) := Real.rpow_nonneg hrk.le _
  have hM0 : 0 ≤ M := hMk.trans hMge
  have hq : c.p.S.r k ^ (1.85 * c.p.K.tau c.p.α) =
      c.p.S.r k ^ (-(0.25 * c.p.K.tau c.p.α)) * c.p.S.r k ^ (2.1 * c.p.K.tau c.p.α) := by
    rw [← Real.rpow_add hrk]; congr 1; ring
  have hp1 : 0 ≤ c.p.S.r k ^ (1.85 * c.p.K.tau c.p.α) * c.p.S.r (k - 8) := by positivity
  have hstep : c.p.S.r k ^ (-(0.25 * c.p.K.tau c.p.α)) *
      (c.p.S.r k ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (k - 8)) ≤ M * β'.radius :=
    mul_le_mul hMge hlow (by positivity) hM0
  have e1 : c.p.S.r k ^ (1.85 * c.p.K.tau c.p.α) * c.p.S.r (k - 8) ≤ M * β'.radius := by
    rw [hq]; nlinarith only [hstep]
  have e2 : cRad d * β.radius ≤ c.p.S.r k ^ (1.85 * c.p.K.tau c.p.α) * c.p.S.r (k - 8) :=
    hb1.trans hwk
  nlinarith only [e1, e2, hcr, hM0, hlow, hp1, hMge]

end IsotropicDrift.Construction.RecordsSeal

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction
import IsotropicDrift.Proofs.RecordsBuild.RebuildBalls
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The enlargements `𝒲_0, …, 𝒲_7` near a set (Section 11, `p.enlargement`(d))

`p.enlargement`(d), applied to `ℋ_n` as a hierarchy at stage `n + 1` with empty generation
`n + 1`: the balls of `𝒲_i` meeting `E` are determined by the labels of `ℋ_n` with centres
within `.45 T` of `E`, `T = r_{n+1}`; in particular within `T`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- Equal families of labelled balls meeting `E` give equal families of labels meeting `E`,
and equal unions on `E`. -/
theorem subLoc_labelsMeeting_toLabel {E : Set (Vec d)} {W W' : Set (LBall d)}
    (h : ballsMeeting E W = ballsMeeting E W') :
    labelsMeeting E (LBall.toLabel '' W) = labelsMeeting E (LBall.toLabel '' W') := by
  have key {W W' : Set (LBall d)} (h : ballsMeeting E W = ballsMeeting E W') :
      labelsMeeting E (LBall.toLabel '' W) ⊆ labelsMeeting E (LBall.toLabel '' W') := by
    rintro β ⟨⟨B, hB, rfl⟩, hm⟩
    have hB' : B ∈ ballsMeeting E W := ⟨hB, hm⟩
    rw [h] at hB'
    exact ⟨⟨B, hB'.1, rfl⟩, hm⟩
  exact Subset.antisymm (key h) (key h.symm)

theorem subLoc_ballsSet_inter {E : Set (Vec d)} {Bs Bs' : Set (Label d)}
    (h : labelsMeeting E Bs = labelsMeeting E Bs') : ballsSet Bs ∩ E = ballsSet Bs' ∩ E := by
  have key {Bs Bs' : Set (Label d)} (h : labelsMeeting E Bs = labelsMeeting E Bs') :
      ballsSet Bs ∩ E ⊆ ballsSet Bs' ∩ E := by
    rintro y ⟨hy, hyE⟩
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    have hβ' : β ∈ labelsMeeting E Bs := ⟨hβ, y, hyβ, hyE⟩
    rw [h] at hβ'
    exact ⟨mem_iUnion₂.mpr ⟨β, hβ'.1, hyβ⟩, hyE⟩
  exact Subset.antisymm (key h) (key h.symm)

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {H H' : Set (Label d)}

include F

/-- **The enlargements are local** (`p.enlargement`(d), Section 11): the balls of `𝒲_i`
meeting `E` depend only on the labels with centres within `.45 r_{n+1}` of `E`. -/
theorem enlargements_local (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') (E : Set (Vec d))
    (hlab : ∀ z ∈ E, ∀ β : Label d,
      vecEuclideanNorm (β.center - z) ≤ 0.45 * p.S.r (n + 1) → (β ∈ H ↔ β ∈ H')) :
    ∀ i : Fin 8, labelsMeeting E (dilatedBalls p n H i) =
        labelsMeeting E (dilatedBalls p n H' i) ∧
      dilatedSet p n H i ∩ E = dilatedSet p n H' i ∩ E := by
  intro i
  have h := F.enlargement n H (isAdmissibleHierarchy_succ hH) H'
    (isAdmissibleHierarchy_succ hH')
    (F.base.ten_thousand_le n (lt_of_lt_of_le (by norm_num) F.dim)) E hlab i
  have h1 : labelsMeeting E (dilatedBalls p n H i) =
      labelsMeeting E (dilatedBalls p n H' i) := subLoc_labelsMeeting_toLabel h
  exact ⟨h1, subLoc_ballsSet_inter h1⟩

/-- **`𝒲_i` within `T`** (Section 11): agreement of the labels with centres in the
`r_{n+1}`-neighbourhood of `E` determines the balls of `𝒲_i` meeting `E`. -/
theorem enlargements_local_thicken (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') (E : Set (Vec d))
    (hlab : ∀ β : Label d, β.center ∈ thicken (p.S.r (n + 1)) E → (β ∈ H ↔ β ∈ H')) :
    ∀ i : Fin 8, labelsMeeting E (dilatedBalls p n H i) =
        labelsMeeting E (dilatedBalls p n H' i) ∧
      dilatedSet p n H i ∩ E = dilatedSet p n H' i ∩ E := by
  refine F.enlargements_local hH hH' E fun z hz β hβ => hlab β ?_
  have hT := F.r_pos (n + 1)
  exact subLoc_mem_thicken_of_euclid hz (lt_of_le_of_lt hβ (by linarith only [hT]))

/-- The balls of `𝒲_i` meeting `B_{1.65 r_D}(x_D)`, for a hole `D` rooted within sup distance
`a` of `U`, are determined by the labels with centres within `a + .45 T + 2 r_n` of `U`. -/
theorem enlargements_local_hole (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {U : Set (Vec d)} {a R : ℝ} (ha : 0 ≤ a)
    (hR : a + 0.45 * p.S.r (n + 1) + 2 * p.S.r n ≤ R)
    (hlab : ∀ β : Label d, β.center ∈ thicken R U → (β ∈ H ↔ β ∈ H'))
    {D : Hole d} (hD : D ∈ holes p H) (hDU : D.rootCenter ∈ thicken a U) :
    ∀ i : Fin 8, labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
        (dilatedBalls p n H i) =
      labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
        (dilatedBalls p n H' i) := by
  have hr := F.r_pos n
  have hT := F.r_pos (n + 1)
  have hRr := F.hole_radius_le hH hD
  intro i
  refine (F.enlargements_local hH hH' _ (fun z hz β hβ => hlab β ?_) i).1
  have hz1 : vecEuclideanNorm (z - D.rootCenter) < 1.65 * D.rootRadius := hz
  have h1 : vecEuclideanNorm (β.center - D.rootCenter) <
      0.45 * p.S.r (n + 1) + 2 * p.S.r n := by
    have h := subLoc_euclid_tri β.center z D.rootCenter
    linarith only [h, hz1, hβ, hRr, hr]
  have h2 : β.center ∈ thicken (0.45 * p.S.r (n + 1) + 2 * p.S.r n) (thicken a U) :=
    subLoc_mem_thicken_of_euclid hDU h1
  have h3 := subLoc_thicken_thicken (add_nonneg (mul_nonneg (by norm_num) hT.le)
    (mul_nonneg (by norm_num) hr.le)) ha U h2
  exact subLoc_thicken_mono (by linarith only [hR]) Subset.rfl h3

end SubLocScales

end IsotropicDrift.Construction

end

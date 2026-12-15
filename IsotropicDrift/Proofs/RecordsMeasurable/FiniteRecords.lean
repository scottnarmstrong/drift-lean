/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Records
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finitely many records of one date have a raw cluster meeting a bounded set (Section 13)

Sites of distinct raw clusters of date `h` are `2 b_h` apart, so a bounded set contains only
finitely many of the sites which generate the records whose raw clusters meet it.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recMeas_finite_of_separated {X : Type*} {D : Set X} {f : X → PDE.Vec d}
    {M ε : ℝ} (hε : 0 < ε) (hM : ∀ x ∈ D, ‖f x‖ ≤ M)
    (hsep : D.Pairwise fun x y => ε ≤ dist (f x) (f y)) : D.Finite := by
  obtain ⟨T, hT, hcover⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : PDE.Vec d) M).totallyBounded
      (ε / 2) (half_pos hε)
  have hfinite (y : PDE.Vec d) : {x ∈ D | f x ∈ Metric.ball y (ε / 2)}.Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨hx, hxy⟩ z ⟨hz, hzy⟩
    by_contra hne
    have ht := dist_triangle_right (f x) (f z) y
    have hxy' := Metric.mem_ball.mp hxy
    have hzy' := Metric.mem_ball.mp hzy
    linarith only [hsep hx hz hne, ht, hxy', hzy']
  refine (hT.biUnion fun y _ => hfinite y).subset ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp
    (hcover (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hM x hx)))
  exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩

/-- Only finitely many records of date `h` have a raw cluster meeting a bounded set. -/
theorem records_finite_near (c : RepairCtx d) (hd : 0 < d) (hr : ∀ h, 0 < c.p.S.r h) (h : ℕ)
    {W : Set (PDE.Vec d)} (hW : Bornology.IsBounded W) :
    {q : Record d | q.date = h ∧ c.IsRecord q ∧ (c.cluster q ∩ W).Nonempty}.Finite := by
  classical
  set F := {q : Record d | q.date = h ∧ c.IsRecord q ∧ (c.cluster q ∩ W).Nonempty} with hF
  obtain ⟨M, hM⟩ := hW.subset_closedBall (0 : PDE.Vec d)
  have hb := UpdateRecords.bRad_pos c hd h (hr h)
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have seed (q : F) : ∃ x, x ∈ (q.1.sites : Set (PDE.Vec d)) ∧ ∃ y ∈ W,
      PDE.vecEuclideanNorm (y - x) < c.bRad h := by
    obtain ⟨hq1, _, y, hy, hyW⟩ := q.2
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    refine ⟨x, hx, y, hyW, ?_⟩
    have : PDE.vecEuclideanNorm (y - x) < c.bRad q.1.date := hxy
    rwa [hq1] at this
  choose x hx y hyW hxy using seed
  have hfin : (Set.univ : Set F).Finite := by
    refine recMeas_finite_of_separated (f := x) (M := M + c.bRad h)
      (ε := 2 * c.bRad h / Real.sqrt d) (div_pos (by linarith only [hb]) hs) ?_ ?_
    · intro q _
      have h1 : dist (x q) (y q) ≤ PDE.vecEuclideanNorm (x q - y q) :=
        UpdateRecords.dist_le_euclidean _ _
      have h2 : PDE.vecEuclideanNorm (x q - y q) = PDE.vecEuclideanNorm (y q - x q) :=
        PDE.vecEuclideanNorm_sub_comm _ _
      have h3 : ‖y q‖ ≤ M := by simpa only [Metric.mem_closedBall, dist_zero_right] using hM (hyW q)
      have h4 : ‖x q‖ ≤ dist (x q) (y q) + ‖y q‖ := by
        simpa only [dist_zero_right] using dist_triangle (x q) (y q) 0
      linarith only [h1, h2, h3, h4, hxy q]
    · intro q _ q' _ hne
      have hqne : (↑q.1.sites : Set (PDE.Vec d)) ≠ ↑q'.1.sites := by
        intro heq
        apply hne
        apply Subtype.ext
        obtain ⟨⟨d1, s1⟩, hq1, _⟩ := q
        obtain ⟨⟨d2, s2⟩, hq2, _⟩ := q'
        change (↑s1 : Set (PDE.Vec d)) = ↑s2 at heq
        have hs12 := Finset.coe_injective heq
        subst hs12
        change d1 = h at hq1
        change d2 = h at hq2
        change (⟨d1, s1⟩ : Record d) = ⟨d2, s1⟩
        rw [hq1, hq2]
      have hS : c.IsRawSites h (↑q.1.sites : Set (PDE.Vec d)) := q.2.1 ▸ q.2.2.1.1
      have hT : c.IsRawSites h (↑q'.1.sites : Set (PDE.Vec d)) := q'.2.1 ▸ q'.2.2.1.1
      have hsep := UpdateRecords.rawSites_separated hS hT hqne (hx q) (hx q')
      have hle := UpdateRecords.euclidean_le_sqrt_mul_dist (x q) (x q')
      rw [div_le_iff₀ hs, mul_comm]
      linarith only [hsep, hle]
  have := Set.finite_univ_iff.mp hfin
  exact Set.toFinite F

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.Moments2.Cells
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Excess.PrefixAlgebra

/-!
# Marked cells and the consequences for an unmarked cell (Section 14)

A cell `q` of level `h` is marked if `F_{h'}(w)` occurs for some `h' ∈ [max(0,h-8), h]` and some
`w ∈ ℤ^d` with `dist_∞(w, q) ≤ 2 r_h`. If `q` is unmarked, its centre `x_q` satisfies `𝒢_h(x_q)`,
`T₀⁻¹ ≤ ρ_h ≤ T₀` on `q` with `T₀ = r_h^{δ₁}`, `q` misses `⋃𝒫_h`, and
`‖e_h‖_{L̲^{2d}(q)} ≤ ε_h L_h^{-5/4}/r_h`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The cell of level `h` with index `j` is **marked** at `ω` (Section 14). -/
@[expose] def momMarked (p : ConstructionParams d) (kit : Kit d) (run : Run d) (h : ℕ)
    (j : Fin d → ℤ) (ω : Realization d) : Prop :=
  ∃ h' : ℕ, h' ≤ h ∧ h ≤ h' + 8 ∧ ∃ w : Fin d → ℤ,
    (∃ x ∈ momCell (p.S.r h) j, dist (latticePoint w) x ≤ 2 * p.S.r h) ∧
      failure p run h' (good p kit run h') w ω

/-- The centre `x_q = r_h j` of a cell of level `h` as an integer point. -/
@[expose] noncomputable def momCellSite (p : ConstructionParams d) (h : ℕ) (j : Fin d → ℤ) : Fin d → ℤ :=
  fun i => 3 ^ p.S.m h * j i

/-- The integer site of a cell is its centre. -/
theorem latticePoint_momCellSite (p : ConstructionParams d) (h : ℕ) (j : Fin d → ℤ) :
    latticePoint (momCellSite p h j) = p.S.r h • latticePoint j := by
  funext i
  change ((3 ^ p.S.m h * j i : ℤ) : ℝ) = p.S.r h * (j i : ℝ)
  rw [ScaleParameters.r]
  push_cast
  rfl

/-- `dist_∞(w, q) ≤ 2h` for the cell `q` of side `h` means `|w - x_q|_∞ ≤ 5h/2`. -/
theorem mom_near_cell_iff {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) (w : Vec d) :
    (∃ x ∈ momCell h j, dist w x ≤ 2 * h) ↔ dist w (h • latticePoint j) ≤ 5 * h / 2 := by
  have h2 : 0 ≤ 2 * h := mul_nonneg zero_le_two hh.le
  constructor
  · rintro ⟨x, hx, hwx⟩
    rw [momCell_eq_pi hh] at hx
    have hxc : dist x (h • latticePoint j) ≤ h / 2 := by
      refine (dist_pi_le_iff (half_pos hh).le).mpr fun i => ?_
      have hi := hx i (mem_univ i)
      change dist (x i) (h * (j i : ℝ)) ≤ h / 2
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
    linarith only [dist_triangle w x (h • latticePoint j), hwx, hxc]
  · intro hw
    set x : Vec d := fun i =>
      max (h * ((j i : ℝ) - 1 / 2)) (min (h * ((j i : ℝ) + 1 / 2)) (w i)) with hx
    have hlt (i : Fin d) : h * ((j i : ℝ) - 1 / 2) ≤ h * ((j i : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) hh.le
    refine ⟨x, ?_, (dist_pi_le_iff h2).mpr fun i => ?_⟩
    · rw [momCell_eq_pi hh]
      exact fun i _ => ⟨le_max_left _ _, max_le (hlt i) (min_le_left _ _)⟩
    · have hwi := (dist_le_pi_dist w (h • latticePoint j) i).trans hw
      change dist (w i) (h * (j i : ℝ)) ≤ 5 * h / 2 at hwi
      rw [Real.dist_eq, abs_le] at hwi
      rw [Real.dist_eq, abs_le]
      change -(2 * h) ≤ w i - max (h * ((j i : ℝ) - 1 / 2))
          (min (h * ((j i : ℝ) + 1 / 2)) (w i)) ∧
        w i - max (h * ((j i : ℝ) - 1 / 2))
          (min (h * ((j i : ℝ) + 1 / 2)) (w i)) ≤ 2 * h
      rcases le_total (w i) (h * ((j i : ℝ) - 1 / 2)) with hlo | hlo
      · rw [max_eq_left ((min_le_right _ _).trans hlo)]
        exact ⟨by linarith only [hwi.1], by linarith only [hlo, h2]⟩
      rcases le_total (w i) (h * ((j i : ℝ) + 1 / 2)) with hhi | hhi
      · rw [min_eq_right hhi, max_eq_right hlo, sub_self]
        exact ⟨neg_nonpos.mpr h2, h2⟩
      · rw [min_eq_left hhi, max_eq_right (hlt i)]
        exact ⟨by linarith only [hhi, h2], by linarith only [hwi.2]⟩

/-- Unmarked cells: `F_{h'}(w)` fails for every admissible date and nearby site. -/
theorem mom_unmarked_not_failure {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {j : Fin d → ℤ} {ω : Realization d} (hq : ¬ momMarked p kit run h j ω)
    {h' : ℕ} (h1 : h' ≤ h) (h2 : h ≤ h' + 8) {w : Fin d → ℤ}
    (hw : dist (latticePoint w) (p.S.r h • latticePoint j) ≤ 5 * p.S.r h / 2) :
    ¬ failure p run h' (good p kit run h') w ω := fun hf =>
  hq ⟨h', h1, h2, w, (mom_near_cell_iff (hierarchy_radius_pos p.S h) j _).mpr hw, hf⟩

private theorem mom_unmarked_center {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {j : Fin d → ℤ} {ω : Realization d} (hq : ¬ momMarked p kit run h j ω) :
    ¬ failure p run h (good p kit run h) (momCellSite p h j) ω := by
  refine mom_unmarked_not_failure hq le_rfl (Nat.le_add_right _ _) ?_
  rw [latticePoint_momCellSite, dist_self]
  have := hierarchy_radius_pos p.S h
  linarith only [this]

/-- The centre of an unmarked cell is a good site: `𝒢_h(x_q)`. -/
theorem mom_unmarked_good {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {j : Fin d → ℤ} {ω : Realization d} (hq : ¬ momMarked p kit run h j ω) :
    good p kit run h (momCellSite p h j) ω :=
  not_not.mp fun hg => mom_unmarked_center hq (Or.inl hg)

/-- `T₀⁻¹ ≤ ρ_h ≤ T₀` on an unmarked cell, `T₀ = r_h^{δ₁}`. -/
theorem mom_unmarked_density {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {j : Fin d → ℤ} {ω : Realization d} (hq : ¬ momMarked p kit run h j ω)
    (hpos : ∀ x, 0 < (run.state h ω).fields.rho x) :
    ∀ x ∈ momCell (p.S.r h) j,
      (p.S.r h ^ p.K.delta1 p.α)⁻¹ ≤ (run.state h ω).fields.rho x ∧
        (run.state h ω).fields.rho x ≤ p.S.r h ^ p.K.delta1 p.α := by
  intro x hx
  have hr := hierarchy_radius_pos p.S h
  have hxc : x ∈ cube (latticePoint (momCellSite p h j)) (2 * p.S.r h) := by
    rw [latticePoint_momCellSite]
    rw [momCell_eq_pi hr] at hx
    intro i _
    have hi := hx i (mem_univ i)
    change p.S.r h * (j i : ℝ) - 2 * p.S.r h / 2 < x i ∧
      x i < p.S.r h * (j i : ℝ) + 2 * p.S.r h / 2
    exact ⟨by linarith only [hi.1, hr], by linarith only [hi.2, hr]⟩
  have hmax : max ((run.state h ω).fields.rho x) ((run.state h ω).fields.rho x)⁻¹ ≤
      p.S.r h ^ p.K.delta1 p.α :=
    not_lt.mp fun hlt => mom_unmarked_center hq (Or.inr ⟨x, hxc, hlt⟩)
  obtain ⟨h1, h2⟩ := max_le_iff.mp hmax
  have hT : 0 < p.S.r h ^ p.K.delta1 p.α := Real.rpow_pos_of_pos hr _
  exact ⟨(inv_le_comm₀ (hpos x) hT).mp h2, h1⟩

/-- The owner of a pending record of output `n + 1` is a record of a date in `[n - 7, n]`. -/
private theorem mom_pending_owner (c : RepairCtx d) {n : ℕ} {e : PendingEntry d}
    (he : e ∈ c.pendingNext n) :
    c.IsRecord e.owner ∧ e.owner.date ≤ n ∧ n + 1 ≤ e.owner.date + 8 := by
  have active (m : ℕ) (q : Record d) (hq : q ∈ c.activeAfter m) :
      c.IsRecord q ∧ q.date ≤ m := by
    induction m with
    | zero => exact ⟨hq.2, (show q.date = 0 from hq.1).le⟩
    | succ m ih =>
        rcases hq with hq | hq
        · exact ⟨hq.2, (show q.date = m + 1 from hq.1).le⟩
        · exact ⟨(ih hq.1).1, (ih hq.1).2.trans m.le_succ⟩
  rcases he with ⟨q, hq, y, r, _, rfl⟩ | ⟨_, α, _, _, q, hv, rfl⟩
  · have h := active n q hq.1
    have h9 : n + 1 < q.date + 9 := hq.2.1
    exact ⟨h.1, h.2, show n + 1 ≤ q.date + 8 by omega⟩
  · have h := active n q hv.1
    have h4 : n + 1 ≤ q.date + 4 := hv.2.1
    exact ⟨h.1, h.2, show n + 1 ≤ q.date + 8 by omega⟩

/-- **An unmarked cell misses `⋃𝒫_h`** (Section 14). The hypothesis `hrec` is the
second clause of the statement `p.records`(i) at the output `h = n + 1`: every point of a pending
region lies within `r_h` of the raw cluster of the owner. The hypothesis `hholes` bounds the
root balls of the holes through date `n` (`mom_hole_roots_small`); `hr`, `hL` are scale
inequalities of `mom_scale_thresholds`. -/
theorem mom_unmarked_pending {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {h : ℕ}
    (hd : 0 < d) (hrun : IsRunUpTo p kit P X run h) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω)
    (hr : ∀ k, 100 * Real.sqrt d ≤ p.S.r k) (hL : ∀ k, 100 * Real.sqrt d ≤ p.S.bigL k)
    (hholes : ∀ k < h, ∀ D ∈ holeSet (run.state k ω).labels,
      D.rootRadius ≤ p.S.r k / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius))
    (hrec : ∀ n, h = n + 1 → ∀ e ∈ (run.state (n + 1) ω).pending,
      ∀ x ∈ region ((RepairCtx.ofRun p (good p kit run) run ω).holes (n + 1))
          (eBall e.baseCenter e.baseRadius),
        ∀ ε : ℝ, 0 < ε →
          ∃ y ∈ (RepairCtx.ofRun p (good p kit run) run ω).cluster e.owner,
            vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε)
    {j : Fin d → ℤ} (hq : ¬ momMarked p kit run h j ω) :
    Disjoint (momCell (p.S.r h) j)
      (pendingMaterial (holes p (run.state h ω).labels) (run.state h ω).pending) := by
  rw [disjoint_left]
  intro x hx hmat
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hmat
  cases h with
  | zero =>
      rw [hrun.state_zero] at he
      exact notMem_empty _ he
  | succ n =>
      set c := RepairCtx.ofRun p (good p kit run) run ω with hc
      have hstep := hrun.step n (Nat.lt_succ_self n) ω hω
      have hown := mom_pending_owner c (n := n) (e := e) (by
        rw [← hstep.2.2.1]; exact he)
      have hrn : 0 < p.S.r (n + 1) := hierarchy_radius_pos p.S _
      obtain ⟨y, hy, hxy⟩ := hrec n rfl e he x hxe (p.S.r (n + 1) / 10)
        (div_pos hrn (by norm_num))
      obtain ⟨x0, hx0, hyx0⟩ := mem_iUnion₂.mp hy
      set k := e.owner.date with hk
      have hsd : 1 ≤ Real.sqrt d :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
      have hfail : x0 ∈ c.failureSites k := by
        obtain ⟨z, hz, hS⟩ := hown.1.1
        have hx0' : x0 ∈ (e.owner.sites : Set (Vec d)) := hx0
        rw [hS] at hx0'
        rcases Relation.ReflTransGen.cases_tail hx0' with h0 | ⟨_, _, h0⟩
        · exact h0 ▸ hz
        · exact h0.2.1
      have h100 (i : ℕ) : 100 ≤ p.S.r i := by
        refine le_trans ?_ (hr i)
        linarith only [hsd]
      obtain ⟨w, hw, hwf⟩ := UpdateRecords.witness_of_failureSite (p := p) (kit := kit) (run := run)
        (ω := ω) (h := k) (x := x0) (le_trans (by norm_num) (h100 k))
        (hholes k (Nat.lt_succ_of_le hown.2.1)) hfail
      refine mom_unmarked_not_failure hq (h' := k) (hown.2.1.trans n.le_succ) hown.2.2
        (w := w) ?_ hwf
      have hb : c.bRad k ≤ 0.66 * p.S.r (n + 1) := by
        have hkn : p.S.r k ≤ p.S.r n := hierarchy_radius_mono p.S hown.2.1
        have hrn' := hierarchy_radius_pos p.S n
        have hLn := hL n
        rw [ScaleParameters.bigL, le_div_iff₀ hrn'] at hLn
        have h1 : Real.sqrt d * p.S.r k ≤ Real.sqrt d * p.S.r n :=
          mul_le_mul_of_nonneg_left hkn (Real.sqrt_nonneg _)
        change 66 * Real.sqrt d * p.S.r k ≤ _
        linarith only [h1, hLn]
      have hxc : dist x (p.S.r (n + 1) • latticePoint j) ≤ p.S.r (n + 1) / 2 := by
        rw [momCell_eq_pi hrn] at hx
        refine (dist_pi_le_iff (half_pos hrn).le).mpr fun i => ?_
        have hi := hx i (mem_univ i)
        change dist (x i) (p.S.r (n + 1) * (j i : ℝ)) ≤ _
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
      have hy0 : dist x0 y ≤ c.bRad k := by
        rw [dist_comm]
        exact (UpdateRecords.dist_le_euclidean y x0).trans (le_of_lt hyx0)
      have hyx : dist y x ≤ p.S.r (n + 1) + p.S.r (n + 1) / 10 := by
        rw [dist_comm]
        exact (UpdateRecords.dist_le_euclidean x y).trans hxy.le
      have t1 := dist_triangle (latticePoint w) x0 (p.S.r (n + 1) • latticePoint j)
      have t2 := dist_triangle x0 y (p.S.r (n + 1) • latticePoint j)
      have t3 := dist_triangle y x (p.S.r (n + 1) • latticePoint j)
      have h100' := h100 (n + 1)
      linarith only [t1, t2, t3, hw, hy0, hyx, hxc, hb, h100', hrn]

/-- **The residual on an unmarked cell** (Section 14): (H4)(b) at `x_q`, since `q`
misses the pending material, gives `‖e_h‖_{L̲^{2d}(q)} ≤ ε_h L_h^{-5/4}/r_h`. -/
theorem mom_unmarked_residual {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {h : ℕ} {j : Fin d → ℤ} {ω : Realization d} (hq : ¬ momMarked p kit run h j ω)
    {D : Set (Hole d)}
    (h4 : ∀ z, good p kit run h z ω →
      GoodEventBounds p D h (run.sigma h) (run.state h ω) ω z)
    (hdisj : Disjoint (momCell (p.S.r h) j) (pendingMaterial D (run.state h ω).pending)) :
    avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
        (fun y => vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) y)) ≤
      ENNReal.ofReal (p.S.eps h * p.S.bigL h ^ (-(5 / 4 : ℝ)) / p.S.r h) := by
  have hr := hierarchy_radius_pos p.S h
  have hbound := (h4 _ (mom_unmarked_good hq)).2.2 (p.S.r h • latticePoint j) (by
    rw [latticePoint_momCellSite]
    intro y hy i hi
    have h' := hy i hi
    exact ⟨by linarith only [h'.1, hr], by linarith only [h'.2, hr]⟩)
  have hmeas : MeasurableSet (cube (p.S.r h • latticePoint j) (p.S.r h)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hcongr : avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
        ((pendingMaterial D (run.state h ω).pending)ᶜ.indicator fun y =>
          vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) y)) =
      avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
        (fun y => vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) y)) := by
    refine eLpNorm_congr_ae (Measure.ae_smul_measure ?_ _)
    filter_upwards [ae_restrict_mem hmeas] with y hy
    exact indicator_of_mem (s := (pendingMaterial D (run.state h ω).pending)ᶜ)
      (disjoint_left.mp hdisj (subset_closure hy)) _
  rw [hcongr] at hbound
  rw [ENNReal.ofReal_div_of_pos hr, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hr).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hbound

/-- At a large base exponent the root balls of the holes of an admissible hierarchy at stage `k`
have radius at most `r_k/4` (Section 7). -/
theorem mom_hole_roots_small (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (k : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S k H → ∀ D ∈ holeSet H,
        D.rootRadius ≤ S.r k / 4 ∧ D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) := by
  have h1 := hole_roots hd
  unfold ForHierarchyScales at h1 ⊢
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) h1
  obtain ⟨M, hM⟩ := mom_scale_thresholds K hd hα
  have e1 := h α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop M] with m a1 hm
  filter_upwards [a1] with η b1
  intro S hS k H hH D hD
  obtain ⟨⟨β, hβ, _, hrad, _⟩, _, _, hsub⟩ := b1 S hS k H hH D hD
  refine ⟨?_, hsub⟩
  have hC := (hM S (hS ▸ hm)).2.2.1 (β.generation - 1)
  have hlab := (hH.2.2.1 β hβ).2
  have hτ := mom_tau_pos K hα
  set r := S.r (β.generation - 1) with hr
  have hrpos : 0 < r := hierarchy_radius_pos S _
  have hsmall : r ^ (-(2.25 * K.tau α)) ≤ 1 / 12 := by
    have h2 : r ^ (-(2.25 * K.tau α)) ≤ r ^ (-(0.20 * K.tau α)) :=
      Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) (by linarith only [hτ])
    rw [Real.rpow_neg hrpos.le (0.20 * K.tau α)] at h2
    refine h2.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) hC)
  have hgen : S.r β.generation ≤ S.r k := hierarchy_radius_mono S (hH.1.1 β hβ).2.2
  have h3 : cRad d * β.radius ≤ 1 / 12 * S.r k :=
    hlab.trans (mul_le_mul hsmall hgen (hierarchy_radius_pos S _).le (by norm_num))
  rw [hrad]
  linarith only [h3]

end IsotropicDrift.Construction

end

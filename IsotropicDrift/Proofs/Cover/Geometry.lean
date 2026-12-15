/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Density
public import IsotropicDrift.Proofs.Cover.GoodDrift
public import IsotropicDrift.Proofs.Cover.Marks
public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Holes.HoleRoots

/-!
# The cover of the pending material and of the large densities

The deterministic part of Section 15: at a radius `R = 3^m` in the dyadic window
`(D/2, D]`, the marked boxes cover every point where the density of a stage in `[N_- - 8, N_+]`
exceeds the mark level, and the pending material of stage `n(m)`.
-/

@[expose] public section

open Finset MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The scale facts at `R = 3^m`, `D/2 < R ≤ D` (Section 15). -/
structure AtRadius {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (D : ℝ)
    (m : ℕ) : Prop where
  large : LargeRadius S D
  lower : D / 2 < (3 : ℝ) ^ m
  upper : (3 : ℝ) ^ m ≤ D
  one_le : 1 ≤ m
  from_stage : stageOf S (D / 2) ≤ S.stage m
  to_stage : S.stage m ≤ stageOf S D
  nine : 9 ≤ S.stage m
  r_le : S.r (S.stage m) ≤ ((3 : ℝ) ^ m) ^ (1 - K.tau α / 4)
  le_r_pow : (3 : ℝ) ^ m ≤ S.r (S.stage m) ^ (1 + K.tau α)
  pow_le_r : ((3 : ℝ) ^ m) ^ (1 - K.tau α) ≤ S.r (S.stage m)
  m_le : S.m (S.stage m) ≤ m
  five : 5 ≤ ((3 : ℝ) ^ m) ^ (K.tau α / 8)

theorem atRadius {K : DimensionalConstants d} {α : ℝ} {E : ExtraConstants d}
    {S : ScaleParameters K α} (hS : LargeBase E S) {D : ℝ} (hD : LargeRadius S D) {m : ℕ}
    (h1 : D / 2 < (3 : ℝ) ^ m) (h2 : (3 : ℝ) ^ m ≤ D) (hm : 1 ≤ m) : AtRadius S D m := by
  have hτ : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  have hτmax : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  set τ := K.tau α with hτdef
  set R : ℝ := (3 : ℝ) ^ m with hR
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hD0 : 0 < D := hR0.trans_le h2
  have he : 0 ≤ 1 - τ / 4 := by linarith only [hτmax]
  have hlow : S.r (stageOf S (D / 2)) ≤ R ^ (1 - τ / 4) :=
    hD.low.trans (Real.rpow_le_rpow (by positivity) h1.le he)
  have hN : stageOf S R = S.stage m := stageOf_three_pow S m
  have hfrom : stageOf S (D / 2) ≤ S.stage m := hN ▸ le_stageOf S hlow
  have hrle : S.r (S.stage m) ≤ R ^ (1 - τ / 4) := hN ▸ r_stageOf_le S hlow
  have hto : S.stage m ≤ stageOf S D :=
    le_stageOf S (hrle.trans (Real.rpow_le_rpow hR0.le h2 he))
  have hlt : R ^ (1 - τ / 4) < S.r (S.stage m + 1) := hN ▸ lt_r_succ_stageOf S R
  set N := S.stage m with hNdef
  have hr1 : 1 ≤ S.r N := one_le_r S N
  have hr0 : 0 < S.r N := r_pos S N
  have hRr : R ≤ S.r N ^ (1 + τ) := by
    have h3 : S.r (N + 1) ≤ S.r N ^ ((1 + τ) * (1 - τ / 4)) := by
      calc
        S.r (N + 1) ≤ 3 * S.r N ^ (1 + τ / 2) := hS.growth_upper N
        _ ≤ S.r N ^ (τ / 8) * S.r N ^ (1 + τ / 2) :=
          mul_le_mul_of_nonneg_right (hS.three N) (Real.rpow_nonneg hr0.le _)
        _ = S.r N ^ (τ / 8 + (1 + τ / 2)) := (Real.rpow_add hr0 _ _).symm
        _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
          have h := mul_le_mul_of_nonneg_left hτmax hτ.le
          nlinarith only [h, hτ]
    have h4 := (hlt.trans_le h3).le
    rw [Real.rpow_mul hr0.le] at h4
    exact (Real.rpow_le_rpow_iff hR0.le (Real.rpow_nonneg hr0.le _)
      (by linarith only [hτmax])).mp h4
  have hrR : R ^ (1 - τ) ≤ S.r N := by
    have h := Real.rpow_le_rpow hR0.le hRr (show 0 ≤ 1 - τ by linarith only [hτmax])
    rw [← Real.rpow_mul hr0.le] at h
    refine h.trans ((Real.rpow_le_rpow_of_exponent_le hr1 ?_).trans_eq (Real.rpow_one _))
    nlinarith only [sq_nonneg τ]
  have hmN : S.m N ≤ m := by
    have h : S.r N ≤ R := hrle.trans
      ((Real.rpow_le_rpow_of_exponent_le hR1 (show 1 - τ / 4 ≤ 1 by linarith only [hτ])).trans_eq
        (Real.rpow_one _))
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h
  have hfive : 5 ≤ R ^ (τ / 8) := by
    have h3 := Real.rpow_le_rpow (by positivity) h1.le
      (show 0 ≤ τ / 8 by linarith only [hτ])
    rw [Real.div_rpow hD0.le (by norm_num)] at h3
    have h4 : (2 : ℝ) ^ (τ / 8) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show τ / 8 ≤ 1 by linarith only [hτmax])).trans_eq (Real.rpow_one 2)
    have h5 : 5 ≤ D ^ (τ / 8) / 2 ^ (τ / 8) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      exact (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans
        (le_trans (by norm_num) hD.gap)
    exact h5.trans h3
  exact ⟨hD, h1, h2, hm, hfrom, hto, le_trans hD.nine hfrom, hrle, hRr, hrR, hmN, hfive⟩

/-- The radius `ρ_* = 4√d R^{1-τ/8}` of the exceptional balls. -/
noncomputable def ballRadius (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ :=
  4 * Real.sqrt d * (3 : ℝ) ^ ((1 - τ / 8) * m)

/-- The union `B_*` of the balls of radius `ρ_*` about the centers. -/
def exceptional (τ : ℝ) (m : ℕ) (centers : Finset (PDE.Vec d)) : Set (PDE.Vec d) :=
  ⋃ x ∈ centers, eBall x (ballRadius d τ m)

private theorem rpow_three (τ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ ((1 - τ / 8) * m) = ((3 : ℝ) ^ m) ^ (1 - τ / 8) := by
  rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]

theorem vecEuclideanNorm_le_of_coord {v : PDE.Vec d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, |v i| ≤ t) : PDE.vecEuclideanNorm v ≤ Real.sqrt d * t := by
  have h1 : ‖v‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact h i
  exact (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm v).trans
    (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The marked boxes meeting `4D□₀` have their centers in `centers`. -/
def CoversMarks (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (τ δ D : ℝ) (N₀ N₁ : ℕ)
    (centers : Finset (PDE.Vec d)) (ω : Ω) : Prop :=
  ∀ (c : Fin d → Fin 4), ∀ i ∈ boxIdx d τ D,
    Marked bad run a bs (boxSide τ D) (markLevel δ D) N₀ N₁ (colored c i) ω →
      boxCenter (boxSide τ D) (colored c i) ∈ centers

/-- A point of `4D□₀` where a density exceeds the mark level lies within the half-diagonal of a
box of a center (Section 15). -/
theorem exists_center_near (Dat : IsCoverData p kit P run a bs bad) {D : ℝ} {m : ℕ}
    (hR : AtRadius p.S D m) {centers : Finset (PDE.Vec d)} {ω : Ω}
    (hc : CoversMarks bad run a bs (p.K.tau p.α) (p.K.delta p.α) D
      (stageOf p.S (D / 2) - 8) (stageOf p.S D) centers ω)
    {x : PDE.Vec d} (hx : x ∈ cube 0 (4 * D)) {n : ℕ}
    (hn : n ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D))
    (hT : markLevel (p.K.delta p.α) D <
      max (regRho bad run a bs n ω x) (regRho bad run a bs n ω x)⁻¹) :
    ∃ z ∈ centers, PDE.vecEuclideanNorm (x - z) ≤
      Real.sqrt d * ((3 : ℝ) ^ m) ^ (1 - p.K.tau p.α / 8) := by
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hτmax : p.K.tau p.α ≤ 1 / 128 := p.K.tau_bounds.1
  set τ := p.K.tau p.α with hτdef
  have hR0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hD1 : 1 ≤ D := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans hR.upper
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  set H := boxSide τ D with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos hD0 _
  let y : Fin d → ℤ := fun j => round (x j / H)
  have hxy (j : Fin d) : |x j - H * (y j : ℝ)| ≤ H / 2 := by
    have h := abs_sub_round (x j / H)
    have heq : x j - H * (y j : ℝ) = H * (x j / H - (y j : ℝ)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hH0]
    exact (mul_le_mul_of_nonneg_left h hH0.le).trans_eq (by ring)
  have hmark : Marked bad run a bs H (markLevel (p.K.delta p.α) D)
      (stageOf p.S (D / 2) - 8) (stageOf p.S D) y ω := by
    have hcont := continuous_regRho Dat n ω
    have hopen : IsOpen {z | markLevel (p.K.delta p.α) D <
        max (regRho bad run a bs n ω z) (regRho bad run a bs n ω z)⁻¹} :=
      isOpen_lt continuous_const (hcont.max (hcont.inv₀ fun z => (regRho_pos Dat n ω z).ne'))
    have hcl : x ∈ closure (cube (boxCenter H y) H) := by
      rw [Foundations.PoincareForms.cube_eq_metric_ball _ hH0,
        closure_ball _ (by positivity : H / 2 ≠ 0), Metric.mem_closedBall,
        dist_pi_le_iff (by positivity)]
      exact fun j => by
        rw [Real.dist_eq]
        exact hxy j
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ hopen hT
    exact ⟨n, hn, z, hz2, hz1⟩
  obtain ⟨c, i, hi, hyi⟩ := exists_colored_mem (τ := τ) hD1 hτ.le hxy hx
  have hz := hc c i hi (hyi ▸ hmark)
  rw [← hyi] at hz
  refine ⟨boxCenter H y, hz, ?_⟩
  have h1 := vecEuclideanNorm_le_of_coord (v := x - boxCenter H y) (t := H / 2)
    (by positivity) hxy
  have h2 : H ≤ 2 * ((3 : ℝ) ^ m) ^ (1 - τ / 8) := by
    have he : 0 ≤ 1 - τ / 8 := by linarith only [hτmax]
    have h3 : D ≤ 2 * (3 : ℝ) ^ m := by linarith only [hR.lower]
    refine (Real.rpow_le_rpow hD0.le h3 he).trans ?_
    rw [Real.mul_rpow (by norm_num) hR0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show 1 - τ / 8 ≤ 1 by linarith only [hτ])).trans_eq (Real.rpow_one 2)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  linarith only [h2]

/-- The second bound of `t.structure`(ii) off `B_*` (Section 15). -/
theorem density_bound (Dat : IsCoverData p kit P run a bs bad) (hd : 0 < d) {D : ℝ}
    {m : ℕ} (hR : AtRadius p.S D m) {centers : Finset (PDE.Vec d)} {ω : Ω} (hω : ω ∉ bad)
    (hc : CoversMarks bad run a bs (p.K.tau p.α) (p.K.delta p.α) D
      (stageOf p.S (D / 2) - 8) (stageOf p.S D) centers ω)
    {x : PDE.Vec d} (hx : x ∈ cube 0 (2 * (3 : ℝ) ^ m))
    (hxB : x ∉ exceptional (p.K.tau p.α) m centers) :
    let ρ := (run.state (p.S.stage m) (realize a bs ω)).fields.rho
    ρ x + (ρ x)⁻¹ ≤ (3 : ℝ) ^ (p.K.delta p.α * m) := by
  intro ρ
  set τ := p.K.tau p.α with hτdef
  set δ := p.K.delta p.α with hδdef
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  have hR0 : (0 : ℝ) < R := by positivity
  have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := hR0.trans_le hR.upper
  have hδ : 0 ≤ δ := by
    have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
    rw [hδdef, p.K.delta_eq]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hx4 : x ∈ cube 0 (4 * D) := by
    intro i _
    have h := hx i (mem_univ _)
    have hu := hR.upper
    simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at h ⊢
    exact ⟨by linarith only [h.1, hu, hD0], by linarith only [h.2, hu, hD0]⟩
  have hn : p.S.stage m ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D) :=
    Finset.mem_Icc.mpr ⟨(Nat.sub_le _ _).trans hR.from_stage, hR.to_stage⟩
  have hρ : regRho bad run a bs (p.S.stage m) ω x = ρ x := regRho_of_notMem hω x
  have hle : max (ρ x) (ρ x)⁻¹ ≤ markLevel δ D := by
    by_contra! hlt
    rw [← hρ] at hlt
    obtain ⟨z, hz, hdist⟩ := exists_center_near Dat hR hc hx4 hn hlt
    refine hxB (mem_iUnion₂.mpr ⟨z, hz, lt_of_le_of_lt hdist ?_⟩)
    unfold ballRadius
    rw [rpow_three, ← hRdef]
    have h1 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have h2 : 0 < R ^ (1 - τ / 8) := Real.rpow_pos_of_pos hR0 _
    have h3 := mul_pos h1 h2
    linarith only [h3]
  have hT : 2 * markLevel δ D ≤ R ^ δ := by
    have h : (D / 2) ^ δ ≤ R ^ δ := Real.rpow_le_rpow (by positivity) hR.lower.le hδ
    have h0 : 0 ≤ R ^ δ := Real.rpow_nonneg hR0.le _
    unfold markLevel
    linarith only [h, h0]
  have h3 : (3 : ℝ) ^ (δ * m) = R ^ δ := by
    rw [hRdef, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_comm]
  rw [h3]
  have h1 := (le_max_left (ρ x) (ρ x)⁻¹).trans hle
  have h2 := (le_max_right (ρ x) (ρ x)⁻¹).trans hle
  linarith only [h1, h2, hT]

/-- A pending entry of stage `n + 1` has an owner which is a record of a date in
`[n - 7, n]` (Section 13). -/
private theorem pending_owner (c : RepairCtx d) (n : ℕ) {e : PendingEntry d}
    (he : e ∈ c.pendingNext n) :
    c.IsRecord e.owner ∧ e.owner.date ≤ n ∧ n + 1 ≤ e.owner.date + 8 := by
  have hact : ∀ k, ∀ q ∈ c.activeAfter k, c.IsRecord q ∧ q.date ≤ k := by
    intro k
    induction k with
    | zero =>
      intro q hq
      rw [RepairCtx.activeAfter] at hq
      exact ⟨hq.2, hq.1.le⟩
    | succ k ih =>
      intro q hq
      rw [RepairCtx.activeAfter] at hq
      rcases hq with hq | hq
      · exact ⟨hq.2, hq.1.le⟩
      · exact ⟨(ih q hq.1).1, (ih q hq.1).2.trans (Nat.le_succ k)⟩
  rcases he with he | he
  · obtain ⟨q, hq, y, r, _, rfl⟩ := he
    have h := hact n q hq.1
    have h9 : n + 1 < q.date + 9 := hq.2.1
    exact ⟨h.1, h.2, show n + 1 ≤ q.date + 8 by omega⟩
  · obtain ⟨_, α, _, _, q, hv, rfl⟩ := he
    have h := hact n q hv.1
    have h4 : n + 1 ≤ q.date + 4 := hv.2.1
    exact ⟨h.1, h.2, show n + 1 ≤ q.date + 8 by omega⟩

/-- The pending material of stage `n(m)` meeting `2□_m` lies in `B_*`
(Section 15). The hypothesis `hrec` is Proposition `p.records`(i), and `hholes` is
the root bound of `d.bigobstacle`. -/
theorem pending_subset (Dat : IsCoverData p kit P run a bs bad) (hd : 0 < d)
    (hS : LargeBase p.E p.S) {D : ℝ} {m : ℕ}
    (hR : AtRadius p.S D m) {centers : Finset (PDE.Vec d)} {ω : Ω} (hω : ω ∉ bad)
    (hc : CoversMarks bad run a bs (p.K.tau p.α) (p.K.delta p.α) D
      (stageOf p.S (D / 2) - 8) (stageOf p.S D) centers ω)
    (hgood : ∀ n ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D), ∀ z ∈ points d D,
      good p kit run n z (realize a bs ω))
    (hholes : ∀ n (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ E ∈ holeSet H,
      E.rootRadius ≤ p.S.r n ∧ E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius))
    (hrec : ∀ e ∈ (run.state (p.S.stage m) (realize a bs ω)).pending,
      ∀ x ∈ region (holes p (run.state (p.S.stage m) (realize a bs ω)).labels)
          (eBall e.baseCenter e.baseRadius),
        ∀ ε : ℝ, 0 < ε → ∃ y ∈ (RepairCtx.ofRun p (good p kit run) run
            (realize a bs ω)).cluster e.owner,
          PDE.vecEuclideanNorm (x - y) < p.S.r (p.S.stage m) + ε)
    {x : PDE.Vec d} (hx : x ∈ cube 0 (2 * (3 : ℝ) ^ m))
    (hxP : x ∈ pendingMaterial
      (holes p (run.state (p.S.stage m) (realize a bs ω)).labels)
      (run.state (p.S.stage m) (realize a bs ω)).pending) :
    x ∈ exceptional (p.K.tau p.α) m centers := by
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hτmax : p.K.tau p.α ≤ 1 / 128 := p.K.tau_bounds.1
  set τ := p.K.tau p.α with hτdef
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  set N := p.S.stage m with hNdef
  have hR0 : (0 : ℝ) < R := by positivity
  have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := hR0.trans_le hR.upper
  set c := RepairCtx.ofRun p (good p kit run) run (realize a bs ω) with hcdef
  simp only [pendingMaterial, mem_iUnion, exists_prop] at hxP
  obtain ⟨e, he, hxe⟩ := hxP
  have h9 : 9 ≤ N := hR.nine
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hpend : e ∈ c.pendingNext n := by
    have hstep := (Dat.run_spec.step n _ (Dat.good_space ω hω)).2.2.1
    rw [← hn] at hstep
    rw [hcdef, ← hstep]
    exact he
  obtain ⟨hq, hdn, hdN⟩ := pending_owner c n hpend
  set q := e.owner with hqdef
  set h := q.date with hhdef
  have hhN : h + 1 ≤ N := by omega
  have hNh : N ≤ h + 8 := by omega
  have hrN : p.S.r N ≤ R ^ (1 - τ / 4) := hR.r_le
  have hrr : p.S.r h ≤ p.S.r N := r_mono p.S (by omega)
  obtain ⟨x₀, hx₀f, hsites⟩ := hq.1
  have hx₀S : x₀ ∈ (q.sites : Set (PDE.Vec d)) := by
    rw [hsites]
    exact Relation.ReflTransGen.refl
  have hbpos : 0 < c.bRad h := by
    have h1 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have h2 : 0 < c.p.S.r h := r_pos p.S h
    unfold RepairCtx.bRad
    positivity
  have hx₀K : x₀ ∈ c.cluster q := by
    refine mem_iUnion₂.mpr ⟨x₀, hx₀S, ?_⟩
    change PDE.vecEuclideanNorm (x₀ - x₀) < c.bRad h
    rw [sub_self]
    have : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 := by
      have h := PDE.vecEuclideanNorm_smul (0 : ℝ) (0 : PDE.Vec d)
      rwa [zero_smul, abs_zero, zero_mul] at h
    rw [this]
    exact hbpos
  have hA : c.aRad h ≤ p.S.r N := by
    have h1 : c.aRad h ≤ p.S.r (h + 1) := hS.cluster h
    exact h1.trans (r_mono p.S hhN)
  have hxx₀ : PDE.vecEuclideanNorm (x - x₀) ≤ 2 * p.S.r N := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := hrec e he x hxe ε hε
    have hdiam := hq.2 y hy x₀ hx₀K
    have htri := PDE.vecEuclideanNorm_add_le (x - y) (y - x₀)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hxy, hdiam, hA]
  have h5 : 5 ≤ R ^ (τ / 8) := hR.five
  have hsplit : R ^ (1 - τ / 4) * R ^ (τ / 8) = R ^ (1 - τ / 8) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have hsmall : 25 * p.S.r N ≤ R := by
    have h25 : 25 ≤ R ^ (τ / 4) := by
      have h := mul_le_mul h5 h5 (by norm_num) (by linarith only [h5])
      rw [← Real.rpow_add hR0, show τ / 8 + τ / 8 = τ / 4 by ring] at h
      exact le_trans (by norm_num) h
    have h := mul_le_mul h25 hrN (r_pos p.S N).le (Real.rpow_nonneg hR0.le _)
    rwa [← Real.rpow_add hR0, show τ / 4 + (1 - τ / 4) = 1 by ring, Real.rpow_one] at h
  have hcoord (z : PDE.Vec d) (t : ℝ) (hz : PDE.vecEuclideanNorm (x - z) ≤ t)
      (ht : t ≤ 4 * p.S.r N) : z ∈ cube 0 (4 * D) := by
    intro i _
    have h1 := hx i (mem_univ _)
    have h2 : |x i - z i| ≤ t := by
      have h3 : ‖(x - z) i‖ ≤ ‖x - z‖ := norm_le_pi_norm (x - z) i
      exact h3.trans ((PDE.norm_le_vecEuclideanNorm (x - z)).trans hz)
    have h3 := abs_le.mp h2
    have hu := hR.upper
    simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at h1 ⊢
    exact ⟨by linarith only [h1.1, h3.2, ht, hsmall, hu, hD0, hR0],
      by linarith only [h1.2, h3.1, ht, hsmall, hu, hD0, hR0]⟩
  have hx₀D : x₀ ∈ cube 0 (4 * D) :=
    hcoord x₀ _ hxx₀ (by linarith only [r_pos p.S N])
  have hdate : h ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D) := by
    have h1 := hR.from_stage
    have h2 := hR.to_stage
    rw [← hNdef] at h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rcases hx₀f with ⟨w, hw, hbad⟩ | ⟨E, hE, hroot, _, y, hy, hsup⟩
  · refine absurd (hgood h hdate w (mem_points ?_)) hbad
    rw [← hw]
    intro i _
    have h1 := hx₀D i (mem_univ _)
    simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo] at h1 ⊢
    exact ⟨by linarith only [h1.1, hD0], by linarith only [h1.2, hD0]⟩
  · have hadm := ((Dat.induction_spec h).h2 _ (Dat.good_space ω hω)).1
    obtain ⟨hrad, hcar⟩ := hholes h _ hadm E hE
    have hyx₀ : PDE.vecEuclideanNorm (y - x₀) < 1.01 * p.S.r N := by
      have h1 : PDE.vecEuclideanNorm (y - E.rootCenter) < 1.01 * E.rootRadius := hcar hy
      rw [← hroot] at h1
      exact h1.trans_le (mul_le_mul_of_nonneg_left (hrad.trans hrr) (by norm_num))
    have hxy : PDE.vecEuclideanNorm (x - y) ≤ 3.01 * p.S.r N := by
      have htri := PDE.vecEuclideanNorm_add_le (x - x₀) (x₀ - y)
      rw [sub_add_sub_cancel] at htri
      have hsym : PDE.vecEuclideanNorm (x₀ - y) = PDE.vecEuclideanNorm (y - x₀) := by
        have h := PDE.vecEuclideanNorm_smul (-1 : ℝ) (y - x₀)
        rwa [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at h
      linarith only [htri, hsym, hyx₀, hxx₀]
    have hyD : y ∈ cube 0 (4 * D) := hcoord y _ hxy (by linarith only [r_pos p.S N])
    have hρ : regRho bad run a bs h ω y =
        (run.state h (realize a bs ω)).fields.rho y := regRho_of_notMem hω y
    have hT : markLevel (p.K.delta p.α) D <
        max (regRho bad run a bs h ω y) (regRho bad run a bs h ω y)⁻¹ := by
      rw [hρ]
      refine lt_of_le_of_lt ?_ hsup
      change markLevel (p.K.delta p.α) D ≤ p.S.r h ^ p.K.delta1 p.α
      have hδ1 : 0 < p.K.delta1 p.α := by
        rw [p.K.delta1_eq]
        exact div_pos hτ (mul_pos (by norm_num) (by exact_mod_cast hd))
      have hδ : 0 ≤ p.K.delta p.α := by
        rw [p.K.delta_eq]
        exact div_nonneg (sq_nonneg _) (by positivity)
      have hδle : p.K.delta p.α ≤ p.K.delta1 p.α / 2 := by
        change p.K.tau p.α * p.K.delta1 p.α / 16 ≤ p.K.delta1 p.α / 2
        rw [← hτdef]
        have h := mul_le_mul_of_nonneg_right hτmax hδ1.le
        linarith only [h, hδ1]
      have h1 : markLevel (p.K.delta p.α) D ≤ R ^ p.K.delta p.α := by
        have h : (D / 2) ^ p.K.delta p.α ≤ R ^ p.K.delta p.α :=
          Real.rpow_le_rpow (by positivity) hR.lower.le hδ
        have h0 : 0 ≤ (D / 2) ^ p.K.delta p.α := Real.rpow_nonneg (by positivity) _
        unfold markLevel
        linarith only [h, h0]
      have h2 : R ^ (1 / 2 : ℝ) ≤ p.S.r h := by
        have hexp := hS.exponent n h (by omega) (by omega)
        rw [← hn] at hexp
        have hlogN : Real.log (R ^ (1 - τ)) ≤ Real.log (p.S.r N) :=
          Real.log_le_log (Real.rpow_pos_of_pos hR0 _) hR.pow_le_r
        rw [Real.log_rpow hR0] at hlogN
        have hlr (j : ℕ) : Real.log (p.S.r j) = (p.S.m j : ℝ) * Real.log 3 := by
          rw [ScaleParameters.r, Real.log_pow]
        rw [hlr] at hlogN
        have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hLR : 0 ≤ Real.log R := Real.log_nonneg hR1
        refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hR0 _) (r_pos p.S h)).mp ?_
        rw [Real.log_rpow hR0, hlr]
        have h4 := mul_le_mul_of_nonneg_right hexp.le h3
        have h5 : (0.99 : ℝ) * Real.log R ≤ (1 - τ) * Real.log R :=
          mul_le_mul_of_nonneg_right (by linarith only [hτmax]) hLR
        linarith only [h4, h5, hlogN, hLR]
      refine h1.trans ?_
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hR0.le _) h2 hδ1.le
      rw [← Real.rpow_mul hR0.le] at h3
      refine (Real.rpow_le_rpow_of_exponent_le hR1 ?_).trans h3
      linarith only [hδle]
    obtain ⟨z, hz, hyz⟩ := exists_center_near Dat hR hc hyD hdate hT
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    change PDE.vecEuclideanNorm (x - z) < ballRadius d τ m
    have htri := PDE.vecEuclideanNorm_add_le (x - y) (y - z)
    rw [sub_add_sub_cancel] at htri
    unfold ballRadius
    rw [rpow_three, ← hRdef]
    have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    have h2 : 0 < R ^ (1 - τ / 8) := Real.rpow_pos_of_pos hR0 _
    have h3 : 5 * p.S.r N ≤ R ^ (1 - τ / 8) := by
      rw [← hsplit, mul_comm (R ^ (1 - τ / 4))]
      exact mul_le_mul h5 hrN (r_pos p.S N).le (Real.rpow_nonneg hR0.le _)
    have h4 : R ^ (1 - τ / 8) ≤ Real.sqrt d * R ^ (1 - τ / 8) :=
      le_mul_of_one_le_left h2.le h1
    linarith only [htri, hxy, hyz, h3, h4, h2, r_pos p.S N]

end IsotropicDrift.Cover

end

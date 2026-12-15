/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageSeed
import IsotropicDrift.Proofs.Excess.FailureCover
import IsotropicDrift.Foundations.EnergyCore.ChangedSet
import IsotropicDrift.Foundations.Params.Exponents

/-! # The set `D_0` left unchanged (Section 12)

`D_0 = Q ∖ F` misses the pending regions of both stages and the new label balls; it misses the
bad tiles and the bad holes of stage `n`; and the two cube coefficients agree there with the
stage coefficients. -/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext : ℝ}

/-- The seed of Step 2 on the cube `Q`. -/
@[expose] def stageSeed (p : ConstructionParams d) (run : Run d) (ω : Realization d) (n : ℕ)
    (Q : Set (Vec d)) : Set (Vec d) :=
  stepSeed p n Q (stripW p n) (run.state n ω) (run.state (n + 1) ω)

/-- `F = F(Σ) ∩ Q̄`. -/
@[expose] def stageF (p : ConstructionParams d) (run : Run d) (ω : Realization d) (n : ℕ)
    (Q : Set (Vec d)) : Set (Vec d) :=
  markedClosure (run.state (n + 1) ω).labels (n + 1) (stageSeed p run ω n Q) ∩ closure Q

theorem stageSeed_subset_markedClosure (p : ConstructionParams d) (run : Run d)
    (ω : Realization d) (n : ℕ) (Q : Set (Vec d)) :
    stageSeed p run ω n Q ⊆
      markedClosure (run.state (n + 1) ω).labels (n + 1) (stageSeed p run ω n Q) := by
  have hmono : Monotone (markedClosureSteps (run.state (n + 1) ω).labels
      (stageSeed p run ω n Q) (n + 1)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [markedClosureSteps]
    exact subset_union_left
  exact hmono (Nat.zero_le _)

theorem notMem_stageSeed {Q : Set (Vec d)} {x : Vec d}
    (hx : x ∈ Q \ stageF p run ω n Q) : x ∉ stageSeed p run ω n Q := fun h =>
  hx.2 ⟨stageSeed_subset_markedClosure p run ω n Q h, subset_closure hx.1⟩

/-- `D_0` misses the pending regions of `𝒫_n` and `𝒫_{n+1}`. -/
theorem notMem_pendingMaterial {Q : Set (Vec d)} {x : Vec d}
    (hx : x ∈ Q \ stageF p run ω n Q) {s : ℕ} (hs : s = n ∨ s = n + 1) :
    x ∉ pendingMaterial (holes p (run.state s ω).labels) (run.state s ω).pending := by
  intro h
  obtain ⟨e, h⟩ := mem_iUnion.mp h
  obtain ⟨he, h⟩ := mem_iUnion.mp h
  have hreg : x ∈ seedRegions (holes p (run.state s ω).labels) (run.state s ω).pending Q :=
    mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, mem_iUnion.mpr
      ⟨⟨x, h, subset_closure hx.1⟩, subset_closure h⟩⟩⟩
  refine notMem_stageSeed hx ?_
  rcases hs with rfl | rfl
  · exact Or.inl (Or.inl (Or.inr hreg))
  · exact Or.inl (Or.inr hreg)

/-- `D_0` misses the balls of radius `1.01 r̃` about the new labels. -/
theorem notMem_new_ball (D : StageData p kit P X run ω n z Cu CI) {Q : Set (Vec d)}
    {x : Vec d} (hx : x ∈ Q \ stageF p run ω n Q)
    {γ : GroupBall d} (hγ : γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n)
    {α : CandBall d} (hα : α ∈ γ.ancestry) :
    x ∉ eBall α.center (1.01 * α.radius) := by
  intro h
  let β : Label d := ⟨α.center, α.radius, n + 1⟩
  have hβ : β ∈ (run.state (n + 1) ω).labels := by
    rw [D.step_labels le_rfl]
    exact Or.inr ⟨γ, hγ, α, hα, rfl⟩
  have hr := (D.admissible.1.1 β hβ).1
  change 0 < α.radius at hr
  refine notMem_stageSeed hx (Or.inr (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨hβ, rfl⟩, ?_⟩⟩))
  change vecEuclideanNorm (x - α.center) ≤ 12 * (cRad d * α.radius)
  have hc : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [this]
  change vecEuclideanNorm (x - α.center) < 1.01 * α.radius at h
  have h1 := mul_le_mul_of_nonneg_right (show (1.01 : ℝ) ≤ 12 * cRad d by
    linarith only [hc]) hr.le
  rw [mul_assoc] at h1
  exact h.le.trans h1

/-- `e.en.D0`: the cube coefficients agree with the stage coefficients on `D_0`, and `D_0^♭`
misses the old obstacle and the new removed set. -/
theorem StageData.changed_set (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hA : 6 * p.K.rSep ≤ A) (Q : Set (Vec d)) (σ₀ σ₁ : ℝ) :
    EqOn (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω σ₀ Q)
        ((run.state n ω).coeff ω) (Q \ stageF p run ω n Q) ∧
      EqOn (cubeCoeff p.K (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω) ω σ₁ Q)
        ((run.state (n + 1) ω).coeff ω) (Q \ stageF p run ω n Q) ∧
      Disjoint ((Q \ stageF p run ω n Q) \
          ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels |
            (eBall β.center (p.K.rSep * β.radius) ∩ Q).Nonempty ∧
            ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty ∧
            β ∉ markedLabels (run.state (n + 1) ω).labels (n + 1) (stageSeed p run ω n Q)},
          closedEBall β.center (6 * (cRad d * β.radius)))
        (oldObstacle p (run.state n ω).labels ∪
          removedSet p (n + 1) (run.state (n + 1) ω).labels) := by
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr0 := scale_r_pos p.S n
  have hc : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [this]
  have hrs : 0 ≤ p.K.rSep := (mul_nonneg (by norm_num)
    (zero_le_one.trans hc)).trans p.K.rSep_ge
  refine Foundations.EnergyCore.cubeCoeff_eqOn_and_disjoint_on_changed_set (p := p) n
    (Q := Q) (w := stripW p n) (σ₀ := σ₀) (σ₁ := σ₁) (st₀ := run.state n ω)
    (st₁ := run.state (n + 1) ω) (ω := ω) (D.labels_mono (Nat.le_succ n)) ?_ ?_
  · intro β hβ
    obtain ⟨hpos, hle⟩ := D.radius_le hS hβ
    refine ⟨hpos.le, ?_⟩
    have h1 : β.radius ≤ rBar p n := (le_mul_of_one_le_left hpos.le hc).trans hle
    have h2 : 6 * p.K.rSep ≤ p.S.r n ^ (0.01 * p.K.tau p.α) :=
      scale_const_le hS n hA (tau_div_le hd hτ.le (by linarith only [hτ]))
    have h3 := mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hr0.le (1 - 1.75 * p.K.tau p.α))
    rw [← Real.rpow_add hr0, show 0.01 * p.K.tau p.α + (1 - 1.75 * p.K.tau p.α) =
      1 - 1.74 * p.K.tau p.α by ring] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrs)
    unfold rBar at h4
    unfold stripW
    linarith only [h3, h4]
  · have hball : ∀ t : ℝ, t < 4 → ∀ H ⊆ (run.state (n + 1) ω).labels,
        ballUnion t H ⊆ ⋃ β ∈ (run.state (n + 1) ω).labels,
          eBall β.center (4 * (cRad d * β.radius)) := by
      intro t ht H hH x hx
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have hpos := (D.radius_le hS (hH hβ)).1
      refine mem_iUnion₂.mpr ⟨β, hH hβ, ?_⟩
      change vecEuclideanNorm (x - β.center) < t * β.radius at hxβ
      change vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius)
      have h := mul_le_mul_of_nonneg_right
        (show t ≤ 4 * cRad d by linarith only [ht, hc]) hpos.le
      rw [mul_assoc] at h
      exact hxβ.trans_le h
    refine union_subset ?_ ?_
    · exact (hG.nesting n _ (D.admissible_at (Nat.le_succ n))).trans
        (hball 2.6 (by norm_num) _ (D.labels_mono (Nat.le_succ n)))
    · exact (hG.removed (n + 1) _ D.admissible).1.trans (hball 1.51 (by norm_num) _ Subset.rfl)

private theorem abs_coord_le (a a' : Vec d) (i : Fin d) :
    |a i - a' i| ≤ vecEuclideanNorm (a - a') := by
  have h1 := norm_le_pi_norm (a - a') i
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (norm_le_vecEuclideanNorm _)

/-- Section 12: the `b_n`-ball of a failure site of date `n` near `z` misses `D_0`. -/
theorem StageData.failure_ball_disjoint (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) {Q : Set (Vec d)} {x : Vec d}
    (hx : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).failureSites n)
    (hnear : ∀ i, |x i - (z i : ℝ)| ≤ 28 * p.S.r (n + 1)) {u : Vec d}
    (hu : u ∈ eBall x ((RepairCtx.ofRun p (good p kit run) run ω).bRad n)) :
    u ∉ Q \ stageF p run ω n Q := by
  intro huD
  have hadm := D.admissible_at (Nat.le_succ n)
  have hT := scale_r_pos p.S (n + 1)
  obtain ⟨e, he, _, _, hsub⟩ := exists_continuing_base_of_failure
    (RepairCtx.ofRun p (good p kit run) run ω) (by omega : 0 < d) hadm
    (fun h hh => by
      obtain ⟨⟨β, hβ, hc, _⟩, _⟩ := hG.roots n _ hadm h hh
      exact ⟨β, hβ, hc⟩)
    (bRad_pos hd n) hx (fun S hS' hxS => by
      refine D.diam n le_rfl (by omega) S hS' ⟨x, ?_, fun i _ => ?_⟩
      · refine mem_iUnion₂.mpr ⟨x, hxS, ?_⟩
        change vecEuclideanNorm (x - x) <
          (RepairCtx.ofRun p (good p kit run) run ω).bRad n
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact bRad_pos hd n
      · obtain ⟨h1, h2⟩ := abs_le.mp (hnear i)
        change x i ∈ Ioo ((z i : ℝ) - 58 * p.S.r (n + 1) / 2)
          ((z i : ℝ) + 58 * p.S.r (n + 1) / 2)
        exact mem_Ioo.mpr ⟨by linarith only [h1, hT], by linarith only [h2, hT]⟩)
  have hem : e ∈ (run.state (n + 1) ω).pending := by
    rw [D.step_pending le_rfl]
    exact Or.inl he
  refine notMem_pendingMaterial huD (Or.inr rfl) ?_
  exact mem_iUnion₂.mpr ⟨e, hem, Or.inl (hsub hu)⟩

private theorem abs_sub_z_le {y : Vec d} {z : Fin d → ℤ} {R : ℝ}
    (h : y ∈ cube (latticePoint z) (4 * R)) (i : Fin d) : |y i - (z i : ℝ)| ≤ 2 * R := by
  obtain ⟨h1, h2⟩ := mem_Ioo.mp (h i (mem_univ i))
  change (z i : ℝ) - 4 * R / 2 < y i at h1
  change y i < (z i : ℝ) + 4 * R / 2 at h2
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- Section 12: a tile of side `r_n` on which `𝒢_n` fails misses `D_0`. -/
theorem StageData.good_of_tile_meets (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) {Q : Set (Vec d)}
    (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1))) (v : Fin d → ℤ)
    (hv : ((Q \ stageF p run ω n Q) ∩ cube (latticePoint v) (p.S.r n)).Nonempty) :
    good p kit run n v ω := by
  by_contra hbad
  obtain ⟨u, huD, huv⟩ := hv
  have hr := scale_r_pos p.S n
  have hrT : p.S.r n ≤ p.S.r (n + 1) := scale_r_mono p.S (Nat.le_succ n)
  have huv' : ∀ i, |u i - (v i : ℝ)| < p.S.r n / 2 := by
    intro i
    obtain ⟨h1, h2⟩ := mem_Ioo.mp (huv i (mem_univ i))
    change (v i : ℝ) - p.S.r n / 2 < u i at h1
    change u i < (v i : ℝ) + p.S.r n / 2 at h2
    rw [abs_lt]
    constructor <;> linarith only [h1, h2]
  refine D.failure_ball_disjoint hd hG (x := latticePoint v) (Or.inl ⟨v, rfl, hbad⟩)
    (fun i => ?_) (u := u) ?_ huD
  · have h1 := abs_sub_z_le (hQ huD.1) i
    have h2 := (huv' i).le
    have t := abs_sub_le (v i : ℝ) (u i) (z i : ℝ)
    rw [abs_sub_comm (v i : ℝ) (u i)] at t
    change |(v i : ℝ) - (z i : ℝ)| ≤ _
    linarith only [t, h1, h2, hrT, hr]
  · have hs : 0 < Real.sqrt (d : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
    have hn : ‖u - latticePoint v‖ ≤ p.S.r n / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact (huv' i).le
    change vecEuclideanNorm (u - latticePoint v) <
      66 * Real.sqrt (d : ℝ) * p.S.r n
    refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hn hs.le).trans_lt ?_
    have h := mul_pos hs hr
    linarith only [h]

/-- Section 12: a hole of stage `n` meeting `D_0` misses `⋃𝒫_n`, and its density is controlled. -/
theorem StageData.hole_density_bound (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext) (hA : 20 ≤ A)
    {Q : Set (Vec d)} (hQ : Q ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    {h : Hole d} (hh : h ∈ holes p (run.state n ω).labels) {u : Vec d} (huh : u ∈ h.carrier)
    (huD : u ∈ Q \ stageF p run ω n Q) :
    max ((run.state n ω).fields.rho u) ((run.state n ω).fields.rho u)⁻¹ ≤
      p.S.r n ^ p.K.delta1 p.α := by
  have hadm := D.admissible_at (Nat.le_succ n)
  have hdisj : Disjoint h.carrier
      (pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending) := by
    rw [Set.disjoint_left]
    intro v hvh hvm
    obtain ⟨e, hvm⟩ := mem_iUnion.mp hvm
    obtain ⟨he, hvr⟩ := mem_iUnion.mp hvm
    refine notMem_pendingMaterial huD (Or.inl rfl) (mem_iUnion₂.mpr ⟨e, he, ?_⟩)
    rcases hvr with hvB | hvh'
    · refine Or.inr (mem_iUnion₂.mpr ⟨h, hh, mem_iUnion.mpr ⟨⟨v, ?_, hvB⟩, huh⟩⟩)
      have h1 : vecEuclideanNorm (v - h.rootCenter) < 1.01 * h.rootRadius :=
        (hG.roots n _ hadm h hh).2 hvh
      have h0 := (vecEuclideanNorm_nonneg _).trans_lt h1
      change vecEuclideanNorm (v - h.rootCenter) < 1.85 * h.rootRadius
      linarith only [h1, h0]
    · obtain ⟨h', hh', hvh'⟩ := mem_iUnion₂.mp hvh'
      obtain ⟨hmeet, hvh'⟩ := mem_iUnion.mp hvh'
      have heq : h = h' := hG.disjoint n _ hadm h hh h' hh' ⟨v, hvh, hvh'⟩
      subst h'
      exact Or.inr (mem_iUnion₂.mpr ⟨h, hh, mem_iUnion.mpr ⟨hmeet, huh⟩⟩)
  by_contra hbad
  have hfail : h.rootCenter ∈
      (RepairCtx.ofRun p (good p kit run) run ω).failureSites n :=
    Or.inr ⟨h, hh, rfl, hdisj, u, huh, not_le.mp hbad⟩
  obtain ⟨hsub, hsmall⟩ := D.hole_small hd hG hS hA (Nat.le_succ n) hh
  have hux : vecEuclideanNorm (u - h.rootCenter) < 1.01 * h.rootRadius := hsub huh
  have hrT : p.S.r n ≤ p.S.r (n + 1) := scale_r_mono p.S (Nat.le_succ n)
  have hr := scale_r_pos p.S n
  have hT := scale_r_pos p.S (n + 1)
  refine D.failure_ball_disjoint hd hG hfail (fun i => ?_) (u := u) ?_ huD
  · have h1 := abs_sub_z_le (hQ huD.1) i
    have h2 := abs_coord_le u h.rootCenter i
    have t := abs_sub_le (h.rootCenter i) (u i) (z i : ℝ)
    rw [abs_sub_comm (h.rootCenter i) (u i)] at t
    linarith only [t, h1, h2, hux, hsmall, hrT, hT]
  · have hs : 1 ≤ Real.sqrt (d : ℝ) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      rw [one_pow]
      exact_mod_cast (show 1 ≤ d by omega)
    change vecEuclideanNorm (u - h.rootCenter) < 66 * Real.sqrt (d : ℝ) * p.S.r n
    have h1 := mul_le_mul_of_nonneg_right hs hr.le
    linarith only [hux, hsmall, h1, hr]

end IsotropicDrift.Construction

end

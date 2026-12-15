/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
public import IsotropicDrift.Proofs.UpdateCompetitor.Indices

/-!
# The annular term `B_q` (Section 11, `|B_p| ≤ C b_* |p|`)

`B_q = Σ_i λ_i q · (y - x̄_i)`.  At a point `y` of the annulus `A_i` of a root ball of radius
`b_i`, `|y - x̄_i| ≤ 3.2 b_i`, because `x̄_i` is a mean of points of `A_i`; hence
`|q · (y - x̄_i)| ≤ 3.2 b_i |q|`, and `|B_q(y)| ≤ 3.2 b_* |q|` since `Σ_i λ_i ≤ 1`.
-/

public section

open Set Filter MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ} {p : ConstructionParams d} {st : State d} {H : ℝ}

/-- `|q · (y - x̄_i)| ≤ 3.2 b_i |q|` when `|y - p_i| < 1.60 b_i`. -/
theorem abs_vecDot_sub_annBar_le (G : CmpRootGeometry p st H) {i : Label d}
    (hi : i ∈ oldRoots p st) (q : Vec d) {y : Vec d}
    (hy : vecEuclideanNorm (y - i.center) < 1.60 * i.radius) :
    |vecDot q (y - cmpAnnBar p st i)| ≤ 3.2 * i.radius * vecEuclideanNorm q := by
  have hr := (G.radius i hi).1
  set E := clearA i.center i.radius ∩ Vext p st.labels with hE
  have hEsub : ∀ x ∈ E, vecEuclideanNorm (x - i.center) < 1.60 * i.radius :=
    fun x hx => hx.1.2
  have hEb : Bornology.IsBounded E := by
    refine Metric.isBounded_closedBall.subset
      (t := Metric.closedBall i.center (1.60 * i.radius)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (hEsub x hx).le
  have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
  have hE0 : volume E ≠ 0 := (G.volume_pos i hi).ne'
  have hEm : MeasurableSet E := by
    refine MeasurableSet.inter ?_ isClosed_closure.isOpen_compl.measurableSet
    have hc : Continuous fun x : Vec d => vecEuclideanNorm (x - i.center) :=
      continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEt
  have hxint (j : Fin d) : IntegrableOn (fun x : Vec d => x j) E := by
    obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hEb
    refine Integrable.of_bound (continuous_apply j).aestronglyMeasurable N ?_
    filter_upwards [ae_restrict_mem hEm] with x hx
    exact (norm_le_pi_norm x j).trans (hN x hx)
  have h := cmp_abs_bracket_le (s := E) (Φ := fun _ => (0 : ℝ)) hE0 hEt
    (integrableOn_const hEt) hxint q y 0 (M := 3.2 * i.radius * vecEuclideanNorm q) fun x hx => by
      have hyx : vecEuclideanNorm (y - x) ≤ 3.2 * i.radius := by
        have h1 := vecEuclideanNorm_add_le (y - i.center) (i.center - x)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center x] at h1
        linarith only [h1, hy, hEsub x hx]
      rw [sub_zero, zero_add]
      exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hyx (vecEuclideanNorm_nonneg _))
  have e : cmpAnnBar p st i =
      fun j => ⨍ x in clearA i.center i.radius ∩ Vext p st.labels, x j := rfl
  rw [e]
  simpa only [average_zero, sub_self, zero_add] using h

/-- **`|B_q| ≤ 3.2 b_* |q|`** on `U`, when every root ball has radius at most `b_*` (Section 11). -/
theorem cmpBp_abs_le (G : CmpRootGeometry p st H) {U : Set (Vec d)} {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i ∈ oldRoots p st, i.radius ≤ b) (q : Vec d) {y : Vec d} (hy : y ∈ U) :
    |cmpBp p st q y| ≤ 3.2 * b * vecEuclideanNorm q := by
  have hB : cmpBp p st q y = ∑ i ∈ I, lamAnn p st i y * vecDot q (y - cmpAnnBar p st i) :=
    cmp_finsum_lam_eq G hI hy (fun i => vecDot q (y - cmpAnnBar p st i))
  have hsum : ∑ i ∈ I, lamAnn p st i y ≤ 1 := by
    have := cmp_piAnn_eq G hI hy
    have h0 := (G.pi_mem y).1
    linarith only [this, h0]
  have hnorm : 0 ≤ 3.2 * b * vecEuclideanNorm q := by
    have := vecEuclideanNorm_nonneg q
    positivity
  rw [hB]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ I, |lamAnn p st i y * vecDot q (y - cmpAnnBar p st i)|
      ≤ ∑ i ∈ I, lamAnn p st i y * (3.2 * b * vecEuclideanNorm q) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := ((hI i).mp hi).1
        have hl := cmp_lamAnn_mem_Icc p st i y
        rw [abs_mul, abs_of_nonneg hl.1]
        by_cases h0 : lamAnn p st i y = 0
        · rw [h0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ hl.1
        have hy1 := G.mem_ball_of_lam_ne hi' h0
        have hr := (G.radius i hi').1
        have h2 := abs_vecDot_sub_annBar_le G hi' q (y := y) (by linarith only [hy1, hr])
        exact h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb i hi') (by norm_num)) (vecEuclideanNorm_nonneg _))
    _ = (∑ i ∈ I, lamAnn p st i y) * (3.2 * b * vecEuclideanNorm q) := by rw [Finset.sum_mul]
    _ ≤ 1 * (3.2 * b * vecEuclideanNorm q) := mul_le_mul_of_nonneg_right hsum hnorm
    _ = _ := one_mul _

end IsotropicDrift.UpdateStage2

end

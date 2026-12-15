/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder

/-!
# Stage 3: the correction `B_p` (Section 11)

`stage3_Bp_le`: `|B_p(y)| ≤ 3 b_* |p|` for `B_p = Σ_i λ_i p·(y - x̄_i)`, when every root ball has
radius at most `b_*`: `λ_i(y) ≠ 0` forces `|y - x_i| < 1.39 b_i`, `x̄_i` is a mean over a set in
`B_{1.60 b_i}(x_i)`, and `Σ_i λ_i ≤ 1`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **`|B_p| ≤ 3 b_* |p|`.** -/
theorem stage3_Bp_le {p : ConstructionParams d} {st : State d} {H : ℝ}
    (G : CmpRootGeometry p st H) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i ∈ oldRoots p st, i.radius ≤ b)
    (q y : Vec d) : |cmpBp p st q y| ≤ 3 * b * vecEuclideanNorm q := by
  classical
  set U : Set (Vec d) := eBall y 1 with hU
  have hUb : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := y) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (le_of_lt hx)
  have hyU : y ∈ U := by
    change vecEuclideanNorm (y - y) < 1
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]; norm_num
  have hfin := G.finite U hUb
  set I := hfin.toFinset with hIdef
  have hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U := fun i => by
    simp [hIdef, cmpRootsIn]
  have e := cmp_finsum_lam_eq G hI hyU (fun i => vecDot q (y - cmpAnnBar p st i))
  have hone := cmp_finsum_lam_eq G hI hyU (fun _ => (1 : ℝ))
  have hsum1 : ∑ i ∈ I, lamAnn p st i y ≤ 1 := by
    have h1 : ∑ i ∈ I, lamAnn p st i y = ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y := by
      simp only [mul_one] at hone
      exact hone.symm
    have h2 := G.unity y
    have h3 := (G.pi_mem y).1
    rw [h1]; linarith only [h2, h3]
  unfold cmpBp
  rw [e]
  have hterm : ∀ i ∈ I, |lamAnn p st i y * vecDot q (y - cmpAnnBar p st i)| ≤
      lamAnn p st i y * (3 * b * vecEuclideanNorm q) := by
    intro i hi
    have hiR : i ∈ oldRoots p st := ((hI i).mp hi).1
    have hl := cmp_lamAnn_mem_Icc p st i y
    by_cases h0 : lamAnn p st i y = 0
    · rw [h0]; simp
    rw [abs_mul, abs_of_nonneg hl.1]
    refine mul_le_mul_of_nonneg_left ?_ hl.1
    have hr := (G.radius i hiR).1
    have hyb : vecEuclideanNorm (y - i.center) < 1.39 * i.radius := G.mem_ball_of_lam_ne hiR h0
    set E := clearA i.center i.radius ∩ Vext p st.labels with hE
    have hEsub : ∀ x ∈ E, vecEuclideanNorm (x - i.center) < 1.60 * i.radius :=
      fun x hx => hx.1.2
    have hEb : Bornology.IsBounded E := by
      refine Metric.isBounded_closedBall.subset
        (t := Metric.closedBall i.center (1.60 * i.radius)) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans (hEsub x hx).le
    have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
    have hE0 : volume E ≠ 0 := (G.volume_pos i hiR).ne'
    have hxint (j : Fin d) : IntegrableOn (fun x : Vec d => x j) E := by
      obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hEb
      have hfinE : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEt
      refine Integrable.of_bound (continuous_apply j).aestronglyMeasurable N ?_
      have hEm : MeasurableSet E := by
        refine MeasurableSet.inter ?_ isClosed_closure.isOpen_compl.measurableSet
        have hc : Continuous fun x : Vec d => vecEuclideanNorm (x - i.center) :=
          continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
        exact ((isOpen_lt continuous_const hc).inter
          (isOpen_lt hc continuous_const)).measurableSet
      filter_upwards [ae_restrict_mem hEm] with x hx
      exact (norm_le_pi_norm x j).trans (hN x hx)
    have hbr := cmp_abs_bracket_le (Φ := fun _ => (0 : ℝ)) hE0 hEt (integrableOn_const hEt) hxint q y 0
      (M := vecEuclideanNorm q * (3 * i.radius)) fun x hx => by
        have hyx : vecEuclideanNorm (y - x) ≤ 3 * i.radius := by
          have h := vecEuclideanNorm_add_le (y - i.center) (i.center - x)
          rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center x] at h
          linarith only [h, hyb, hEsub x hx, hr]
        simp only [zero_sub, neg_zero, zero_add]
        refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_left hyx (vecEuclideanNorm_nonneg _)
    have hbar : cmpAnnBar p st i = fun j => ⨍ x in E, x j := rfl
    rw [hbar]
    simp only [average_zero, sub_zero, zero_add] at hbr
    refine hbr.trans ?_
    have := hb i hiR
    nlinarith only [this, vecEuclideanNorm_nonneg q]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hq0 : 0 ≤ 3 * b * vecEuclideanNorm q := mul_nonneg (by linarith only [hb0]) (vecEuclideanNorm_nonneg _)
  calc (∑ i ∈ I, lamAnn p st i y) * (3 * b * vecEuclideanNorm q) ≤ 1 * (3 * b * vecEuclideanNorm q) :=
        mul_le_mul_of_nonneg_right hsum1 hq0
    _ = _ := one_mul _

end IsotropicDrift.UpdateStage3

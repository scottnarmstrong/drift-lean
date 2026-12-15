/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Rellich.CompactL2
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Rellich–Kondrachov below the critical exponent

A single subsequence converges for every subcritical exponent on a bounded open domain.
-/

public section

open Filter Set MeasureTheory PDE
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.RoughDrift.Rellich

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem unifIntegrable_of_bounded_eLpNorm
    {ι X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ι → X → ℝ}
    {p q C : ℝ≥0∞} (hp : 0 < p) (hpq : p < q) (hq : q ≠ ∞) (hC : C ≠ ∞)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hbound : ∀ i, eLpNorm (f i) q μ ≤ C) :
    UnifIntegrable f p μ := by
  let a := 1 / p.toReal - 1 / q.toReal
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp.ne' (hpq.trans_le le_top).ne
  have hq' : 0 < q.toReal := ENNReal.toReal_pos (hp.trans hpq).ne' hq
  have ha : 0 < a := sub_pos.mpr
    (div_lt_div_of_pos_left zero_lt_one hp' ((ENNReal.toReal_lt_toReal
      (hpq.trans_le le_top).ne hq).mpr hpq))
  have hlim := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC ha
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp hlim ε hε)
  refine ⟨δ, hδ, fun i s hs => ?_⟩
  have hrestr : μ.restrict s univ = μ s := by rw [Measure.restrict_apply_univ]
  calc
    eLpNorm (f i) p (μ.restrict s) ≤
        eLpNorm (f i) q (μ.restrict s) * (μ.restrict s univ) ^ a :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (hf i).restrict
    _ ≤ C * δ ^ a := by
      rw [hrestr]
      exact mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hbound i))
        (ENNReal.rpow_le_rpow hs ha.le)
    _ ≤ ε := hδε (mem_Iic.mpr le_rfl)

variable {d : ℕ} {W : Set (Vec d)}

/-- The critical Sobolev bound expressed using the norm of the canonical
zero-trace graph. -/
theorem eLpNorm_twoStar_le_graph_norm (hd : 3 ≤ d) (hW : IsOpen W)
    (u : H10Function W) :
    eLpNorm u.toFun (sobolevTwoStar d) (volumeOn W) ≤
      (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) * ‖u.toH10Graph hW‖ₑ := by
  have h := eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd u
  let D := toHilbertVecField u.grad
  have hD : MemLp D 2 (volumeOn W) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp u.gradMemL2
  have hnorm : euclideanFieldELpNormOn W 2 u.grad = eLpNorm D 2 (volumeOn W) := by
    change eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn W) = _
    simpa only [D, norm_toHilbertVecField_apply] using
      (eLpNorm_norm (p := 2) D hD.aestronglyMeasurable)
  have hgrad : eLpNorm D 2 (volumeOn W) ≤ ‖u.toH10Graph hW‖ₑ := by
    rw [← Lp.enorm_toLp hD]
    simp only [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
    change ‖((u.toH10Graph hW : H1Graph W).1.2)‖ ≤ ‖(u.toH10Graph hW : H1Graph W)‖
    rw [H1Graph.norm_eq_max]
    exact le_max_right _ _
  exact h.trans (by rw [hnorm]; exact mul_le_mul' le_rfl hgrad)

/-- A bounded sequence in `H¹₀(W)` has a single subsequence and a single
limit that give strong convergence in every `L^q(W)`, `1 ≤ q < 2d/(d-2)`. -/
theorem exists_subseq_tendsto_subcritical (hd : 3 ≤ d) (hW : IsOpen W)
    (hWB : Bornology.IsBounded W) (u : ℕ → H10Function W)
    (hu : ∃ C : ℝ, ∀ n, ‖(u n).toH10Graph hW‖ ≤ C) :
    ∃ (v : ScalarLp W 2) (k : ℕ → ℕ), StrictMono k ∧
      MemLp (v : Vec d → ℝ) (sobolevTwoStar d) (volumeOn W) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → q < sobolevTwoStar d →
        Tendsto (fun n => eLpNorm ((u (k n)).toFun - (v : Vec d → ℝ)) q (volumeOn W)) atTop (𝓝 0) := by
  let μ := volumeOn W
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hWB.measure_lt_top.ne
  obtain ⟨v, k, hk, hv⟩ := exists_subseq_tendsto_l2 hW hWB u hu
  obtain ⟨C, hC⟩ := hu
  let f := fun n => (u (k n)).toFun
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ := (u (k n)).memL2.aestronglyMeasurable
  have hf2 (n : ℕ) : MemLp (f n) 2 μ := (u (k n)).memL2
  have hmeasure : TendstoInMeasure μ f atTop (v : Vec d → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ v).mp hv
    refine hconv.congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae ((hf2 n).coeFn_toLp.sub EventuallyEq.rfl)
  let M := (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) * ENNReal.ofReal C
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hC0 : 0 ≤ C := (norm_nonneg ((u 0).toH10Graph hW)).trans (hC 0)
  have hcrit (n : ℕ) : eLpNorm (f n) (sobolevTwoStar d) μ ≤ M :=
    (eLpNorm_twoStar_le_graph_norm hd hW (u (k n))).trans
      (mul_le_mul' le_rfl (by
        rw [enorm_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal hC0, ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe, coe_nnnorm]
        exact hC (k n)))
  have hvl : MemLp (v : Vec d → ℝ) (sobolevTwoStar d) μ :=
    memLp_iff.mpr ((eLpNorm_le_of_tendstoInMeasure
      (Eventually.of_forall hcrit) hmeasure hf).trans_lt (lt_top_iff_ne_top.mpr hM))
  refine ⟨v, k, hk, hvl, fun q hq hqstar => ?_⟩
  exact tendsto_Lp_finite_of_tendstoInMeasure hq (hqstar.trans_le le_top).ne hf
    (hvl.mono_exponent hqstar.le)
    (unifIntegrable_of_bounded_eLpNorm (zero_lt_one.trans_le hq) hqstar ENNReal.coe_ne_top
      hM hf hcrit) hmeasure

end IsotropicDrift.Foundations.RoughDrift.Rellich

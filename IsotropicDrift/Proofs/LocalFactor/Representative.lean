/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.LocalFactor.Ball
public import IsotropicDrift.Construction.EndgameDefs
public import PDEFoundation.Ambient.CoefficientField
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.Tools
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Foundations.UnitCore.LocalRegularity
import IsotropicDrift.Foundations.SolutionOperators.AdjointStability
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import IsotropicDrift.Proofs.LocalFactor.CompactDrift

/-!
# The continuous representative of `h_z` and the estimate `e.end.factor` (Section 15)

The drift is cut off to a compact exhaustion of `B_z`. The solutions of the cut-off problems obey
`|log h_n| ≤ C(d) ‖b‖_{L^{2d}(B_z)}` and converge to `h_z` (stability of the adjoint problem), so
`h_z` obeys the same bounds almost everywhere. Lemma `l.rough`(ii) then gives a continuous
representative, and the bounds hold at every point of `B_z`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

variable {d : ℕ}

/-- The cut-off drifts converge to the drift in `L^{2d}(B_z)`. -/
private theorem tendsto_cutoff_drift (hd : 3 ≤ d) (z : Vec d) {b : Vec d → Vec d}
    (hb : MemDriftLpOn (eBall z (Real.sqrt d)) b) :
    Tendsto (fun n => eLpNorm (fun x => vecEuclideanNorm
        ((localFactorCore z (Real.sqrt d) n).indicator b x - b x)) (driftExponent d)
      (volume.restrict (eBall z (Real.sqrt d)))) atTop (𝓝 0) := by
  have hr := localFactor_radius_pos hd
  have hp0 : driftExponent d ≠ 0 := by
    have : (0 : ℝ) < 2 * d := by
      have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      positivity
    exact (ENNReal.ofReal_pos.mpr this).ne'
  have hdiff (n : ℕ) : (fun x => vecEuclideanNorm
      ((localFactorCore z (Real.sqrt d) n).indicator b x - b x)) =
        (localFactorCore z (Real.sqrt d) n)ᶜ.indicator (fun x => vecEuclideanNorm (b x)) := by
    funext x
    by_cases hx : x ∈ localFactorCore z (Real.sqrt d) n
    · rw [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx), sub_self]
      exact vecEuclideanNorm_eq_zero_iff.mpr rfl
    · rw [indicator_of_notMem hx, indicator_of_mem (mem_compl hx), zero_sub]
      change vecEuclideanNorm (-b x) = vecEuclideanNorm (b x)
      rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
  simp_rw [hdiff]
  refine localFactor_tendsto_eLpNorm_indicator hp0 ENNReal.ofReal_ne_top hb.2
    (fun n => (localFactor_isClosed_core z _ n).measurableSet.compl) ?_
  filter_upwards [ae_restrict_mem (localFactor_isOpen_eBall z hr).measurableSet] with x hx
  filter_upwards [localFactor_eventually_mem_core z hx] with n hn
  exact notMem_compl_iff.mpr hn

/-- **Steps (2) and (3), deterministic form** (Section 15): for a coefficient close to
the identity and a drift in `L^{2d}(B_z)`, the function `h_z` has a representative `H` which is
continuous on `B_z`, satisfies `|log H| ≤ C(d) ‖b‖_{L^{2d}(B_z)}` at every point, and is itself a
solution. -/
theorem localFactor_representative (d : ℕ) (hd : 3 ≤ d) :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ K ∧
      ∀ (z : Vec d) (a : CoeffField d) (b : Vec d → Vec d),
        AEStronglyMeasurable a (volume.restrict (eBall z (Real.sqrt d))) →
        (∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (a x - 1) ξ) ≤ c * vecEuclideanNorm ξ) →
        (∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ)
          (volume.restrict (eBall z (Real.sqrt d)))) →
        ∃ v : H1Function (eBall z (Real.sqrt d)),
          IsUnitAdjointSolution (eBall z (Real.sqrt d)) a b v ∧
          ContinuousOn v.toFun (eBall z (Real.sqrt d)) ∧
          ∀ x ∈ eBall z (Real.sqrt d), 0 < v x ∧
            |Real.log (v x)| ≤ K * (eLpNorm (fun w => vecEuclideanNorm (b w))
              (ENNReal.ofReal (2 * (d : ℝ)))
                (volume.restrict (eBall z (Real.sqrt d)))).toReal := by
  obtain ⟨c₁, K, hc₁, hc₁', hK, hcompact⟩ := localFactor_compact_drift d hd
  obtain ⟨c₂, hc₂, -, hregular⟩ :=
    UnitCore.exists_continuous_rep_of_small_local_perturbations d hd
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, (min_le_left _ _).trans hc₁', hK, ?_⟩
  intro z a b ha hnear hb
  have hr := localFactor_radius_pos hd
  have hBo : IsOpen (eBall z (Real.sqrt d)) := localFactor_isOpen_eBall z hr
  have hBb : Bornology.IsBounded (eBall z (Real.sqrt d)) := localFactor_isBounded_eBall z hr
  have : IsFiniteMeasure (volumeOn (eBall z (Real.sqrt d))) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hc : min c₁ c₂ ≤ 1 / 2 := (min_le_left _ _).trans hc₁'
  have hbm : MemDriftLpOn (eBall z (Real.sqrt d)) b := memDriftLpOn_of_components hb
  have hac := localFactor_isBoundedCoercive hc ha hnear
  obtain ⟨h, hh⟩ := (localFactor_uniquelySolvable hd hBo hBb hc ha hnear hb).1
  obtain ⟨hhtrace, hhsol⟩ := localFactor_adjointSol_of_isUnit hd hBo hBb hac hbm hh
  set X := K * (eLpNorm (fun w => vecEuclideanNorm (b w)) (ENNReal.ofReal (2 * (d : ℝ)))
    (volume.restrict (eBall z (Real.sqrt d)))).toReal with hX
  -- the cut-off problems
  let D : ℕ → Vec d → Vec d := fun n => (localFactorCore z (Real.sqrt d) n).indicator b
  have hD (n : ℕ) (i : Fin d) : MemLp (fun x => D n x i) (2 * d : ℕ)
      (volume.restrict (eBall z (Real.sqrt d))) := by
    have he : (fun x => D n x i) =
        (localFactorCore z (Real.sqrt d) n).indicator (fun x => b x i) := by
      funext x
      by_cases hx : x ∈ localFactorCore z (Real.sqrt d) n
      · simp only [D, indicator_of_mem hx]
      · simp only [D, indicator_of_notMem hx, Pi.zero_apply]
    rw [he]
    exact (hb i).indicator (localFactor_isClosed_core z _ n).measurableSet
  have hsolve (n : ℕ) := hcompact z a (D n) ha
    (hnear.mono fun x hx ξ => (hx ξ).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (vecEuclideanNorm_nonneg _)))
    (hD n) (localFactorCore z (Real.sqrt d) n) (localFactor_isCompact_core z hr n)
    (localFactor_core_subset z hr n) (by
      filter_upwards [ae_restrict_mem (hBo.measurableSet.diff
        (localFactor_isClosed_core z _ n).measurableSet)] with x hx
      exact indicator_of_notMem hx.2 b)
  choose u htrace husol hubound using hsolve
  have hrange (n : ℕ) : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)),
      (u n) x ∈ Icc (Real.exp (-X)) (Real.exp X) := by
    filter_upwards [ae_restrict_mem hBo.measurableSet] with x hx
    obtain ⟨hpos, hlog⟩ := hubound n x hx
    have hmono : K * (eLpNorm (fun w => vecEuclideanNorm (D n w)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (eBall z (Real.sqrt d)))).toReal ≤ X := by
      refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hbm.2.eLpNorm_ne_top ?_) hK
      refine eLpNorm_mono ?_ fun w => ?_
      · exact (memDriftLpOn_of_components (hD n)).2.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
          Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        by_cases hw : w ∈ localFactorCore z (Real.sqrt d) n
        · simp only [D, indicator_of_mem hw, le_refl]
        · simp only [D, indicator_of_notMem hw]
          exact (vecEuclideanNorm_eq_zero_iff.mpr rfl).trans_le (vecEuclideanNorm_nonneg _)
    have habs := abs_le.mp (hlog.trans hmono)
    exact ⟨(Real.le_log_iff_exp_le hpos).mp habs.1, (Real.log_le_iff_le_exp hpos).mp habs.2⟩
  -- passage to the limit
  have hlim := SolutionOperators.tendsto_adjointSol hd hBo hBb (κ := 1 / 2) (by norm_num)
    (cs := fun _ => a) (es := D) hac (fun _ => hac) hbm
    (fun n => memDriftLpOn_of_components (hD n))
    (fun i j => Eventually.of_forall fun x => tendsto_const_nhds)
    (tendsto_cutoff_drift hd z hbm) hhtrace htrace hhsol husol
  have hval : Tendsto (fun n => (SolutionOperators.sobolevClass (u n)).value) atTop
      (𝓝 (SolutionOperators.sobolevClass h).value) :=
    ((H1HilbertGraph.valueCLM (U := eBall z (Real.sqrt d))).continuous.tendsto _).comp hlim
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  have hhrange : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)),
      h x ∈ Icc (Real.exp (-X)) (Real.exp X) := by
    have h1 : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)), ∀ n,
        (SolutionOperators.sobolevClass (u n)).value x = u n x :=
      ae_all_iff.mpr fun n => SolutionOperators.coeFn_sobolevClass_value (u n)
    filter_upwards [hae, h1, SolutionOperators.coeFn_sobolevClass_value h, ae_all_iff.mpr hrange]
      with x hx hx1 hx2 hx3
    rw [← hx2]
    refine isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => ?_)
    rw [hx1]
    exact hx3 (φ n)
  have htop : MemLp h.toFun ∞ (volumeOn (eBall z (Real.sqrt d))) :=
    memLp_top_of_bound h.memL2.aestronglyMeasurable (Real.exp X)
      (hhrange.mono fun x hx =>
        (Real.norm_of_nonneg ((Real.exp_pos _).le.trans hx.1)).trans_le hx.2)
  obtain ⟨v, hv, hvgrad, hvc, -, -⟩ := hregular _ hBo hBb a b ha hb
    (fun x hx => by
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hBo x hx
      have hsub' : euclideanBall x ε ⊆ eBall z (Real.sqrt d) := fun y hy => hsub <| by
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hε] at hy
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq]
        exact (abs_apply_le_vecEuclideanNorm (y - x) i).trans_lt hy
      refine ⟨ε, 1, hε, one_pos, hsub', 0, by rw [Matrix.transpose_zero, neg_zero], ?_⟩
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub') hnear] with y hy ξ
      rw [one_smul, add_zero, mul_one]
      exact (hy ξ).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (vecEuclideanNorm_nonneg _)))
    h htop ((UnitCore.to_divergence_form hhsol).toIsWeakDivergenceFormSolutionOn hBo)
  have hvunit : IsUnitAdjointSolution (eBall z (Real.sqrt d)) a b v := by
    obtain ⟨⟨w, hw, hwg⟩, heq⟩ := hh
    refine ⟨⟨w, ?_, ?_⟩, fun ψ => ?_⟩
    · filter_upwards [hv, hw] with x hx hy
      rw [hx]
      exact hy
    · filter_upwards [hwg] with x hx
      rw [hvgrad]
      exact hx
    have hflux : (fun x => vecDot (matVecMul (a x).transpose (v.grad x) + v.toFun x • b x)
          (ψ.grad x)) =ᵐ[volume.restrict (eBall z (Real.sqrt d))]
        fun x => vecDot (matVecMul (a x).transpose (h.grad x) + h.toFun x • b x) (ψ.grad x) := by
      filter_upwards [hv] with x hx
      rw [hx, hvgrad]
    exact ⟨(heq ψ).1.congr hflux.symm, (integral_congr_ae hflux).trans (heq ψ).2⟩
  have hvrange : ∀ x ∈ eBall z (Real.sqrt d), v x ∈ Icc (Real.exp (-X)) (Real.exp X) := by
    have hopen : IsOpen (eBall z (Real.sqrt d) ∩
        v.toFun ⁻¹' (Icc (Real.exp (-X)) (Real.exp X))ᶜ) :=
      hvc.isOpen_inter_preimage hBo isClosed_Icc.isOpen_compl
    have hnull : volume (eBall z (Real.sqrt d) ∩
        v.toFun ⁻¹' (Icc (Real.exp (-X)) (Real.exp X))ᶜ) = 0 := by
      have h0 : ∀ᵐ x ∂volume.restrict (eBall z (Real.sqrt d)),
          v x ∈ Icc (Real.exp (-X)) (Real.exp X) := by
        filter_upwards [hv, hhrange] with x hx hy
        rw [hx]
        exact hy
      rw [ae_restrict_iff' hBo.measurableSet, ae_iff] at h0
      refine measure_mono_null (fun x hx => ?_) h0
      exact fun himp => hx.2 (himp hx.1)
    intro x hx
    by_contra hcon
    exact (eq_empty_iff_forall_notMem.mp ((hopen.measure_eq_zero_iff volume).mp hnull) x)
      ⟨hx, hcon⟩
  refine ⟨v, hvunit, hvc, fun x hx => ?_⟩
  have hx' := hvrange x hx
  have hpos : 0 < v x := (Real.exp_pos _).trans_le hx'.1
  exact ⟨hpos, abs_le.mpr ⟨(Real.le_log_iff_exp_le hpos).mpr hx'.1,
    (Real.log_le_iff_le_exp hpos).mpr hx'.2⟩⟩

end IsotropicDrift.LocalFactor

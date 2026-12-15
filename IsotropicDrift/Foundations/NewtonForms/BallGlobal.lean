/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Sobolev.WeakDerivative
import IsotropicDrift.Foundations.NewtonForms.BallAnnulus
import IsotropicDrift.Foundations.NewtonForms.BallDirichlet
import IsotropicDrift.Foundations.NewtonForms.BallSolve
import PDEFoundation.Sobolev.W1p.Closure

/-! # The global `W^{2,p}` estimate for the Dirichlet problem on a ball

For every `p ≥ 2`, `f ∈ L^p(B_R(c))` and `w ∈ H¹₀(B_R)` with `-Δ w = f`, the
function `w` has second weak derivatives in `L^p` on the whole ball, with
`‖∇∂ᵢw‖_{L^p(B_R)} ≤ C(d) p ‖f‖_{L^p(B_R)}`. The interior part of the source is
treated in `BallDirichlet`; the part near the boundary is reflected across the
sphere, which turns the image part of the Green potential into a whole-space
Newtonian potential.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE

variable {d : ℕ}

/-- The `W^{2,p}` estimate on a ball: for `p ≥ 2`, `f ∈ L^p(B_R)` and
`w ∈ H¹₀(B_R)` with `-Δ w = f`, every component of `∇w` has a weak gradient on
`B_R` with norm at most `C(d) p ‖f‖_p`. -/
theorem exists_ball_dirichlet_global_secondDeriv_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R p : ℝ}, 0 < R → 2 ≤ p → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal p) (volumeOn (euclideanBall c R)) →
      ∀ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function f 0 →
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn (euclideanBall c R) j
          (fun x => w.toH1Function.grad x i) (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) (ENNReal.ofReal p)
          (volumeOn (euclideanBall c R))) ∧
        ∀ i, eLpNorm (fun x => vecEuclideanNorm (H x i)) (ENNReal.ofReal p)
            (volumeOn (euclideanBall c R)) ≤
          ENNReal.ofReal (C * p) *
            eLpNorm f (ENNReal.ofReal p) (volumeOn (euclideanBall c R)) := by
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  have h341 : (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨C1, hC1, hint⟩ := exists_ball_dirichlet_secondDeriv_bound d hd h34 h341
  obtain ⟨CA, hCA, hann⟩ := exists_ball_annulus_secondDeriv_bound d hd
  refine ⟨C1 + CA, add_nonneg hC1 hCA, fun c {R p} hR hp {f} hf w hw => ?_⟩
  have : NeZero d := ⟨by omega⟩
  let B := euclideanBall c R
  let μ := volume.restrict B
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq2 : 2 ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm]
    exact ENNReal.ofReal_le_ofReal hp
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  -- a measurable representative of the source
  change MemLp f q μ at hf
  let fm : Vec d → ℝ := hf.aestronglyMeasurable.mk f
  have hfm : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfae : f =ᵐ[μ] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfmp : MemLp fm q μ := hf.ae_eq hfae
  have hfm2 : MemL2On B fm := hfmp.mono_exponent hq2
  have hwm : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) B
      w.toH1Function fm 0 := by
    intro φ
    have hae : (fun x => f x * φ.toH1Function x) =ᵐ[μ] fun x => fm x * φ.toH1Function x := by
      filter_upwards [hfae] with x hx
      rw [hx]
    refine ⟨⟨(hw φ).1.flux_integrable, (hw φ).1.source_integrable.congr hae,
      (hw φ).1.forcing_integrable⟩, ?_⟩
    rw [(hw φ).2, integral_congr_ae hae]
  have hfn : eLpNorm fm q μ = eLpNorm f q μ := eLpNorm_congr_ae hfae.symm
  -- the interior part
  let T := euclideanBall c (3 / 4 * R)
  have hT : MeasurableSet T := measurableSet_euclideanBall _ _
  let f₁ : Vec d → ℝ := T.indicator fm
  have hf₁2 : MemL2On B f₁ := MemLp.indicator hT hfm2
  obtain ⟨w₁, hw₁⟩ := exists_ball_poisson_h10 hd c hR hf₁2
  obtain ⟨H₁, hH₁w, hH₁m, hH₁n⟩ := hint c hR hp (f := fm)
    (by
      have h := hfmp.restrict T
      have hTB : T ⊆ B := by
        intro x hx
        have h34R : 0 < 3 / 4 * R := mul_pos h34 hR
        refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
        have := (mem_euclideanBall_iff_vecEuclideanNorm_lt h34R).mp hx
        linarith
      rwa [Measure.restrict_restrict_of_subset hTB] at h) w₁ hw₁
  have hH₁n' (i : Fin d) : eLpNorm (fun x => vecEuclideanNorm (H₁ x i)) q μ ≤
      ENNReal.ofReal (C1 * p) * eLpNorm f q μ := by
    refine (hH₁n i).trans (mul_le_mul_right ?_ _)
    rw [← hfn]
    have hTB : T ⊆ B := by
      intro x hx
      have h34R : 0 < 3 / 4 * R := mul_pos h34 hR
      refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
      have := (mem_euclideanBall_iff_vecEuclideanNorm_lt h34R).mp hx
      linarith
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hTB)
  -- the boundary part
  obtain ⟨w₂, hw₂grad, hw₂⟩ := exists_h10_poisson_sub hB hfm2 hf₁2 w w₁ hwm hw₁
  let θ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 5)
  have hθ34 (n : ℕ) : 3 / 4 ≤ θ n := by
    have h : 1 / ((n : ℝ) + 5) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num)
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [θ]
    linarith only [h]
  have hθ0 (n : ℕ) : 0 < θ n := lt_of_lt_of_le h34 (hθ34 n)
  have hθ1 (n : ℕ) : θ n < 1 := by
    have h : 0 < 1 / ((n : ℝ) + 5) := by positivity
    dsimp only [θ]
    linarith only [h]
  have hθm : Monotone θ := by
    intro a b hab
    have h : 1 / ((b : ℝ) + 5) ≤ 1 / ((a : ℝ) + 5) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith)
    dsimp only [θ]
    linarith only [h]
  let Tn : ℕ → Set (Vec d) := fun n => euclideanBall c (θ n * R)
  have hTn (n : ℕ) : MeasurableSet (Tn n) := measurableSet_euclideanBall _ _
  have hmono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      euclideanBall c (a * R) ⊆ euclideanBall c (b * R) := by
    intro x hx
    have haR : 0 < a * R := mul_pos ha hR
    have hbR : 0 < b * R := mul_pos (ha.trans_le hab) hR
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hbR).mpr ?_
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt haR).mp hx).trans_le
      (mul_le_mul_of_nonneg_right hab hR.le)
  have hTTn (n : ℕ) : T ⊆ Tn n := hmono h34 (hθ34 n)
  have hTnB (n : ℕ) : Tn n ⊆ B := by
    have h := hmono (hθ0 n) (hθ1 n).le
    rwa [one_mul] at h
  let An : ℕ → Set (Vec d) := fun n => Tn n ∩ {v | R / 2 ≤ vecEuclideanNorm (v - c)}
  have hAn (n : ℕ) : MeasurableSet (An n) :=
    (hTn n).inter (measurableSet_le measurable_const
      (measurable_vecEuclideanNorm.comp (measurable_id.sub measurable_const)))
  let g : ℕ → Vec d → ℝ := fun n => (Tn n \ T).indicator fm
  have hgm (n : ℕ) : Measurable (g n) := hfm.indicator ((hTn n).diff hT)
  have hSA (n : ℕ) : Tn n \ T ⊆ An n := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    have h34R : 0 < 3 / 4 * R := mul_pos h34 hR
    have h := fun h => hv.2 ((mem_euclideanBall_iff_vecEuclideanNorm_lt h34R).mpr h)
    have h' := not_lt.mp h
    change R / 2 ≤ vecEuclideanNorm (v - c)
    linarith
  have hgp (n : ℕ) : MemLp (g n) q μ := hfmp.indicator ((hTn n).diff hT)
  have hg2 (n : ℕ) : MemL2On B (g n) := (hgp n).mono_exponent hq2
  have hsol (n : ℕ) := exists_ball_poisson_h10 hd c hR (hg2 n)
  choose wn hwn using hsol
  -- the annulus estimate for any difference of the truncated sources
  have happly (k : ℕ) (r : Vec d → ℝ) (hrm : Measurable r) (hrp : MemLp r q μ)
      (hr0 : ∀ x ∉ An k, r x = 0) (v : H10Function B)
      (hv : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) B
        v.toH1Function r 0) :
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn B j (fun x => v.toH1Function.grad x i)
          (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) q μ) ∧
        ∀ i, eLpNorm (fun x => vecEuclideanNorm (H x i)) q μ ≤
          ENNReal.ofReal (CA * p) * eLpNorm r q μ := by
    have hind : (An k).indicator r = r := by
      funext x
      by_cases hx : x ∈ An k
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hr0 x hx]
    have hAB : An k ⊆ B := inter_subset_left.trans (hTnB k)
    have hrA : MemLp r q (volume.restrict (An k)) :=
      hrp.mono_measure (Measure.restrict_mono_set volume hAB)
    obtain ⟨H, h₁, h₂, h₃⟩ := hann c hR hp (hθ0 k) (hθ1 k) (hAn k) inter_subset_left
      (fun v hv => hv.2) hrm hrA v (by rw [hind]; exact hv)
    exact ⟨H, h₁, h₂, fun i => (h₃ i).trans (mul_le_mul_right
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hAB)) _)⟩
  have hg0 (k n : ℕ) (hnk : n ≤ k) : ∀ x ∉ An k, g n x = 0 := by
    intro x hx
    refine indicator_of_notMem (fun h => hx (hSA k ⟨?_, h.2⟩)) _
    exact hmono (hθ0 n) (hθm hnk) h.1
  have hHn (n : ℕ) := happly n (g n) (hgm n) (hgp n) (hg0 n n le_rfl) (wn n) (hwn n)
  choose Hn hHnw hHnm hHnn using hHn
  -- convergence of the truncated sources
  let f₂ : Vec d → ℝ := fun x => fm x - f₁ x
  have hf₂p : MemLp f₂ q μ := hfmp.sub (hfmp.indicator hT)
  have hf₂2 : MemL2On B f₂ := hfm2.sub hf₁2
  have hrest (n : ℕ) : (fun x => f₂ x - g n x) = (Tn n)ᶜ.indicator fm := by
    funext x
    change fm x - T.indicator fm x - (Tn n \ T).indicator fm x = (Tn n)ᶜ.indicator fm x
    by_cases hxT : x ∈ T
    · have hxn := hTTn n hxT
      rw [indicator_of_mem hxT, indicator_of_notMem (fun h => h.2 hxT),
        indicator_of_notMem (fun h : x ∈ (Tn n)ᶜ => h hxn)]
      ring
    by_cases hxn : x ∈ Tn n
    · rw [indicator_of_notMem hxT, indicator_of_mem (show x ∈ Tn n \ T from ⟨hxn, hxT⟩),
        indicator_of_notMem (fun h : x ∈ (Tn n)ᶜ => h hxn)]
      ring
    · rw [indicator_of_notMem hxT, indicator_of_notMem (fun h => hxn h.1),
        indicator_of_mem (show x ∈ (Tn n)ᶜ from hxn)]
      ring
  have hsmall : Tendsto (fun n => μ (Tn n)ᶜ) atTop (𝓝 0) := by
    have hvol (n : ℕ) : μ (Tn n)ᶜ = volume B - volume (Tn n) := by
      rw [Measure.restrict_apply (hTn n).compl, inter_comm, ← sdiff_eq]
      exact measure_sdiff (hTnB n) (hTn n).nullMeasurableSet
        (volume_euclideanBall_ne_top c (mul_pos (hθ0 n) hR).le)
    have hlim : Tendsto (fun n => volume (Tn n)) atTop (𝓝 (volume B)) := by
      have heq (n : ℕ) : volume (Tn n) =
          ENNReal.ofReal ((θ n * R) ^ d) * volume (euclideanBall (0 : Vec d) 1) :=
        volume_euclideanBall_eq_unit_mul_of_pos c (mul_pos (hθ0 n) hR)
      rw [show volume B = ENNReal.ofReal (R ^ d) * volume (euclideanBall (0 : Vec d) 1) from
        volume_euclideanBall_eq_unit_mul_of_pos c hR]
      simp_rw [heq]
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_)
        (Or.inr (volume_euclideanBall_ne_top 0 zero_le_one))
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 5)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 4)
        refine h.congr fun n => ?_
        change 1 / ((((n + 4 : ℕ)) : ℝ) + 1) = _
        push_cast
        ring
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const R).pow d
      simpa only [sub_zero, one_mul] using h
    simp_rw [hvol]
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume B)) hlim
      (Or.inl (volume_euclideanBall_ne_top c hR.le))
    simpa only [tsub_self] using h
  have hconv : Tendsto (fun n => eLpNorm (fun x => f₂ x - g n x) q μ) atTop (𝓝 0) := by
    have hfin : (∫⁻ x, ‖fm x‖ₑ ^ p ∂μ) ≠ ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 ENNReal.ofReal_ne_top
        hfmp.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hp0.le] at h
      exact h.ne
    have h0 := tendsto_setLIntegral_zero hfin hsmall
    have h1 := h0.ennrpow_const (1 / p)
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
    refine h1.congr fun n => ?_
    rw [hrest, eLpNorm_indicator_eq_eLpNorm_restrict (hTn n).compl,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top
        hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hgg (n m : ℕ) : eLpNorm (fun x => g n x - g m x) q μ ≤
      eLpNorm (fun x => f₂ x - g m x) q μ + eLpNorm (fun x => f₂ x - g n x) q μ := by
    have h : (fun x => g n x - g m x) =
        (fun x => f₂ x - g m x) - fun x => f₂ x - g n x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [h]
    exact eLpNorm_sub_le hq1
  -- the Hessians form a Cauchy sequence
  let h : Fin d → Fin d → ℕ → Lp ℝ q μ := fun i j n => (hHnm n i j).toLp _
  have hentry (r : Vec d → Mat d) (i j : Fin d) (hr : ∀ i j, MemLp (fun x => r x i j) q μ) :
      eLpNorm (fun x => r x i j) q μ ≤
        eLpNorm (fun x => vecEuclideanNorm (r x i)) q μ := by
    refine eLpNorm_mono_real (hr i j).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs]
    exact abs_apply_le_vecEuclideanNorm (r x i) j
  have hpair (n m : ℕ) (i j : Fin d) :
      eLpNorm (fun x => Hn n x i j - Hn m x i j) q μ ≤
        ENNReal.ofReal (CA * p) * eLpNorm (fun x => g n x - g m x) q μ := by
    obtain ⟨v, hvgrad, hv⟩ := exists_h10_poisson_sub hB (hg2 n) (hg2 m) (wn n) (wn m)
      (hwn n) (hwn m)
    have hr0 : ∀ x ∉ An (max n m), g n x - g m x = 0 := by
      intro x hx
      rw [hg0 _ n (le_max_left _ _) x hx, hg0 _ m (le_max_right _ _) x hx, sub_zero]
    obtain ⟨K, hKw, hKm, hKn⟩ := happly (max n m) (fun x => g n x - g m x)
      ((hgm n).sub (hgm m)) ((hgp n).sub (hgp m)) hr0 v hv
    have hae : (fun x => K x i j) =ᵐ[μ] fun x => Hn n x i j - Hn m x i j := by
      have hsub : HasWeakPartialDerivOn B j (fun x => v.toH1Function.grad x i)
          (fun x => Hn n x i j - Hn m x i j) := by
        intro ψ hψ hψc hψs
        have h₁ := hHnw n i j ψ hψ hψc hψs
        have h₂ := hHnw m i j ψ hψ hψc hψs
        have hDψ : Continuous (fun x => fderiv ℝ ψ x (basisVec j)) :=
          (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        have hDm : MemL2On B (fun x => fderiv ℝ ψ x (basisVec j)) :=
          (hDψ.memLp_of_hasCompactSupport (hψc.fderiv_apply ℝ _)).mono_measure
            Measure.restrict_le_self
        have hψm : MemL2On B ψ :=
          (hψ.continuous.memLp_of_hasCompactSupport hψc).mono_measure
            Measure.restrict_le_self
        have hu (k : ℕ) : IntegrableOn
            (fun x => (wn k).toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) B :=
          integrableOn_mul_of_memL2On ((wn k).toH1Function.gradMemL2 i) hDm
        have hH (k : ℕ) : IntegrableOn (fun x => Hn k x i j * ψ x) B :=
          integrableOn_mul_of_memL2On ((hHnm k i j).mono_exponent hq2) hψm
        have hl : (∫ x in B, v.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) =
            (∫ x in B, (wn n).toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) -
              ∫ x in B, (wn m).toH1Function.grad x i * fderiv ℝ ψ x (basisVec j) := by
          rw [← integral_sub (hu n) (hu m)]
          refine integral_congr_ae ?_
          filter_upwards [hvgrad] with x hx
          rw [show v.toH1Function.grad x i = (wn n).toH1Function.grad x i -
            (wn m).toH1Function.grad x i from congrFun hx i, sub_mul]
        have hr : (∫ x in B, (Hn n x i j - Hn m x i j) * ψ x) =
            (∫ x in B, Hn n x i j * ψ x) - ∫ x in B, Hn m x i j * ψ x := by
          rw [← integral_sub (hH n) (hH m)]
          exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
        rw [hl, hr, h₁, h₂]
        ring
      have hloc {r : Vec d → ℝ} (hr : MemLp r q μ) : LocallyIntegrableOn r B volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (hr.locallyIntegrable hq1)
      exact HasWeakPartialDerivOn.ae_eq hB (hloc (hKm i j))
        (hloc ((hHnm n i j).sub (hHnm m i j))) (hKw i j) hsub
    rw [← eLpNorm_congr_ae hae]
    exact (hentry K i j hKm).trans (hKn i)
  have hcauchy (i j : Fin d) : CauchySeq (h i j) := by
    refine EMetric.cauchySeq_iff.mpr fun ε hε => ?_
    have hbound : Tendsto (fun n => ENNReal.ofReal (CA * p) *
        (2 * eLpNorm (fun x => f₂ x - g n x) q μ)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (CA * p))
        (ENNReal.Tendsto.const_mul (a := 2) hconv (Or.inr ENNReal.ofNat_ne_top))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound.eventually_lt_const hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hd : edist (h i j n) (h i j m) =
        eLpNorm (fun x => Hn n x i j - Hn m x i j) q μ :=
      Lp.edist_toLp_toLp _ _ (hHnm n i j) (hHnm m i j)
    rw [hd]
    refine lt_of_le_of_lt ((hpair n m i j).trans (mul_le_mul_right (hgg n m) _)) ?_
    rcases le_total (eLpNorm (fun x => f₂ x - g n x) q μ)
      (eLpNorm (fun x => f₂ x - g m x) q μ) with hle | hle
    · refine lt_of_le_of_lt (mul_le_mul_right ?_ _) (hN m hm)
      rw [two_mul]
      exact add_le_add le_rfl hle
    · refine lt_of_le_of_lt (mul_le_mul_right ?_ _) (hN n hn)
      rw [two_mul]
      exact add_le_add hle le_rfl
  choose G hG using fun i j => cauchySeq_tendsto_of_complete (hcauchy i j)
  have hGq (i j : Fin d) : Tendsto (fun n => eLpNorm (fun x => Hn n x i j - G i j x) q μ)
      atTop (𝓝 0) := by
    have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hG i j)
    refine h0.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hHnm n i j).coeFn_toLp] with x hx
    change (h i j n) x - G i j x = _
    rw [hx]
  -- exponent two on the finite measure
  let K : ℝ≥0∞ := μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hK : K ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp0.le, sub_nonneg]
    exact one_div_le_one_div_of_le two_pos hp
  have hto2 {r : ℕ → Vec d → ℝ} (hr : ∀ n, AEStronglyMeasurable (r n) μ)
      (h : Tendsto (fun n => eLpNorm (r n) q μ) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (r n) 2 μ) atTop (𝓝 0) := by
    have h' := ENNReal.Tendsto.mul_const (b := K) h (Or.inr hK)
    rw [zero_mul] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq2 (hr n)
  obtain ⟨CE, hCE, henergy⟩ := exists_ball_poisson_energy_le hd c hR
  have hgradconv (i : Fin d) : Tendsto (fun n => eLpNorm
      ((fun x => (wn n).toH1Function.grad x i) - fun x => w₂.toH1Function.grad x i) 2 μ)
      atTop (𝓝 0) := by
    have hr2 := hto2 (r := fun n x => f₂ x - g n x)
      (fun n => (hf₂p.sub (hgp n)).aestronglyMeasurable) hconv
    have h' := ENNReal.Tendsto.const_mul (a := CE) hr2 (Or.inr hCE)
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => bot_le) fun n => ?_
    obtain ⟨v, hvgrad, hv⟩ := exists_h10_poisson_sub hB hf₂2 (hg2 n) w₂ (wn n) hw₂ (hwn n)
    have hb := henergy (hf₂2.sub (hg2 n)) v hv i
    refine le_trans (le_of_eq ?_) hb
    rw [eLpNorm_sub_comm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hvgrad] with x hx
    exact (congrFun hx i).symm
  have hw₂H (i : Fin d) : HasWeakGradientOn B (fun x => w₂.toH1Function.grad x i)
      (fun x j => G i j x) := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    exact HasWeakGradientOn.of_tendsto_eLpNorm (p := 2)
      (uSeq := fun n x => (wn n).toH1Function.grad x i)
      (DuSeq := fun n x j => Hn n x i j)
      (w₂.toH1Function.gradMemL2 i) (fun j => (Lp.memLp (G i j)).mono_exponent hq2)
      (fun n => (wn n).toH1Function.gradMemL2 i)
      (fun n j => (hHnm n i j).mono_exponent hq2) (fun n => hHnw n i) (hgradconv i)
      (fun j => hto2 (r := fun n x => Hn n x i j - G i j x)
        (fun n => ((hHnm n i j).sub (Lp.memLp (G i j))).aestronglyMeasurable) (hGq i j))
  have hvec {r : Vec d → Vec d} (hr : ∀ j, AEStronglyMeasurable (fun x => r x j) μ) :
      AEStronglyMeasurable (fun x => vecEuclideanNorm (r x)) μ :=
    (measurable_vecEuclideanNorm.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j => (hr j).aemeasurable)).aestronglyMeasurable
  have hGn (i : Fin d) : eLpNorm (fun x => vecEuclideanNorm (fun j => G i j x)) q μ ≤
      ENNReal.ofReal (CA * p) * eLpNorm f q μ := by
    have hlim : Tendsto (fun n => ENNReal.ofReal (CA * p) * eLpNorm f q μ +
        ∑ j, eLpNorm (fun x => Hn n x i j - G i j x) q μ) atTop
        (𝓝 (ENNReal.ofReal (CA * p) * eLpNorm f q μ + ∑ _j : Fin d, 0)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => hGq i j)
    rw [Finset.sum_const_zero, add_zero] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    have hdiff (j : Fin d) : AEStronglyMeasurable (fun x => Hn n x i j - G i j x) μ :=
      ((hHnm n i j).sub (Lp.memLp (G i j))).aestronglyMeasurable
    have hle : eLpNorm (fun x => vecEuclideanNorm (fun j => G i j x)) q μ ≤
        eLpNorm ((fun x => vecEuclideanNorm (Hn n x i)) +
          ∑ j, fun x => ‖Hn n x i j - G i j x‖) q μ := by
      refine eLpNorm_mono_real (hvec fun j => Lp.aestronglyMeasurable (G i j)) fun x => ?_
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply, Finset.sum_apply]
      have hsplit : (fun j => G i j x) =
          Hn n x i + -(fun j => Hn n x i j - G i j x) := by
        funext j
        simp only [Pi.add_apply, Pi.neg_apply]
        ring
      rw [hsplit]
      refine (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [vecEuclideanNorm_neg]
      refine (vecEuclideanNorm_le_sum_abs _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs]
    refine hle.trans ((eLpNorm_add_le hq1).trans (add_le_add ?_ ?_))
    · refine (hHnn n i).trans (mul_le_mul_right ?_ _)
      rw [← hfn]
      exact eLpNorm_indicator_le _ ((hTn n).diff hT)
    · refine (eLpNorm_sum_le hq1).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
      exact eLpNorm_norm _ (hdiff j)
  -- assembly
  refine ⟨fun x i j => H₁ x i j + G i j x, fun i j => ?_,
    fun i j => (hH₁m i j).add (Lp.memLp (G i j)), fun i => ?_⟩
  · intro ψ hψ hψc hψs
    have h₁ := hH₁w i j ψ hψ hψc hψs
    have h₂ := hw₂H i j ψ hψ hψc hψs
    have hDψ : Continuous (fun x => fderiv ℝ ψ x (basisVec j)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDm : MemL2On B (fun x => fderiv ℝ ψ x (basisVec j)) :=
      (hDψ.memLp_of_hasCompactSupport (hψc.fderiv_apply ℝ _)).mono_measure
        Measure.restrict_le_self
    have hψm : MemL2On B ψ :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).mono_measure Measure.restrict_le_self
    have hu (v : H10Function B) : IntegrableOn
        (fun x => v.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) B :=
      integrableOn_mul_of_memL2On (v.toH1Function.gradMemL2 i) hDm
    have hH1 : IntegrableOn (fun x => H₁ x i j * ψ x) B :=
      integrableOn_mul_of_memL2On ((hH₁m i j).mono_exponent hq2) hψm
    have hH2 : IntegrableOn (fun x => G i j x * ψ x) B :=
      integrableOn_mul_of_memL2On ((Lp.memLp (G i j)).mono_exponent hq2) hψm
    have hl : (∫ x in B, w.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) =
        (∫ x in B, w₁.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) +
          ∫ x in B, w₂.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j) := by
      rw [← integral_add (hu w₁) (hu w₂)]
      refine integral_congr_ae ?_
      filter_upwards [hw₂grad] with x hx
      have h := congrFun hx i
      rw [Pi.sub_apply] at h
      rw [show w₂.toH1Function.grad x i =
        w.toH1Function.grad x i - w₁.toH1Function.grad x i from h]
      ring
    have hr : (∫ x in B, (H₁ x i j + G i j x) * ψ x) =
        (∫ x in B, H₁ x i j * ψ x) + ∫ x in B, G i j x * ψ x := by
      rw [← integral_add hH1 hH2]
      exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
    rw [hl, hr, h₁, h₂]
    ring
  have hle : eLpNorm (fun x => vecEuclideanNorm (fun j => H₁ x i j + G i j x)) q μ ≤
      eLpNorm ((fun x => vecEuclideanNorm (H₁ x i)) +
        fun x => vecEuclideanNorm (fun j => G i j x)) q μ := by
    refine eLpNorm_mono_real (hvec fun j =>
      ((hH₁m i j).add (Lp.memLp (G i j))).aestronglyMeasurable) fun x => ?_
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply]
    exact vecEuclideanNorm_add_le (H₁ x i) fun j => G i j x
  refine hle.trans ((eLpNorm_add_le hq1).trans ((add_le_add (hH₁n' i) (hGn i)).trans_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hC1 hp0.le) (mul_nonneg hCA hp0.le),
    add_mul]

end IsotropicDrift.Foundations.NewtonForms

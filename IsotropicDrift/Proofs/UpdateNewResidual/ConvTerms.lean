/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.UpdateKernel.Distribution
import IsotropicDrift.Foundations.UpdateKernel.Gradient
import IsotropicDrift.Foundations.UpdatePartition.CurrentConvolution
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateWeights.CurrentMollifier
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import IsotropicDrift.Proofs.UpdateNewResidual.WeightedAvg

/-!
# The two convolution terms of the new residual (Section 11)

`S |Φ_S * (𝐉_ν - 𝒥𝐪_{z₀})(x)| + S |∇Γ_S * ∇·𝐉_ν (x)| ≤ C |T| W b`, where `𝐉_ν - 𝒥𝐪_{z₀} =
Σ_z η_z (𝒥𝐪_z - 𝒥𝐪_{z₀})` and `∇·𝐉_ν = Σ_z ∇η_z · (𝒥𝐪_z - 𝒥𝐪_{z₀})` on `B_S(x)` (the sum
of the weights, resp. of their gradients, being `1`, resp. `0`), `S ‖𝒥𝐪_z - 𝒥𝐪_{z₀}‖_{L̲^{2d}(B_S(x))}
≤ b`, with `Σ` over `T`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem newres_memLp_of_avg_le {e : ℝ≥0∞} {U : Set (Vec d)} {f : Vec d → ℝ} {B : ℝ}
    (hU : volume U ≠ ⊤) (h : avgLpNorm e U f ≤ ENNReal.ofReal B) :
    MemLp f e (volume.restrict U) := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hU] at hn
  have hv : (volume U)⁻¹ ^ (1 / e).toReal ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.inv_pos.mpr hU) ENNReal.toReal_nonneg).ne'
  exact lt_top_iff_ne_top.mpr fun ht => hn (by rw [ht, ENNReal.mul_top hv])

private theorem newres_integrable_kernel_mul {S : ℝ} {x : Vec d} {k g : Vec d → ℝ}
    (hk : Continuous k) (hk0 : ∀ y ∉ eBall x S, k y = 0) (hd : 0 < d)
    (hg : MemLp g (2 * d : ℕ) (volume.restrict (eBall x S))) :
    Integrable (fun y => k y * g y) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (eBall x S)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x S).lt_top⟩
  have hg1 : Integrable g (volume.restrict (eBall x S)) :=
    hg.integrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))
  have hcs : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall x S) fun y hy => hk0 y fun hyB => hy ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm (y - x)).trans (le_of_lt hyB)
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hcs
  have hint : IntegrableOn (fun y => k y * g y) (eBall x S) volume := by
    exact hg1.bdd_mul hk.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hC y)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint
  intro y hy
  by_contra hyB
  exact hy (by simp only [hk0 y hyB, zero_mul])

private theorem newres_div_scale {S B : ℝ} (hS : 0 < S) {a : ℝ≥0∞}
    (h : ENNReal.ofReal S * a ≤ ENNReal.ofReal B) : a ≤ ENNReal.ofReal (B / S) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hS).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hS.le, mul_comm S, div_mul_cancel₀ _ hS.ne']
  exact h

private theorem newres_integral_congr_ball {S : ℝ} {x : Vec d} {k f g : Vec d → ℝ}
    (hk0 : ∀ y ∉ eBall x S, k y = 0)
    (h : f =ᵐ[volume.restrict (eBall x S)] g) :
    ∫ y, k y * f y = ∫ y, k y * g y := by
  have hB : MeasurableSet (eBall x S) :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hB).mp h] with y hy
  by_cases hyB : y ∈ eBall x S
  · rw [hy hyB]
  · rw [hk0 y hyB, zero_mul, zero_mul]

/-- **The two convolution terms** (Section 11). -/
theorem newres_conv_terms (hd : 3 ≤ d) (ref : Kit d) (hΦ : MollifierSpec ref.mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (kit : Kit d), kit.mollifier = ref.mollifier → ∀ {S : ℝ}, 0 < S → ∀ (x : Vec d) (T : Finset (Fin d → ℤ)) {W N b : ℝ},
      0 ≤ W → (T.card : ℝ) * W ≤ N → 0 ≤ b →
      ∀ (η : (Fin d → ℤ) → Vec d → ℝ) (D Q : (Fin d → ℤ) → Vec d → Vec d)
        (J J₀ : Vec d → Vec d) (divJ : Vec d → ℝ),
      (∀ᵐ y ∂volume.restrict (eBall x S), ∀ z ∈ T,
        0 ≤ η z y ∧ η z y ≤ W ∧ S * vecEuclideanNorm (D z y) ≤ W) →
      (∀ z ∈ T, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) (Q z) ≤
        ENNReal.ofReal b) →
      (∀ z ∈ T, AEStronglyMeasurable (D z) (volume.restrict (eBall x S)) ∧
        AEStronglyMeasurable (Q z) (volume.restrict (eBall x S))) →
      (∀ᵐ y ∂volume.restrict (eBall x S), J y - J₀ y = ∑ z ∈ T, η z y • Q z y) →
      (∀ᵐ y ∂volume.restrict (eBall x S),
        divJ y = ∑ z ∈ T, vecDot (D z y) (Q z y)) →
      VecMemLp (2 * d : ℕ) (eBall x S) J → VecMemLp (2 * d : ℕ) (eBall x S) J₀ →
      S * vecEuclideanNorm (fun j => (∫ y, mollifierScaled kit.mollifier S (x - y) * J y j) -
          ∫ y, mollifierScaled kit.mollifier S (x - y) * J₀ y j) ≤ C * N * b ∧
      S * vecEuclideanNorm (fun j => ∫ y, dGammaS kit S (x - y) j * divJ y) ≤ C * N * b := by
  classical
  obtain ⟨Cc, hCc, hconv0⟩ := exists_update_convolution_bounds hd ref hΦ
  refine ⟨d * Cc, by positivity, ?_⟩
  intro kit hkit S hS x T W N b hW hN hb η D Q J J₀ divJ hw hQ hmeas hJ hdiv hJm hJ₀m
  have hΦk : MollifierSpec kit.mollifier := hkit ▸ hΦ
  have hdG : ∀ S', dGammaS kit S' = dGammaS ref S' := by
    intro S'
    have hg : gammaS kit S' = gammaS ref S' := by
      funext x; unfold gammaS; rw [hkit]
    funext y
    unfold dGammaS
    rw [hg]
  have hconv : ∀ {S : ℝ}, 0 < S → ∀ (x : Vec d) (f : Vec d → ℝ),
      MemLp f (2 * d : ℕ) (volume.restrict (eBall x S)) →
      (∀ i : Fin d, |∫ y, dGammaS kit S (x - y) i * f y| ≤
        Cc * S * (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal) ∧
      |∫ y, mollifierScaled kit.mollifier S (x - y) * f y| ≤
        Cc * (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal := by
    intro S hS x f hf
    have h := hconv0 hS x f hf
    simp only [hdG, hkit]
    exact h
  set B := eBall x S with hBdef
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hBtop : volume B ≠ ⊤ := volume_eBall_ne_top x S
  have he1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hbS : 0 ≤ b / S := div_nonneg hb hS.le
  have hQ' : ∀ z ∈ T, vecAvgLpNorm (2 * d : ℕ) B (Q z) ≤ ENNReal.ofReal (b / S) :=
    fun z hz => newres_div_scale hS (hQ z hz)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNnn : 0 ≤ N := le_trans (mul_nonneg (Nat.cast_nonneg _) hW) hN
  -- the first term
  have hf₂m : AEStronglyMeasurable (fun y => vecEuclideanNorm (J y - J₀ y))
      (volume.restrict B) := by
    have h1 : AEStronglyMeasurable (fun y => J y - J₀ y) (volume.restrict B) :=
      (AEMeasurable.of_eval (fun j => ((hJm j).sub (hJ₀m j)).aemeasurable)).aestronglyMeasurable
    exact continuous_vecEuclideanNorm.comp_aestronglyMeasurable h1
  have h2 := newres_weighted_avg_le (e := ((2 * d : ℕ) : ℝ≥0∞)) he1 (U := B) (b := b / S) hW T
    (fun z y => η z y) Q (fun y => vecEuclideanNorm (J y - J₀ y)) ?_ hQ' hf₂m ?_
  swap
  · filter_upwards [hw] with y hy z hz
    exact ⟨(hy z hz).1, (hy z hz).2.1⟩
  swap
  · filter_upwards [hJ, hw] with y hy hy2
    rw [abs_of_nonneg (vecEuclideanNorm_nonneg _), hy]
    refine (newres_norm_sum_le T _).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [vecEuclideanNorm_smul, abs_of_nonneg (hy2 z hz).1]
  set e : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞) with he
  have hr0 : 0 ≤ (T.card : ℝ) * W * (b / S) := by positivity
  have hk : Continuous (fun y => mollifierScaled kit.mollifier S (x - y)) :=
    (contDiff_mollifierScaled hΦk S).continuous.comp (continuous_const.sub continuous_id)
  have hk0 : ∀ y ∉ B, mollifierScaled kit.mollifier S (x - y) = 0 := by
    intro y hy
    refine UpdateKernel.mollifierScaled_eq_zero hΦk hS ?_
    rw [vecEuclideanNorm_sub_comm]
    exact not_lt.mp hy
  have hfjm : ∀ j, AEStronglyMeasurable (fun y => J y j - J₀ y j) (volume.restrict B) :=
    fun j => ((hJm j).sub (hJ₀m j)).aestronglyMeasurable
  have hfj : ∀ j, avgLpNorm e B (fun y => J y j - J₀ y j) ≤
      ENNReal.ofReal ((T.card : ℝ) * W * (b / S)) := fun j =>
    (newres_avgLpNorm_mono_abs (hfjm j) (Eventually.of_forall fun y => by
      simpa [Pi.sub_apply] using abs_apply_le_vecEuclideanNorm (J y - J₀ y) j)).trans h2
  have hfjmem : ∀ j, MemLp (fun y => J y j - J₀ y j) e (volume.restrict B) := fun j =>
    newres_memLp_of_avg_le hBtop (hfj j)
  have hterm2 : ∀ j, |(∫ y, mollifierScaled kit.mollifier S (x - y) * J y j) -
      ∫ y, mollifierScaled kit.mollifier S (x - y) * J₀ y j| ≤
      Cc * ((T.card : ℝ) * W * (b / S)) := by
    intro j
    have i1 := newres_integrable_kernel_mul hk hk0 (by omega) (hJm j)
    have i2 := newres_integrable_kernel_mul hk hk0 (by omega) (hJ₀m j)
    rw [← integral_sub i1 i2]
    have hsub : (fun y => mollifierScaled kit.mollifier S (x - y) * J y j -
        mollifierScaled kit.mollifier S (x - y) * J₀ y j) =
        fun y => mollifierScaled kit.mollifier S (x - y) * (J y j - J₀ y j) := by
      funext y; ring
    rw [hsub]
    refine ((hconv hS x _ (hfjmem j)).2).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hr0 (hfj j)) hCc
  have hv2 : S * vecEuclideanNorm (fun j => (∫ y, mollifierScaled kit.mollifier S (x - y) * J y j) -
      ∫ y, mollifierScaled kit.mollifier S (x - y) * J₀ y j) ≤ d * Cc * N * b := by
    refine ((mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sum_abs _) hS.le).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm2 j) hS.le)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : S * (d * (Cc * (↑T.card * W * (b / S)))) = d * Cc * ((T.card : ℝ) * W) * b := by
      field_simp
    rw [this]
    have h3 : d * Cc * ((T.card : ℝ) * W) * b ≤ d * Cc * N * b := by
      gcongr
    exact h3
  refine ⟨hv2, ?_⟩
  -- the second term
  have hdotm : ∀ z ∈ T, AEStronglyMeasurable (fun y => vecDot (D z y) (Q z y))
      (volume.restrict B) := by
    intro z hz
    unfold vecDot
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
    exact ((continuous_apply j).comp_aestronglyMeasurable (hmeas z hz).1).mul
      ((continuous_apply j).comp_aestronglyMeasurable (hmeas z hz).2)
  set g : Vec d → ℝ := fun y => ∑ z ∈ T, vecDot (D z y) (Q z y) with hg
  have hgm : AEStronglyMeasurable (fun y => S * g y) (volume.restrict B) :=
    (Finset.aestronglyMeasurable_fun_sum _ hdotm).const_mul S
  have h3 := newres_weighted_avg_le (e := e) he1 (U := B) (b := b / S) hW T
    (fun z y => S * vecEuclideanNorm (D z y)) Q (fun y => S * g y) ?_ hQ' hgm ?_
  swap
  · filter_upwards [hw] with y hy z hz
    exact ⟨mul_nonneg hS.le (vecEuclideanNorm_nonneg _), (hy z hz).2.2⟩
  swap
  · refine Eventually.of_forall fun y => ?_
    rw [abs_mul, abs_of_pos hS]
    have h4 : |g y| ≤ ∑ z ∈ T, vecEuclideanNorm (D z y) * vecEuclideanNorm (Q z y) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun z _ => abs_vecDot_le_vecEuclideanNorm_mul _ _)
    calc S * |g y| ≤ S * ∑ z ∈ T, vecEuclideanNorm (D z y) * vecEuclideanNorm (Q z y) :=
          mul_le_mul_of_nonneg_left h4 hS.le
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hgS : avgLpNorm e B (fun y => S * g y) = ENNReal.ofReal S * avgLpNorm e B g := by
    have : (fun y => S * g y) = S • g := by funext y; simp
    rw [this]
    unfold avgLpNorm
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hS.le]
  have hgavg : avgLpNorm e B g ≤ ENNReal.ofReal ((T.card : ℝ) * W * (b / S) / S) := by
    rw [hgS] at h3
    exact newres_div_scale hS h3
  have hgmem : MemLp g e (volume.restrict B) := newres_memLp_of_avg_le hBtop hgavg
  have hr3 : 0 ≤ (T.card : ℝ) * W * (b / S) / S := by positivity
  have hterm3 : ∀ j, |∫ y, dGammaS kit S (x - y) j * divJ y| ≤
      Cc * S * ((T.card : ℝ) * W * (b / S) / S) := by
    intro j
    have hk0' : ∀ y ∉ B, dGammaS kit S (x - y) j = 0 := by
      intro y hy
      have : dGammaS kit S (x - y) = 0 := by
        refine UpdateKernel.dGammaS_eq_zero_off_open_ball hd kit hΦk hS ?_
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hS, sub_zero, vecEuclideanNorm_sub_comm]
        exact not_lt.mpr (not_lt.mp hy)
      rw [this]; rfl
    rw [newres_integral_congr_ball (k := fun y => dGammaS kit S (x - y) j) (g := g) hk0' hdiv]
    refine ((hconv hS x g hgmem).1 j).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hr3 hgavg)
      (mul_nonneg hCc hS.le)
  refine ((mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sum_abs _) hS.le).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm3 j) hS.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : S * (d * (Cc * S * ((T.card : ℝ) * W * (b / S) / S))) = d * Cc * ((T.card : ℝ) * W) * b := by
    field_simp
  rw [this]
  gcongr

end IsotropicDrift.Construction

end

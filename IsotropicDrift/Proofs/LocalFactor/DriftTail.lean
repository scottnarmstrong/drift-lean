/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Proofs.LocalFactor.Ball
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import IsotropicDrift.Foundations.Gamma.Calculus
import IsotropicDrift.Proofs.Cover.Environment
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The drift on `B_z`: integrability and the `Γ₁` tail (Section 15)

`‖b‖_{L^{2d}(B_z)} ≤ O_{Γ₁}(C(d) η)`. The print sums the increments `b_l - b_{l-1}`; here the
sum is already packaged in Lemma `l.drift`, applied at the one scale `m = d` (so that `B_z` lies
in the cube of side `3^d` about `z`): the bounds for `b_d` on the cube of side `3^{d+2}` and for
`b_n - b_d` on the cube of side `3^d`, uniform in `n ≥ d`, pass to the limit `n → ∞`.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d} {b : Ω → Vec d → Vec d}

/-- Almost surely the drift limit lies in `L^{2d}` of every bounded set, componentwise. -/
theorem localFactor_ae_memLp_drift (hd : 3 ≤ d) {α η Lam : ℝ} (hα : 1 < α) (hη : 0 < η)
    (henv : IsRandomEnvironment a bs) (hell : Ellipticity P 1 Lam a)
    (hscale : ScaleDecomposition P 1 η α a bs) (hb : IsDriftLimit P bs b) :
    ∀ᵐ ω ∂P, AEStronglyMeasurable (b ω) volume ∧ ∀ s : Set (Vec d), Bornology.IsBounded s →
      ∀ i : Fin d, MemLp (fun y => b ω y i) (2 * d : ℕ) (volume.restrict s) := by
  filter_upwards [hb, IsotropicDrift.Cover.ae_inRealizationSpace hd hα hη henv hell hscale]
    with ω hω hreal
  refine ⟨hω.1, fun s hs i => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, s ⊆ cube 0 R := by
    obtain ⟨C, hC⟩ := hs.exists_norm_le
    refine ⟨2 * C + 1, fun y hy => mem_univ_pi.mpr fun j => ?_⟩
    have h := (norm_le_pi_norm y j).trans (hC y hy)
    rw [Real.norm_eq_abs, abs_le] at h
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  obtain ⟨m, hm⟩ := ((hω.2 R).eventually (gt_mem_nhds zero_lt_one)).exists
  have hbm : MemLp (fun y => bs m ω y i) (2 * d : ℕ) (volume.restrict s) :=
    (hreal.2.2 m _ hs.isCompact_closure i).mono_measure
      (Measure.restrict_mono_set volume subset_closure)
  have hbsm : AEStronglyMeasurable (bs m ω) volume :=
    ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun y => bs m ω y - b ω y) volume := hbsm.sub hω.1
  have hdiff : MemLp (fun y => bs m ω y i - b ω y i) (2 * d : ℕ) (volume.restrict s) := by
    have hcube : MemLp (fun y => vecEuclideanNorm (bs m ω y - b ω y)) (2 * d : ℕ)
        (volume.restrict (cube 0 R)) :=
      memLp_iff.mpr (hm.trans ENNReal.one_lt_top)
    refine (hcube.mono_measure (Measure.restrict_mono_set volume hR)).mono
      ((continuous_apply i).comp_aestronglyMeasurable hmeas.restrict)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm (bs m ω y - b ω y) i
  refine (hbm.sub hdiff).ae_eq (Eventually.of_forall fun y => ?_)
  exact sub_sub_cancel (bs m ω y i) (b ω y i)

/-- **The `Γ₁` bound of the drift on `B_z`** (Section 15), with `C = C(d)`. -/
theorem localFactor_drift_tail (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 1 < α → ∀ η : ℝ, 0 < η →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P 1 η α a bs → IsDriftLimit P bs b →
        ∀ z : Fin d → ℤ,
          IsBigOGammaOne P (fun ω => eLpNorm (fun y => vecEuclideanNorm (b ω y))
            (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict (eBall (latticePoint z) (Real.sqrt d)))) (K * η) := by
  obtain ⟨Cb, hCb, hdrift⟩ := l_drift d hd
  have hd₀ : 0 < d := by omega
  set F : ℝ := ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) with hF
  have hF0 : 0 < F := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨F * ((Real.exp 1 + 1) * (3 * Cb + Cb)), by positivity, ?_⟩
  intro α hα η hη Ω _ P _ a bs b henv hscale hb z t ht
  have hexp : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    ring_nf
  set Q := cube (latticePoint z) ((3 : ℝ) ^ d) with hQ
  set A : Ω → ℝ≥0∞ := fun ω => avgLpNorm (2 * d : ℕ)
    (cube (latticePoint z) ((3 : ℝ) ^ (d + 2))) (fun x => vecEuclideanNorm (bs d ω x)) with hA
  set D : ℕ → Ω → ℝ≥0∞ := fun n ω => avgLpNorm (2 * d : ℕ) Q
    (fun x => vecEuclideanNorm (bs n ω x - bs d ω x)) with hD
  have hAm : Measurable A := measurable_driftCubeNorm hd₀ (henv.2 d) z (d + 2)
  have hDm (n : ℕ) : Measurable (D n) :=
    measurable_driftCubeNorm hd₀ ((henv.2 n).sub (henv.2 d)) z d
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal F * (ENNReal.ofReal 3 * A ω + D n ω)
    with hY
  set c : ℝ := t * (F * ((Real.exp 1 + 1) * (3 * Cb + Cb)) * η) with hc
  have htail (n : ℕ) (hn : d ≤ n) : P {ω | ENNReal.ofReal c < Y n ω} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
    have h := hdrift α hα 1 η one_pos hη Ω P a bs henv hscale d n hn z
    rw [mul_one] at h
    have h3A (s : ℝ) (hs : 1 ≤ s) : P {ω | ENNReal.ofReal (s * (3 * (Cb * η))) <
        ENNReal.ofReal 3 * A ω} ≤ ENNReal.ofReal (Real.exp (-s)) := by
      refine le_trans (measure_mono fun ω hω => ?_) (h.1 s hs)
      change ENNReal.ofReal (s * (Cb * η)) < A ω
      change ENNReal.ofReal (s * (3 * (Cb * η))) < ENNReal.ofReal 3 * A ω at hω
      rw [mul_left_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at hω
      exact (ENNReal.mul_lt_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mp hω
    have hDt (s : ℝ) (hs : 1 ≤ s) : P {ω | ENNReal.ofReal (s * (Cb * η)) < D n ω} ≤
        ENNReal.ofReal (Real.exp (-s)) := by
      refine le_trans (measure_mono fun ω hω => ?_) (h.2 s hs)
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hs))) hω
      refine mul_le_of_le_one_right (by positivity) ?_
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ?_)
      exact mul_nonneg (by linarith only [hα]) (Nat.cast_nonneg d)
    have hsum := Foundations.tail_add_le_exp (P := P)
      (hAm.const_mul (ENNReal.ofReal 3)).aemeasurable (hDm n).aemeasurable
      (A := 3 * (Cb * η)) (B := Cb * η) (by positivity) (by positivity) h3A hDt t ht
    refine le_trans (measure_mono fun ω hω => ?_) hsum
    change ENNReal.ofReal c < ENNReal.ofReal F * (ENNReal.ofReal 3 * A ω + D n ω) at hω
    have hcF : c = F * (t * ((Real.exp 1 + 1) * (3 * (Cb * η) + Cb * η))) := by
      rw [hc]
      ring
    rw [hcF, ENNReal.ofReal_mul hF0.le] at hω
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hF0).ne'
      ENNReal.ofReal_ne_top).mp hω
  -- passage to the limit
  set X : Ω → ℝ≥0∞ := fun ω => eLpNorm (fun y => vecEuclideanNorm (b ω y))
    (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (eBall (latticePoint z) (Real.sqrt d)))
    with hX
  let S : ℕ → Set Ω := fun N => ⋂ n, ⋂ (_ : N + d ≤ n), {ω | ENNReal.ofReal c < Y n ω}
  have hS : Monotone S := fun M N hMN ω hω => mem_iInter₂.mpr fun n hn =>
    mem_iInter₂.mp hω n (le_trans (Nat.add_le_add_right hMN d) hn)
  have hSle (N : ℕ) : P (S N) ≤ ENNReal.ofReal (Real.exp (-t)) :=
    (measure_mono fun ω hω => mem_iInter₂.mp hω (N + d) le_rfl).trans
      (htail (N + d) (Nat.le_add_left d N))
  have hsub : {ω | ENNReal.ofReal c < X ω} ≤ᵐ[P] ⋃ N, S N := by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, Q ⊆ cube 0 R := by
      obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ j, |latticePoint z j| ≤ k :=
        ⟨‖latticePoint z‖, fun j => Real.norm_eq_abs (latticePoint z j) ▸
          norm_le_pi_norm (latticePoint z) j⟩
      refine ⟨2 * k + (3 : ℝ) ^ d, fun y hy => mem_univ_pi.mpr fun j => ?_⟩
      have h := mem_univ_pi.mp hy j
      have hj := abs_le.mp (hk j)
      simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
      exact ⟨by linarith only [h.1, hj.1], by linarith only [h.2, hj.2]⟩
    filter_upwards [hb] with ω hω hlt
    change ENNReal.ofReal c < X ω at hlt
    have hbsm (n : ℕ) : AEStronglyMeasurable (bs n ω) volume :=
      ((henv.2 n).comp measurable_prodMk_left).aestronglyMeasurable
    have hmeas {f : Vec d → Vec d} (hf : AEStronglyMeasurable f volume) :
        AEStronglyMeasurable (fun y => vecEuclideanNorm (f y)) (volume.restrict Q) :=
      (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hf).restrict
    set ε : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun y => vecEuclideanNorm (bs n ω y - b ω y))
      (2 * d : ℕ) (volume.restrict Q) with hε
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω.2 R)
        (fun _ => bot_le) fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hR)
    have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := exponent_one_le hd₀
    have htri {f g h : Vec d → Vec d} (hf : AEStronglyMeasurable f volume)
        (hg : AEStronglyMeasurable g volume) (hfg : ∀ y, h y = f y + g y) :
        eLpNorm (fun y => vecEuclideanNorm (h y)) (2 * d : ℕ) (volume.restrict Q) ≤
          eLpNorm (fun y => vecEuclideanNorm (f y)) (2 * d : ℕ) (volume.restrict Q) +
          eLpNorm (fun y => vecEuclideanNorm (g y)) (2 * d : ℕ) (volume.restrict Q) := by
      have hh : h = fun y => f y + g y := funext hfg
      refine le_trans (eLpNorm_mono_real (hmeas (hh ▸ hf.add hg))
        (g := fun y => vecEuclideanNorm (f y) + vecEuclideanNorm (g y)) fun y => ?_)
        (eLpNorm_add_le hp1)
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), hfg y]
      exact vecEuclideanNorm_add_le _ _
    have hbound (n : ℕ) : X ω ≤ Y n ω + ε n := by
      have h1 : X ω ≤ eLpNorm (fun y => vecEuclideanNorm (b ω y)) (2 * d : ℕ)
          (volume.restrict Q) := by
        change eLpNorm _ (ENNReal.ofReal (2 * (d : ℝ))) _ ≤ _
        rw [hexp]
        exact eLpNorm_mono_measure _
          (Measure.restrict_mono_set volume (localFactor_eBall_subset_cube hd _))
      have h2 := htri (f := bs n ω) (g := fun y => b ω y - bs n ω y) (h := b ω) (hbsm n)
        (hω.1.sub (hbsm n)) fun y => (add_sub_cancel _ _).symm
      have h3 : eLpNorm (fun y => vecEuclideanNorm (b ω y - bs n ω y)) (2 * d : ℕ)
          (volume.restrict Q) = ε n := by
        refine congrArg (fun f => eLpNorm f (2 * d : ℕ) (volume.restrict Q)) (funext fun y => ?_)
        rw [← neg_sub (bs n ω y) (b ω y), ← neg_one_smul ℝ (bs n ω y - b ω y),
          vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
      have h4 := htri (f := bs d ω) (g := fun y => bs n ω y - bs d ω y) (h := bs n ω)
        (hbsm d) ((hbsm n).sub (hbsm d)) fun y => (add_sub_cancel _ _).symm
      have h5 : eLpNorm (fun y => vecEuclideanNorm (bs n ω y)) (2 * d : ℕ)
          (volume.restrict Q) ≤ Y n ω := by
        refine h4.trans ?_
        have hR3 : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
        rw [restrict_eLpNorm_cube_eq hd₀ (latticePoint z) hR3,
          restrict_eLpNorm_cube_eq hd₀ (latticePoint z) hR3, ← hF, ← mul_add]
        refine mul_le_mul_right (add_le_add ?_ le_rfl) _
        have h9 : (((3 : ℝ) ^ (d + 2) / (3 : ℝ) ^ d) ^ (1 / 2 : ℝ)) = 3 := by
          rw [pow_add, mul_div_cancel_left₀ _ hR3.ne', ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        have h := avgLpNorm_cube_le hd₀ (latticePoint z) hR3
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.le_add_right d 2))
          (fun x => vecEuclideanNorm (bs d ω x))
        rwa [h9] at h
      calc X ω ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ Y n ω + ε n := add_le_add h5 h3.le
    have hgap : 0 < X ω - ENNReal.ofReal c := tsub_pos_of_lt hlt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hε0.eventually (gt_mem_nhds hgap))
    refine mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn => ?_⟩
    have hεn := hN n (le_trans (Nat.le_add_right N d) hn)
    have h : ENNReal.ofReal c + ε n < Y n ω + ε n :=
      lt_of_lt_of_le (lt_tsub_iff_left.mp hεn) (hbound n)
    exact (ENNReal.add_lt_add_iff_right (ne_top_of_lt hεn)).mp h
  calc P {ω | ENNReal.ofReal c < X ω} ≤ P (⋃ N, S N) := measure_mono_ae hsub
    _ = ⨆ N, P (S N) := hS.measure_iUnion
    _ ≤ ENNReal.ofReal (Real.exp (-t)) := iSup_le hSle

end IsotropicDrift.LocalFactor

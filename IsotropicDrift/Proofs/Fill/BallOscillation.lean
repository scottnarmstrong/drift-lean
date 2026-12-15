/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.SobolevClips
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.Scaling.MorreyLipschitz

/-!
# Oscillation of square-integrable data on a ball

A bounded weak gradient controls the essential oscillation on each
convex sampling ball. Bounded Sobolev clips permit applying the
Lipschitz representative theorem before a value bound is known.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Local oscillation on an open Euclidean ball with essentially bounded
weak gradient, with a constant depending only on dimension. -/
theorem exists_fillBall_oscillation (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      let U := eBall z r
      ∀ u : H1Function U, ∀ l : ℝ, 0 ≤ l →
        (∀ᵐ x ∂volumeOn U, vecEuclideanNorm (u.grad x) ≤ l) →
        ∃ m : ℝ, ∀ᵐ x ∂volumeOn U, u x ∈ Icc (m - C * r * l) (m + C * r * l) := by
  obtain ⟨C, hC, hLip⟩ := Foundations.Scaling.exists_lipschitz_on_convex_of_w1p_top hd
  refine ⟨2 * C, by positivity, ?_⟩
  intro z r hr U u l hl hG
  have hu : U = euclideanBall z r := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  have ho : IsOpen U := hu ▸ isOpen_euclideanBall z r
  have hc : Convex ℝ U := hu ▸ convex_euclideanBall z r
  have hfinite : volume U < ∞ := hu ▸ (isOpenBoundedConvexDomain_euclideanBall z hr).volume_lt_top
  have hpos : 0 < volume U := hu ▸ volume_euclideanBall_pos z hr
  have hg : GradMemLpOn U ⊤ u.grad := by
    intro i
    apply memLp_top_of_bound (u.gradMemL2 i).aestronglyMeasurable l
    filter_upwards [hG] with x hx
    exact ((norm_le_pi_norm (u.grad x) i).trans (norm_le_vecEuclideanNorm (u.grad x))).trans hx
  let w := fillClipW1p ho hfinite.ne u hg
  have hv (n : ℕ) : ∃ v : Vec d → ℝ, v =ᵐ[volumeOn U] (w n).toFun ∧
      EuclideanHolderSeminormLE U v 1 (C * l) := by
    obtain ⟨v, hv, h⟩ := hLip U ho hc (w n)
    refine ⟨v, hv, h.mono_const (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
    have hm := (w n).gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable
    have he : eLpNorm (fun x => vecEuclideanNorm ((w n).grad x)) ⊤ (volumeOn U) ≤ ENNReal.ofReal l := by
      rw [eLpNorm_exponent_top hm]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [hG] with x hx
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact (fillClipH1_grad_le ho hfinite.ne u n x).trans hx
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal hl] at ht
  choose v he hV using hv
  have hCommon : ∀ᵐ x ∂volumeOn U, x ∈ U ∧ ∀ n, v n x = (w n).toFun x := by
    filter_upwards [ae_restrict_mem ho.measurableSet, ae_all_iff.mpr he] with x hx hvx
    exact ⟨hx, hvx⟩
  have hne : NeBot (ae (volumeOn U)) := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hpos.ne')
  obtain ⟨y, hy, hye⟩ := hCommon.exists
  refine ⟨u y, ?_⟩
  filter_upwards [hCommon] with x hx
  obtain ⟨n, hn⟩ := ((fillClipH1_eventually_eq ho hfinite.ne u x).and
    (fillClipH1_eventually_eq ho hfinite.ne u y)).exists
  have h := hV n x hx.1 y hy
  change |v n x - v n y| ≤ C * l * vecEuclideanNorm (x - y) ^ (1 : ℝ) at h
  rw [hx.2 n, hye n, Real.rpow_one] at h
  change |fillClipH1 ho hfinite.ne u n x - fillClipH1 ho hfinite.ne u n y| ≤ _ at h
  dsimp only at hn
  rw [hn.1, hn.2] at h
  have hxy : vecEuclideanNorm (x - y) ≤ 2 * r := by
    rw [show x - y = (x - z) + (-(y - z)) by abel]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
    have hhx : vecEuclideanNorm (x - z) < r := hx.1
    have hhy : vecEuclideanNorm (y - z) < r := hy
    linarith only [hhx, hhy]
  have hbound := h.trans (mul_le_mul_of_nonneg_left hxy (mul_nonneg hC.le hl))
  rw [show C * l * (2 * r) = 2 * C * r * l by ring] at hbound
  obtain ⟨hlo, hup⟩ := abs_le.mp hbound
  exact ⟨by linarith only [hlo], by linarith only [hup]⟩

end IsotropicDrift.Construction

end

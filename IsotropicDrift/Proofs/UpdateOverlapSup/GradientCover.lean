/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapSup.GradientStep
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateSolve.Regularity
import IsotropicDrift.Proofs.UpdateTrialCap.Norms

/-!
# The gradient bound on `V_{1.5}`

Section 11: "The gradient bound follows with `ε = S/10` on a cover of `V_{1.5}`".  The
gradient step on `B_{S/80}(y)` (`ε = S/10`) for the points `y` of a finite net of `V_{1.5}`,
whose cardinality depends on `d` only, gives
`S ‖1_{ℝ^d ∖ 𝒦_n} ∇u‖_{L̲^{4d}(V_{1.5})} ≤ C sup_{V_{1.8}} |u|`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- A finite net: `B_r(0)` is covered by finitely many unit balls centred in `B̄_r(0)`. -/
theorem ovSup_unit_net (d : ℕ) (r : ℝ) :
    ∃ t : Finset (Vec d), (∀ w ∈ t, vecEuclideanNorm w ≤ r) ∧
      ∀ x : Vec d, vecEuclideanNorm x < r → ∃ w ∈ t, vecEuclideanNorm (x - w) < 1 := by
  let U : Set (Vec d) := {x | vecEuclideanNorm x ≤ r}
  have hUc : IsClosed U := isClosed_le continuous_vecEuclideanNorm continuous_const
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_closedBall.subset (show U ⊆ Metric.closedBall 0 r from
      fun x (hx : vecEuclideanNorm x ≤ r) => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_vecEuclideanNorm _).trans hx)
  have hU : IsCompact U := Metric.isCompact_of_isClosed_isBounded hUc hUb
  have hopen : ∀ w : Vec d, IsOpen {x : Vec d | vecEuclideanNorm (x - w) < 1} := fun w =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  obtain ⟨b, hbU, hb, hcover⟩ := hU.elim_finite_subcover_image (b := U)
    (c := fun w => {x : Vec d | vecEuclideanNorm (x - w) < 1}) (fun w _ => hopen w)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, by
      change vecEuclideanNorm (x - x) < 1
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact zero_lt_one⟩)
  refine ⟨hb.toFinset, fun w hw => hbU (hb.mem_toFinset.mp hw), fun x hx => ?_⟩
  have hxU : x ∈ U := show vecEuclideanNorm x ≤ r from hx.le
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hcover hxU)
  exact ⟨w, hb.mem_toFinset.mpr hw, hxw⟩

/-- A normalized `L²` norm is at most the supremum on any larger set. -/
theorem ovSup_avg_two_le_sup {B U : Set (Vec d)} (hB : MeasurableSet B) (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ∞) (hBU : B ⊆ U) {u v : Vec d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hv : AEStronglyMeasurable v (volume.restrict B)) (hvu : ∀ x ∈ B, ‖v x‖ₑ ≤ ‖u x‖ₑ) :
    avgLpNorm 2 B v ≤ eLpNorm u ⊤ (volume.restrict U) := by
  have hprob : IsProbabilityMeasure ((volume B)⁻¹ • volume.restrict B) :=
    ⟨by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hB0 hBt]⟩
  have hae : ∀ᵐ x ∂volume.restrict B, ‖v x‖ₑ ≤ eLpNorm u ⊤ (volume.restrict U) := by
    have h : ∀ᵐ x ∂volume.restrict U, ‖u x‖ₑ ≤ eLpNorm u ⊤ (volume.restrict U) := by
      rw [eLpNorm_exponent_top hu]
      exact enorm_ae_le_eLpNormEssSup u _
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBU h, ae_restrict_mem hB] with x hx hxB
    exact (hvu x hxB).trans hx
  unfold avgLpNorm
  refine (eLpNorm_le_of_ae_enorm_bound (p := 2) (hv.smul_measure _)
    (Measure.ae_smul_measure hae _)).trans_eq ?_
  simp

/-- **The gradient bound on the cover** (Section 11; see the module docstring). -/
theorem ovSup_gradient_cover (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (ovSupKit hd).Standing p → ∀ (Bs₁ Bs₂ : Set (Label d)),
      IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₁ → x ∈ overlapHFour H) →
      ∀ (z₀ : Vec d) (S : ℝ), 0 < S → (3 : ℝ) ^ T.mShifted n ≤ S / 10 →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A (eBall z₀ (39 / 10 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z₀ (39 / 10 * S)), x ∉ obstacleSet Bs₁ →
        OpNormLe (A x - 1) (2 * K.cEff)) →
      ∀ u : H1Function (eBall z₀ (39 / 10 * S)),
      (∀ ψ : H10Function (eBall z₀ (39 / 10 * S)),
        ∫ x in eBall z₀ (39 / 10 * S), vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
        VecMemLp (4 * d : ℕ) (eBall z₀ (3 / 2 * S))
            (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
        ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall z₀ (3 / 2 * S))
              (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
            ENNReal.ofReal C * eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (9 / 5 * S))) := by
  classical
  obtain ⟨Cg, hCg, hgs⟩ := ovSup_gradient_step hd
  obtain ⟨t, ht, hcov⟩ := ovSup_unit_net d 120
  refine ⟨80 * Cg * (t.card + 1), by positivity, ?_⟩
  refine ForHierarchyScales.mono hgs ?_
  intro K α T hgs E η Λ n p hκ Bs₁ Bs₂ hpair H hH hK₁Z z₀ S hS hm A μ M hμ hA hnear u hsol
  set R : ℝ := S / 80 with hRdef
  have hR : 0 < R := by positivity
  have h8R : 8 * R = S / 10 := by rw [hRdef]; ring
  have hV : IsOpen (eBall z₀ (39 / 10 * S)) :=
    Foundations.HarnackCore.isOpen_eBall z₀ (by positivity)
  set c : Vec d → Vec d := fun w => z₀ + R • w with hcdef
  have hcdist : ∀ w ∈ t, vecEuclideanNorm (c w - z₀) ≤ 3 / 2 * S := by
    intro w hw
    have h : c w - z₀ = R • w := add_sub_cancel_left _ _
    rw [h, vecEuclideanNorm_smul, abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left (ht w hw) hR.le).trans_eq (by rw [hRdef]; ring)
  have hball8 : ∀ w ∈ t, eBall (c w) (8 * R) ⊆ eBall z₀ (9 / 5 * S) := by
    intro w hw x hx
    have hx' : vecEuclideanNorm (x - c w) < 8 * R := hx
    change vecEuclideanNorm (x - z₀) < 9 / 5 * S
    have h := vecEuclideanNorm_add_le (x - c w) (c w - z₀)
    rw [sub_add_sub_cancel] at h
    linarith only [h, hx', hcdist w hw, h8R, hS]
  have h18V : eBall z₀ (9 / 5 * S) ⊆ eBall z₀ (39 / 10 * S) :=
    Foundations.HarnackCore.eBall_mono_radius z₀ (by linarith only [hS])
  set g := vecIndicator (obstacleSet Bs₂)ᶜ u.grad with hg
  set Msup := eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (9 / 5 * S))) with hMsup
  have hum : AEStronglyMeasurable u.toFun (volume.restrict (eBall z₀ (9 / 5 * S))) :=
    u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ h18V)
  have hpiece : ∀ w ∈ t, VecMemLp (4 * d : ℕ) (eBall (c w) R) g ∧
      vecAvgLpNorm (4 * d : ℕ) (eBall (c w) R) g ≤ ENNReal.ofReal (Cg / R) * Msup := by
    intro w hw
    have h8 : 0 < 8 * R := by positivity
    obtain ⟨hmem, hbd⟩ := hgs E η Λ n hκ Bs₁ Bs₂ hpair H hH hK₁Z (c w) R (hm.trans_eq h8R.symm)
      hV ((hball8 w hw).trans h18V) hμ hA hnear u hsol
    refine ⟨hmem, hbd.trans (mul_le_mul' le_rfl ?_)⟩
    have hBm : MeasurableSet (eBall (c w) (8 * R)) :=
      (Foundations.HarnackCore.isOpen_eBall _ h8).measurableSet
    have hZm : MeasurableSet (overlapHFour H) :=
      (isOpen_biUnion fun β _ => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    exact ovSup_avg_two_le_sup hBm (Foundations.HarnackCore.volume_eBall_pos _ h8).ne'
      (Foundations.HarnackCore.volume_eBall_ne_top _ h8) (hball8 w hw) hum
      ((hum.mono_measure (Measure.restrict_mono_set _ (hball8 w hw))).indicator hZm.compl)
      (fun x _ => enorm_indicator_le_enorm_self u.toFun x)
  set W : Vec d → Set (Vec d) := fun w => eBall (c w) R with hWdef
  have h32 : 0 < 3 / 2 * S := by positivity
  have hcover : eBall z₀ (3 / 2 * S) ⊆ ⋃ w ∈ t, W w := by
    intro x hx
    have hx' : vecEuclideanNorm (x - z₀) < 3 / 2 * S := hx
    have hn : vecEuclideanNorm (R⁻¹ • (x - z₀)) < 120 := by
      rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR]
      exact hx'.trans_eq (by rw [hRdef]; ring)
    obtain ⟨w, hw, hxw⟩ := hcov _ hn
    refine mem_iUnion₂.mpr ⟨w, hw, ?_⟩
    change vecEuclideanNorm (x - c w) < R
    have he : x - c w = R • (R⁻¹ • (x - z₀) - w) := by
      rw [smul_sub, smul_inv_smul₀ hR.ne', hcdef, sub_add_eq_sub_sub]
    rw [he, vecEuclideanNorm_smul, abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hxw hR).trans_eq (mul_one R)
  have hmemU : ∀ i : Fin d, MemLp (fun x => g x i) (4 * d : ℕ)
      (volume.restrict (⋃ w ∈ t, W w)) := fun i =>
    Construction.memLp_restrict_finset_biUnion (by exact_mod_cast (show 4 * d ≠ 0 by omega))
      (ENNReal.natCast_ne_top _) t fun w hw => (hpiece w hw).1 i
  have hmem : VecMemLp (4 * d : ℕ) (eBall z₀ (3 / 2 * S)) g := fun i =>
    (hmemU i).mono_measure (Measure.restrict_mono_set _ hcover)
  refine ⟨hmem, ?_⟩
  have hq : (1 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 4 * d by omega)
  have hsum := Construction.trialCap_avgLpNorm_le_sum t (W := W) (B := eBall z₀ (3 / 2 * S))
    (Foundations.HarnackCore.isOpen_eBall z₀ h32).measurableSet
    (fun w _ => (Foundations.HarnackCore.isOpen_eBall _ hR).measurableSet) hcover
    (fun w _ => by
      have h := Construction.volume_eBall_scale (c w) z₀ hR h32
      rw [h]
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ((one_le_div hR).mpr ?_))
      rw [hRdef]; linarith only [hS]) hq (v := fun x => vecEuclideanNorm (g x))
    (fun w hw => (GradMemLpOn.memLp_vecEuclideanNorm
      (show GradMemLpOn (W w) _ g from (hpiece w hw).1)).aestronglyMeasurable)
  have hbound : vecAvgLpNorm (4 * d : ℕ) (eBall z₀ (3 / 2 * S)) g ≤
      (t.card : ℝ≥0∞) * (ENNReal.ofReal (Cg / R) * Msup) := by
    refine hsum.trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul t _ _ fun w hw => (hpiece w hw).2
  have hconst : ENNReal.ofReal S * ((t.card : ℝ≥0∞) * ENNReal.ofReal (Cg / R)) ≤
      ENNReal.ofReal (80 * Cg * (t.card + 1)) := by
    rw [← ENNReal.ofReal_natCast t.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hS.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : S * ((t.card : ℝ) * (Cg / R)) = 80 * Cg * t.card := by
      rw [hRdef]; field_simp
    rw [he]
    have : 0 ≤ 80 * Cg := by positivity
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) this
  calc ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall z₀ (3 / 2 * S)) g
      ≤ ENNReal.ofReal S * ((t.card : ℝ≥0∞) * (ENNReal.ofReal (Cg / R) * Msup)) :=
        mul_le_mul' le_rfl hbound
    _ = ENNReal.ofReal S * ((t.card : ℝ≥0∞) * ENNReal.ofReal (Cg / R)) * Msup := by ring
    _ ≤ ENNReal.ofReal (80 * Cg * (t.card + 1)) * Msup := mul_le_mul' hconst le_rfl

end IsotropicDrift.UpdateOverlap

end

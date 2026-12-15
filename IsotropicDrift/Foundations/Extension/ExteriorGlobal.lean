/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorApprox
public import IsotropicDrift.Foundations.Extension.ExteriorObservation
import IsotropicDrift.Foundations.Gluing.RelativeZeroTrace

/-!
# Exterior fills on unbounded domains

Section 4 of an earlier version. The same local estimates apply on each
member of an exhaustion by bounded target patches. The representatives
for the value and gradient agree on all overlaps.
-/

public section

open Set MeasureTheory PDE Metric
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Extension

private theorem eLpNorm_restrict_le_of_exhaustion {d : ℕ} {U : Set (Vec d)}
    {A : ℕ → Set (Vec d)} (hA : Monotone A) (hU : (⋃ k, A k) = U)
    {f : Vec d → ℝ} {q C : ℝ≥0∞} (hq : 0 < q) (hqt : q ≠ ⊤)
    (ha : ∀ k, AEStronglyMeasurable f (volumeOn (A k)))
    (hn : ∀ k, eLpNorm f q (volumeOn (A k)) ≤ C) :
    eLpNorm f q (volumeOn U) ≤ C := by
  have hreal : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
  have hmeas : AEStronglyMeasurable f (volumeOn U) := hU ▸ AEStronglyMeasurable.iUnion ha
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hq.ne' hqt (ha _)] at hn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq.ne' hqt hmeas]
  rw [volumeOn, ← hU, setLIntegral_iUnion_of_directed _ hA.directed_le]
  have hpow : ∀ k, (∫⁻ x in A k, ‖f x‖ₑ ^ q.toReal ∂volume) ≤ C ^ q.toReal := by
    intro k
    have h := ENNReal.rpow_le_rpow (hn k) hreal.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hreal.ne', ENNReal.rpow_one] at h
  have h := ENNReal.rpow_le_rpow (iSup_le hpow) (one_div_nonneg.mpr hreal.le)
  rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hreal.ne', ENNReal.rpow_one] at h
  simpa only [one_div] using h

/-- Exterior Sobolev extension on an open target exhausted by bounded
observation patches. In particular, take U = V = the whole space
for the global E.7 bounds. -/
theorem exists_w1p_exteriorFill_of_exhaustion (n : ℕ) (K : ℝ≥0)
    {θ s p A P : ℝ} (hθ : 0 < θ) (hs : 1 ≤ s) (hp : s < p)
    (hA : 4 / 3 ≤ A) (hP : 0 ≤ P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {E U V : Set (Vec (n + 1))} {η : Vec (n + 1) → ℝ},
        E.Nonempty → IsOpen E → IsOpen U → IsOpen V → U ⊆ V →
        volume (frontier E) = 0 →
        LipschitzWith K η → ContDiff ℝ 1 η →
        (∀ z, η z ∈ Icc (0 : ℝ) 1) →
        EqOn η 1 (euclideanBall 0 2) → EqOn η 0 (euclideanBall 0 3)ᶜ →
        (∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
          (volume (euclideanBall z r ∩ E)).toReal) →
        (∀ k : ℕ, ∃ W : Set (Vec (n + 1)),
          IsOpen W ∧ Bornology.IsBounded (W ∩ E) ∧ HasLocalInwardDirections (W ∩ E) ∧
          W ⊆ V ∧ U ∩ ball 0 (k + 1) ⊆ W ∧
          ∀ x ∈ (U ∩ ball 0 (k + 1)) \ closure E,
            euclideanBall x (3 * A * exteriorDepth E x) ⊆ W) →
        (∀ x ∈ U \ closure E,
          ∀ v : W1pFunction (euclideanBall x (3 * A * exteriorDepth E x) ∩ E)
              (ENNReal.ofReal s), ∃ a : ℝ,
            eLpNorm (fun y => v.toFun y - a) (ENNReal.ofReal s)
              (volumeOn (euclideanBall x (3 * exteriorDepth E x) ∩ E)) ≤
              ENNReal.ofReal (P * exteriorDepth E x) *
                eLpNorm (fun y => vecEuclideanNorm (v.grad y)) (ENNReal.ofReal s)
                  (volumeOn (euclideanBall x (3 * A * exteriorDepth E x) ∩ E))) →
        ∀ u : W1pFunction (V ∩ E) (ENNReal.ofReal p),
          ∃ w : W1pFunction U (ENNReal.ofReal p),
            w.toFun = exteriorFill E η u.toFun ∧ EqOn w.toFun u.toFun (U ∩ E) ∧
            EqOn w.grad u.grad (U ∩ E) ∧
            EqOn w.grad (classicalGradient (exteriorFill E η u.toFun)) (U \ closure E) ∧
            eLpNorm w.toFun (ENNReal.ofReal p) (volumeOn U) ≤
              C * eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn (V ∩ E)) ∧
            eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) (volumeOn U) ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
                (volumeOn (V ∩ E)) := by
  classical
  let d := n + 1
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (hs.trans hp.le)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hA₀ : 0 < A := by linarith
  obtain ⟨C, hC, hT⟩ := exists_w1p_exteriorFill n K hθ hs hp hA hP
  refine ⟨C, hC, ?_⟩
  intro E U V η hne hE hU _ _ hfront hlip hη hbounds hone hzero hdens hpatch hosc u
  let F := exteriorFill E η u.toFun
  let O := U \ closure E
  let G (x : Vec d) := if x ∈ O then classicalGradient F x else u.grad x
  have hGE : EqOn G u.grad (U ∩ E) :=
    fun _ hx => ite_eq_right (fun ho => ho.2 (subset_closure hx.2))
  have hGO : EqOn G (classicalGradient F) O := fun _ hx => ite_eq_left hx
  let T (k : ℕ) : Set (Vec d) := U ∩ ball 0 (k + 1)
  have hTo (k : ℕ) : IsOpen (T k) := hU.inter isOpen_ball
  have hTU (k : ℕ) : T k ⊆ U := inter_subset_left
  have hTm : Monotone T := fun i j hij =>
    inter_subset_inter_right U (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hTc : (⋃ k, T k) = U := by
    simp only [T, ← inter_iUnion, iUnion_ball_nat_succ, inter_univ]
  choose W hWo hWb hWin hWV hTW hR using hpatch
  have hlocal (k : ℕ) :
      ∃ w : W1pFunction (T k) q, w.toFun = F ∧ w.grad =ᵐ[volumeOn (T k)] G ∧
        eLpNorm w.toFun q (volumeOn (T k)) ≤ C * eLpNorm u.toFun q (volumeOn (V ∩ E)) ∧
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) q (volumeOn (T k)) ≤
          C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn (V ∩ E)) := by
    let v := u.restrict ((hWo k).inter hE) (inter_subset_inter_left E (hWV k))
    have hosc' (v' : W1pFunction (W k ∩ E) q) (x : Vec d) (hx : x ∈ T k \ closure E) :=
      exterior_oscillation_of_local_poincare hE hp.le hA₀ hne hx.2 (hR k x hx)
        (hosc x ⟨hTU k hx.1, hx.2⟩) v'
    obtain ⟨w, hwF, _, hwE, hwO, hwL, hwD⟩ :=
      hT hne hE (hTo k) (hWo k) (hTW k) hfront (hWb k) (hWin k) hlip hη
        hbounds hone hzero hdens (hR k) hosc' v
    have hμ : volumeOn (W k ∩ E) ≤ volumeOn (V ∩ E) :=
      Measure.restrict_mono (inter_subset_inter_left _ (hWV k)) le_rfl
    refine ⟨w, hwF, ?_, hwL.trans (mul_le_mul_right (eLpNorm_mono_measure _ hμ) C),
      hwD.trans (mul_le_mul_right (eLpNorm_mono_measure _ hμ) C)⟩
    have hwall : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ frontier E := compl_mem_ae_iff.mpr hfront
    filter_upwards [ae_restrict_of_ae hwall, ae_restrict_mem (hTo k).measurableSet] with x hf hx
    by_cases he : x ∈ E
    · exact (hwE ⟨hx, he⟩).trans (hGE ⟨hTU k hx, he⟩).symm
    · have hc : x ∉ closure E := fun hh => hf (hE.frontier_eq.symm ▸ ⟨hh, he⟩)
      exact (hwO ⟨hx, hc⟩).trans (hGO ⟨hTU k hx, hc⟩).symm
  choose w hwF hwG hwL hwD using hlocal
  have hFm k : AEStronglyMeasurable F (volumeOn (T k)) :=
    (w k).memLp.aestronglyMeasurable.congr (Filter.EventuallyEq.of_eq (hwF k))
  have hGm k i : AEStronglyMeasurable (fun x => G x i) (volumeOn (T k)) :=
    ((w k).gradMemLp i).aestronglyMeasurable.congr ((hwG k).mono fun _ hx => congrArg (· i) hx)
  have hNm k : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volumeOn (T k)) :=
    (w k).gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable.congr
      ((hwG k).mono fun _ hx => congrArg vecEuclideanNorm hx)
  have hFbound : eLpNorm F q (volumeOn U) ≤ C * eLpNorm u.toFun q (volumeOn (V ∩ E)) := by
    apply eLpNorm_restrict_le_of_exhaustion hTm hTc hq₀ ENNReal.ofReal_ne_top hFm
    intro k
    rw [← hwF k]
    exact hwL k
  have hGbound : eLpNorm (fun x => vecEuclideanNorm (G x)) q (volumeOn U) ≤
      C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn (V ∩ E)) := by
    apply eLpNorm_restrict_le_of_exhaustion hTm hTc hq₀ ENNReal.ofReal_ne_top hNm
    intro k
    rw [← eLpNorm_congr_ae ((hwG k).mono fun _ hx => congrArg vecEuclideanNorm hx)]
    exact hwD k
  have hFmem : MemLp F q (volumeOn U) :=
    memLp_iff.mpr (hFbound.trans_lt (ENNReal.mul_lt_top hC u.memLp.eLpNorm_lt_top))
  have hGmem : GradMemLpOn U q G := by
    intro i
    have hn : MemLp (fun x => vecEuclideanNorm (G x)) q (volumeOn U) := memLp_iff.mpr
      (hGbound.trans_lt (ENNReal.mul_lt_top hC u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top))
    apply hn.mono (hTc ▸ AEStronglyMeasurable.iUnion (fun k => hGm k i))
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm (G x) i
  have hweak : HasWeakGradientOn U F G := by
    apply Ch4Infra.hasWeakGradientOn_of_local hU
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hFmem.locallyIntegrable hq))
      (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict ((hGmem i).locallyIntegrable hq))
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hTc.symm ▸ hx)
    exact ⟨T k, hTo k, hk, hTU k, Gluing.hasWeakGradientOn_congr (w k).hasWeakGradient
      (Filter.EventuallyEq.of_eq (hwF k)) (hwG k)⟩
  exact ⟨⟨F, G, hFmem, hGmem, hweak⟩, rfl, fun _ hx => exteriorFill_eq hx.2,
    hGE, hGO, hFbound, hGbound⟩

end IsotropicDrift.Foundations.Extension

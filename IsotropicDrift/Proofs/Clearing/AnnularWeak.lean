/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
import IsotropicDrift.Proofs.Clearing.AnnularCurrent
import IsotropicDrift.Proofs.Clearing.AnnularEmbedding
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.ExteriorDirections
import IsotropicDrift.Proofs.Clearing.MixedBufferedPairing
import IsotropicDrift.Proofs.Clearing.Standing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The annular clearing identity against the full Sobolev test space -/

public section

open PDE MeasureTheory Set IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem clearAplus_isBounded {d : ℕ} (x : Vec d) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (clearAplus x R) := by
  refine Metric.isBounded_ball.subset ((?_ : clearAplus x R ⊆ euclideanBall x (1.62 * R)).trans
    (euclideanBall_subset_supBall (by positivity)))
  intro y hy
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr hy.2

private theorem clearA_subset_clearAplus {d : ℕ} {x : Vec d} {R : ℝ} (hR : 0 < R) :
    clearA x R ⊆ clearAplus x R := by
  intro y hy
  change 1.10 * R < vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) < 1.60 * R at hy
  exact ⟨by linarith only [hR, hy.1], by linarith only [hR, hy.2]⟩

private theorem annular_current_identity {n : ℕ}
    {U E B S : Set (Vec (n + 1))} (hU : IsOpen U) (hE : IsOpen E) (hUb : Bornology.IsBounded U)
    (hin : Extension.HasLocalInwardDirections E) (hB : MeasurableSet B) (hBV : B ⊆ U ∩ E)
    {s t b p C : ℝ} (hsb : s.HolderConjugate b) (htp : t.HolderConjugate p) (hC : 0 ≤ C)
    (hCurrent : ∀ g : Vec (n + 1) → ℝ, Measurable g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      MeanZeroOn B g → ∃ (S : Set (Vec (n + 1))) (G : Vec (n + 1) → Vec (n + 1)),
        IsCompact S ∧ S ⊆ U ∧ B ⊆ S ∧ Function.support G ⊆ S ∩ E ∧
        DeRham.has_divergence G (-(B.indicator g)) ∧ GradMemLpOn univ (ENNReal.ofReal t) G ∧
        (eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal t) volume).toReal ≤
          C * (eLpNormOn B (ENNReal.ofReal s) g).toReal)
    (hS : IsCompact S) (hSU : S ⊆ U) (hBS : B ⊆ S)
    {g : Vec (n + 1) → ℝ} (hg : MemLpOn B (ENNReal.ofReal s) g)
    {G : Vec (n + 1) → Vec (n + 1)} (hG : GradMemLpOn univ (ENNReal.ofReal t) G)
    (hGs : Function.support G ⊆ S ∩ E)
    (hDiv : DeRham.has_divergence G (-(B.indicator g)))
    (v : W1pFunction (U ∩ E) (ENNReal.ofReal p)) :
    (∫ x in U ∩ E, vecDot (G x) (v.grad x)) = ∫ x in B, g x * v x := by
  have hBfin : volume B < ∞ := (measure_mono hBS).trans_lt hS.measure_lt_top
  obtain ⟨D, hD, hEmbed⟩ :=
    exists_clearing_source_embedding hU hE hUb hin hB hBV hBfin hsb htp hC hCurrent
  let f := B.indicator g
  have hfs : Function.support f ⊆ B := support_indicator_subset
  have hfS : tsupport f ⊆ S := closure_minimal (hfs.trans hBS) hS.isClosed
  have hGS : tsupport G ⊆ S := closure_minimal (hGs.trans inter_subset_left) hS.isClosed
  have hzeroG : ∀ᵐ x ∂volume, x ∉ U ∩ E → G x = 0 := ae_of_all _ fun x hx =>
    Function.notMem_support.mp fun hx' => hx ⟨hSU (hGs hx').1, (hGs hx').2⟩
  have hzerof : ∀ᵐ x ∂volume, x ∉ B → f x = 0 :=
    ae_of_all _ fun _ hx => indicator_of_notMem hx _
  have hf : MemLpOn B (ENNReal.ofReal s) f := hg.ae_eq (by
    filter_upwards [ae_restrict_mem hB] with x hx using (indicator_of_mem hx g).symm)
  refine (integral_vecDot_grad_eq_of_ambient_negDiv_mixed_charts hU hE hUb hin htp hsb hD
    hEmbed (hGS.trans hSU) (hfS.trans hSU) (fun i => memLpOn_mono (subset_univ _) (hG i))
    hf hzeroG hzerof hDiv v).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  rw [show f x = g x from indicator_of_mem hx _]

/-- Every supported annular current with the ambient identity gives the
identity in Section 8 against the exact Sobolev test space of the lift. The
mixed-exponent estimate uses the annular current bound on bounded data. -/
theorem exists_clearing_annular_weak_identity {d : ℕ} (hd : 3 ≤ d) :
    ∃ (gMax : ℝ) (vMax : ℝ≥0∞), 0 < gMax ∧ 0 < vMax ∧
      ∀ (κ : KitConstants d) (p : ConstructionParams d), κ.Standing p →
        49 ≤ κ.RStar →
        κ.gStar ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ) →
        κ.gStar ≤ (1000000 * ((d : ℝ) + 1))⁻¹ →
        κ.gStar ≤ gMax → ENNReal.ofReal κ.vStar ≤ vMax →
      ∀ (stage : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p stage Bs →
      ∀ (x : Vec d) (R : ℝ) (k : ℕ), ClearHyp p stage Bs x R k →
      ∀ g, ClearDomain (obstacleSet Bs) x R g →
      ∀ (S : Set (Vec d)) (G : Vec d → Vec d), IsCompact S → S ⊆ clearAplus x R →
        clearA x R \ obstacleSet Bs ⊆ S → Function.support G ⊆ S \ obstacleSet Bs →
        DeRham.has_divergence G (-((clearA x R \ obstacleSet Bs).indicator g)) →
        GradMemLpOn univ (4 * d : ℕ) G →
      ∀ v : W1pFunction (clearAplus x R \ obstacleSet Bs) (conjExp (4 * d)),
        (∫ y in clearAplus x R \ obstacleSet Bs, vecDot (G y) (v.grad y)) =
          ∫ y in clearA x R \ obstacleSet Bs, g y * v y := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, γ, ν, hC, hγ, hν, hCurrent⟩ := exists_clearing_annular_current hd
  refine ⟨γ, ν, hγ, hν, ?_⟩
  intro κ p hStand hRStar hg₁ hg₂ hgMax hvMax stage Bs hBs x R k hClear g hg S G hS hSU hBS hGs hDiv hG
  let E := (obstacleSet Bs)ᶜ
  let U := clearAplus x R
  let B := clearA x R \ obstacleSet Bs
  let t : ℝ := 4 * (n + 1 : ℕ)
  let s : ℝ := 2 * (n + 1 : ℕ)
  have hdR : (3 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hd
  have ht : 1 < t := by dsimp [t]; linarith only [hdR]
  have hs : 1 < s := by dsimp [s]; linarith only [hdR]
  have htE : ENNReal.ofReal t = ((4 * (n + 1) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
    norm_num [t]
  have hsE : ENNReal.ofReal s = ((2 * (n + 1) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
    norm_num [s]
  have hU : IsOpen U := isOpen_eAnnulus _ _ _
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hB : MeasurableSet B := (isOpen_eAnnulus _ _ _).measurableSet.diff isClosed_closure.measurableSet
  have hBV : B ⊆ U ∩ E := inter_subset_inter_left E (clearA_subset_clearAplus hClear.1)
  have hBfin : volume B < ∞ := (measure_mono hBS).trans_lt hS.measure_lt_top
  obtain ⟨hSep, hm, hgp, hgs⟩ := fixed_geometry_bounds_of_standing hStand hRStar hg₁ hg₂
  have hin := clearing_fixed_exterior_inward hd hBs hSep hm hgp hgs
  let L := (C * ENNReal.ofReal (R ^ (3 / 4 : ℝ))).toReal
  have hsolve (a : Vec (n + 1) → ℝ) (ha : Measurable a)
      (hdB : ∃ M : ℝ, ∀ x, |a x| ≤ M) (hmean : MeanZeroOn B a) :
      ∃ (T : Set (Vec (n + 1))) (J : Vec (n + 1) → Vec (n + 1)), IsCompact T ∧ T ⊆ U ∧ B ⊆ T ∧
        Function.support J ⊆ T ∩ E ∧ DeRham.has_divergence J (-(B.indicator a)) ∧
        GradMemLpOn univ (ENNReal.ofReal t) J ∧
        (eLpNorm (fun y => vecEuclideanNorm (J y)) (ENNReal.ofReal t) volume).toReal ≤
          L * (eLpNormOn B (ENNReal.ofReal s) a).toReal := by
    let : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hBfin.ne
    obtain ⟨M, hM⟩ := hdB
    have haLp : MemLpOn B (ENNReal.ofReal s) a := memLp_of_bounded
      (ae_of_all _ fun y => abs_le.mp (hM y)) ha.aestronglyMeasurable _
    have haD : ClearDomain (obstacleSet Bs) x R a := ⟨hsE ▸ haLp, hmean⟩
    obtain ⟨T, J, hT, hTU, hAT, hJs, hJd, hJL, hJBound⟩ :=
      hCurrent κ p hStand hRStar hg₁ hg₂ hgMax hvMax stage Bs hBs x R k hClear a haD
    refine ⟨T, J, hT, hTU, sdiff_subset.trans (subset_closure.trans hAT), hJs, hJd, htE.symm ▸ hJL, ?_⟩
    have hhfin : C * ENNReal.ofReal (R ^ (3 / 4 : ℝ)) *
        eLpNormOn B (ENNReal.ofReal s) a ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top) haLp.eLpNorm_ne_top
    rw [← htE, ← hsE, eLpNorm_indicator_eq_eLpNorm_restrict hB] at hJBound
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hhfin hJBound
  intro v
  exact annular_current_identity hU hE (clearAplus_isBounded x hClear.1) hin hB hBV
    (Real.HolderConjugate.conjExponent hs) (Real.HolderConjugate.conjExponent ht)
    ENNReal.toReal_nonneg hsolve hS hSU hBS (hsE.symm ▸ hg.1) (htE.symm ▸ hG) hGs hDiv v

end IsotropicDrift.Construction

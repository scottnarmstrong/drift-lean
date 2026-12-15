/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateLinear.Closure
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.UpdateLinear.Helpers
import IsotropicDrift.Proofs.UpdateLinear.ProductRule
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient

/-!
# One annular block of the linear correction (Section 11)

For a cutoff `λ` (Lipschitz, support in a compact `Kc ⊆ B`) with weak gradient `dlam`, a trial
`T = θ φ` bounded on `Kc` with gradient `θ Dφ ∈ L^{2d}(Kc)`, a lift `w ∈ L^{4d}` vanishing off `Kc`,
and a coefficient with bounded entries on `Kc`, the three fields
`β = λ (T - c₀)`, `Dβ = (T - c₀) ∇λ + λ ∇T`, `ξ = w - (T - c₀) cᵗ ∇λ`
satisfy the clauses of `PatchData` (`LinPart`), provided `cᵗ Dβ + ξ` is divergence free.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

theorem abs_matTVec_le (c : Mat d) {Mc : ℝ} (hc : ∀ i j, |c i j| ≤ Mc) (v : Vec d) (j : Fin d) :
    |matTVec c v j| ≤ d * Mc * vecEuclideanNorm v := by
  have h : matTVec c v j = ∑ i, c i j * v i := by
    simp only [matTVec, matVecMul, Matrix.transpose_apply]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |c i j * v i| ≤ ∑ _i : Fin d, Mc * vecEuclideanNorm v := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hc i j) (abs_apply_le_vecEuclideanNorm v i) (abs_nonneg _)
          ((abs_nonneg _).trans (hc i j))
    _ = d * Mc * vecEuclideanNorm v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The three fields of one annular block form a `LinPart` (Section 11). -/
theorem linPart_block (hd : 0 < d) {B Kc : Set (Vec d)} (hB : IsOpen B) (hKc : IsCompact Kc)
    (hKcB : Kc ⊆ B) {L : ℝ} (hL : 0 ≤ L) {lam : Vec d → ℝ} (hLip : EucLip L lam)
    (hlamK : tsupport lam ⊆ Kc) {dlam : Vec d → Vec d}
    (hdlam : VecMemLp ⊤ univ dlam) (hdlamw : HasWeakGradientOn univ lam dlam)
    (hdlamL : ∀ᵐ x ∂volume, vecEuclideanNorm (dlam x) ≤ L)
    (hdlam0 : ∀ᵐ x ∂volume, x ∉ Kc → dlam x = 0)
    (θ : ℝ) {φ0 : Vec d → ℝ} {Dφ0 : Vec d → Vec d}
    (hφ0 : MemLp φ0 2 (volume.restrict B)) (hDφ0 : VecMemLp 2 B Dφ0)
    (hwg : HasWeakGradientOn B φ0 Dφ0) (hDφloc : VecMemLp (2 * d : ℕ) Kc Dφ0)
    {A : ℝ} (hφb : ∀ x ∈ Kc, |θ * φ0 x| ≤ A)
    {w : Vec d → Vec d} (hw4 : VecMemLp (4 * d : ℕ) univ w) (hw0 : ∀ᵐ x ∂volume, x ∉ Kc → w x = 0)
    {c : Vec d → Mat d} (hcm : ∀ i j, AEStronglyMeasurable (fun x => c x i j) volume) {Mc : ℝ}
    (hcb : ∀ᵐ x ∂volume, x ∈ Kc → ∀ i j, |c x i j| ≤ Mc) (c0 : ℝ)
    (hdiv : IsDivFreeOn univ (fun x => matTVec (c x)
        ((θ * φ0 x - c0) • dlam x + lam x • (θ • Dφ0 x)) +
      (w x - (θ * φ0 x - c0) • matTVec (c x) (dlam x)))) :
    LinPart Kc c (fun x => lam x * (θ * φ0 x - c0))
      (fun x => (θ * φ0 x - c0) • dlam x + lam x • (θ • Dφ0 x))
      (fun x => w x - (θ * φ0 x - c0) • matTVec (c x) (dlam x)) := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d from by omega)
  have hLc : HasCompactSupport lam := hKc.of_isClosed_subset (isClosed_tsupport _) hlamK
  obtain ⟨M, hM⟩ := (hLip.continuous hL).bounded_above_of_compact_support hLc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlam0 : ∀ x, x ∉ Kc → lam x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hlamK h))
  have hlamK' : tsupport lam ⊆ B := hlamK.trans hKcB
  have hKm : MeasurableSet Kc := hKc.measurableSet
  have hlamm : AEStronglyMeasurable lam volume := (hLip.continuous hL).aestronglyMeasurable
  -- the measurability of the trial on `B`
  have hφm : AEStronglyMeasurable φ0 (volume.restrict B) := hφ0.aestronglyMeasurable
  have hTm : AEStronglyMeasurable (fun x => θ * φ0 x) (volume.restrict B) := hφm.const_mul θ
  have hdlamm (j : Fin d) : AEStronglyMeasurable (fun x => dlam x j) volume := by
    simpa only [Measure.restrict_univ] using (hdlam j).aestronglyMeasurable
  have hdlamj (j : Fin d) : ∀ᵐ x ∂volume, |dlam x j| ≤ L :=
    hdlamL.mono fun x hx => (abs_apply_le_vecEuclideanNorm (dlam x) j).trans hx
  have hA0 : ∀ x, x ∈ Kc → 0 ≤ A := fun x hx => (abs_nonneg _).trans (hφb x hx)
  -- atoms
  have mA1 : MemLp (fun x => lam x * (θ * φ0 x)) (2 * d : ℕ) volume := by
    refine memLp_of_bound_zero_off hKc _ (C := M * |A|) ?_ (Eventually.of_forall fun x hx => by
      rw [hlam0 x hx, zero_mul]) (Eventually.of_forall fun x => ?_)
    · exact aestronglyMeasurable_of_zero_off hKm hKcB
        ((hlamm.mono_measure Measure.restrict_le_self).mul hTm)
        (Eventually.of_forall fun x hx => by rw [hlam0 x hx, zero_mul])
    · by_cases hx : x ∈ Kc
      · rw [norm_mul, Real.norm_eq_abs (θ * φ0 x)]
        exact mul_le_mul (hM x) ((hφb x hx).trans (le_abs_self A)) (abs_nonneg _) hM0
      · rw [hlam0 x hx, zero_mul, norm_zero]
        exact mul_nonneg hM0 (abs_nonneg _)
  have mA4 : MemLp lam (2 * d : ℕ) volume :=
    memLp_of_bound_zero_off hKc _ hlamm (Eventually.of_forall hlam0) (Eventually.of_forall hM)
  have mA2 (j : Fin d) : MemLp (fun x => lam x * (θ * Dφ0 x j)) (2 * d : ℕ) volume := by
    refine memLp_of_dom_zero_off hKc (hDφloc j) (C := M * |θ|) ?_
      (Eventually.of_forall fun x hx => by rw [hlam0 x hx, zero_mul])
      (Eventually.of_forall fun x => ?_)
    · exact aestronglyMeasurable_of_zero_off hKm hKcB
        ((hlamm.mono_measure Measure.restrict_le_self).mul
          (((hDφ0 j).aestronglyMeasurable).const_mul θ))
        (Eventually.of_forall fun x hx => by rw [hlam0 x hx, zero_mul])
    · rw [norm_mul, norm_mul, Real.norm_eq_abs θ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM x) (by positivity)
  have mA5 (j : Fin d) : MemLp (fun x => dlam x j) (2 * d : ℕ) volume :=
    memLp_of_bound_zero_off hKc _ (hdlamm j)
      (hdlam0.mono fun x hx hxK => by rw [hx hxK]; rfl) (C := L)
      ((hdlamj j).mono fun x hx => by rwa [Real.norm_eq_abs])
  have mA3 (j : Fin d) : MemLp (fun x => (θ * φ0 x) * dlam x j) (2 * d : ℕ) volume := by
    refine memLp_of_bound_zero_off hKc _ (C := |A| * L) ?_
      (hdlam0.mono fun x hx hxK => by rw [hx hxK]; simp only [Pi.zero_apply, mul_zero])
      ((hdlam0.and (hdlamj j)).mono fun x hx => ?_)
    · refine aestronglyMeasurable_of_zero_off hKm hKcB (hTm.mul
        ((hdlamm j).mono_measure Measure.restrict_le_self))
        (hdlam0.mono fun x hx hxK => by rw [hx hxK]; simp only [Pi.zero_apply, mul_zero])
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hxK : x ∈ Kc
      · exact mul_le_mul ((hφb x hxK).trans (le_abs_self A)) hx.2 (abs_nonneg _) (abs_nonneg _)
      · rw [hx.1 hxK]
        simp only [Pi.zero_apply, abs_zero, mul_zero]
        exact mul_nonneg (abs_nonneg _) hL
  -- the lift and the coefficient terms
  have hw4' (j : Fin d) : MemLp (fun x => w x j) (4 * d : ℕ) (volume.restrict Kc) := by
    have := (hw4 j).mono_measure (μ := volume.restrict univ) (Measure.restrict_mono (subset_univ Kc) le_rfl)
    simpa only [Measure.restrict_univ] using this
  have mW (j : Fin d) : MemLp (fun x => w x j) (2 * d : ℕ) volume := by
    have : IsFiniteMeasure (volume.restrict Kc) := ⟨by simpa using hKc.measure_lt_top⟩
    have h2 : MemLp (fun x => w x j) (2 * d : ℕ) (volume.restrict Kc) :=
      (hw4' j).mono_exponent (by exact_mod_cast (show 2 * d ≤ 4 * d from by omega))
    refine memLp_of_dom_zero_off hKc h2 (C := 1) ?_
      (hw0.mono fun x hx hxK => by rw [hx hxK]; rfl) (Eventually.of_forall fun x => by rw [one_mul])
    simpa only [Measure.restrict_univ] using (hw4 j).aestronglyMeasurable
  have hcentry (i j : Fin d) : AEStronglyMeasurable (fun x => c x i j) volume := hcm i j
  have hctd (j : Fin d) : AEStronglyMeasurable (fun x => matTVec (c x) (dlam x) j) volume := by
    have : (fun x => matTVec (c x) (dlam x) j) = fun x => ∑ i, c x i j * dlam x i := by
      funext x
      simp only [matTVec, matVecMul, Matrix.transpose_apply]
    rw [this]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hcentry i j).mul (hdlamm i)
  have hctb (j : Fin d) : ∀ᵐ x ∂volume, x ∉ Kc → matTVec (c x) (dlam x) j = 0 :=
    hdlam0.mono fun x hx hxK => by rw [hx hxK, matTVec_zero]; rfl
  have mA8 (j : Fin d) : MemLp (fun x => matTVec (c x) (dlam x) j) (2 * d : ℕ) volume := by
    refine memLp_of_bound_zero_off hKc _ (C := d * |Mc| * L) (hctd j) (hctb j)
      ((hcb.and (hdlamL.and (hdlam0))).mono fun x hx => ?_)
    by_cases hxK : x ∈ Kc
    · rw [Real.norm_eq_abs]
      refine (abs_matTVec_le (c x) (fun i j => (hx.1 hxK i j).trans (le_abs_self Mc)) (dlam x) j).trans ?_
      exact mul_le_mul_of_nonneg_left hx.2.1 (by positivity)
    · rw [hx.2.2 hxK, matTVec_zero]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  have mA7 (j : Fin d) : MemLp (fun x => (θ * φ0 x) * matTVec (c x) (dlam x) j) (2 * d : ℕ) volume := by
    refine memLp_of_bound_zero_off hKc _ (C := |A| * (d * |Mc| * L)) ?_
      ((hctb j).mono fun x hx hxK => by rw [hx hxK, mul_zero])
      ((hcb.and (hdlamL.and hdlam0)).mono fun x hx => ?_)
    · exact aestronglyMeasurable_of_zero_off hKm hKcB (hTm.mul
        ((hctd j).mono_measure Measure.restrict_le_self))
        ((hctb j).mono fun x hx hxK => by rw [hx hxK, mul_zero])
    · rw [norm_mul, Real.norm_eq_abs]
      by_cases hxK : x ∈ Kc
      · refine mul_le_mul ((hφb x hxK).trans (le_abs_self A)) ?_ (norm_nonneg _) (abs_nonneg _)
        rw [Real.norm_eq_abs]
        refine (abs_matTVec_le (c x) (fun i j => (hx.1 hxK i j).trans (le_abs_self Mc)) (dlam x) j).trans ?_
        exact mul_le_mul_of_nonneg_left hx.2.1 (by positivity)
      · rw [hx.2.2 hxK, matTVec_zero]
        simp only [Pi.zero_apply, norm_zero, mul_zero]
        positivity
  have hβeq : (fun x => lam x * (θ * φ0 x - c0)) = fun x => lam x * (θ * φ0 x) - c0 * lam x := by
    funext x; ring
  have hDeq (j : Fin d) : (fun x => ((θ * φ0 x - c0) • dlam x + lam x • (θ • Dφ0 x)) j) =
      fun x => (θ * φ0 x) * dlam x j - c0 * dlam x j + lam x * (θ * Dφ0 x j) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hξeq (j : Fin d) : (fun x => (w x - (θ * φ0 x - c0) • matTVec (c x) (dlam x)) j) =
      fun x => w x j - ((θ * φ0 x) * matTVec (c x) (dlam x) j - c0 * matTVec (c x) (dlam x) j) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvec (F : Vec d → Vec d) (hF : ∀ j, MemLp (fun x => F x j) (2 * d : ℕ) volume) :
      VecMemLp (2 * d : ℕ) univ F := fun j => by
    rw [Measure.restrict_univ]; exact hF j
  unfold LinPart
  refine ⟨?_, ?_, ?_, ?_, ?_, hdiv⟩
  · rw [hβeq]; exact mA1.sub (mA4.const_mul c0)
  · let u : H1Function B :=
      { toFun := fun x => θ * φ0 x
        grad := fun x => θ • Dφ0 x
        memL2 := hφ0.const_mul θ
        gradMemL2 := fun j => by
          simpa only [Pi.smul_apply, smul_eq_mul] using (hDφ0 j).const_mul θ
        hasWeakGradient := HasWeakGradientOn.smul_on θ hwg }
    have hprod := hasWeakGradient_mul_lip_univ hB u hLip hL hLc hlamK'
    have hdeq : ∀ᵐ x ∂volume, dlam x = classicalGradient lam x :=
      weak_gradient_ae_eq_fderiv_of_eucLip hL hLip hdlam hdlamw
    have hprod' : HasWeakGradientOn univ (fun x => lam x * (θ * φ0 x))
        (fun x => lam x • (θ • Dφ0 x) + (θ * φ0 x) • dlam x) :=
      HasWeakGradientOn.congr_ae_univ hprod (Eventually.of_forall fun x => rfl)
        (hdeq.mono fun x hx => by
          change lam x • (θ • Dφ0 x) + (θ * φ0 x) • classicalGradient lam x =
            lam x • (θ • Dφ0 x) + (θ * φ0 x) • dlam x
          rw [hx])
    have hs2 := HasWeakGradientOn.smul_univ (-c0) hdlamw
    have hsum := HasWeakGradientOn.add_univ hprod' hs2 (mA1.locallyIntegrable hp)
      ((mA4.const_mul (-c0)).locallyIntegrable hp)
      (fun i => by
        have := ((mA2 i).add (mA3 i)).locallyIntegrable hp
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (show LocallyIntegrable (fun x => lam x * (θ * Dφ0 x i) + θ * φ0 x * dlam x i) volume from this))
      (fun i => by
        have := ((mA5 i).const_mul (-c0)).locallyIntegrable hp
        simpa only [Pi.smul_apply, smul_eq_mul] using this)
    refine HasWeakGradientOn.congr_ae_univ hsum (Eventually.of_forall fun x => by ring)
      (Eventually.of_forall fun x => ?_)
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine hvec _ fun j => ?_
    rw [hDeq j]; exact ((mA3 j).sub ((mA5 j).const_mul c0)).add (mA2 j)
  · refine hvec _ fun j => ?_
    rw [hξeq j]; exact (mW j).sub ((mA7 j).sub ((mA8 j).const_mul c0))
  · filter_upwards [hw0, hdlam0] with x hw hd hxK
    refine ⟨?_, ?_, ?_⟩
    · simp only [hlam0 x hxK, zero_mul]
    · simp only [hlam0 x hxK, hd hxK, smul_zero, zero_smul, add_zero]
    · simp only [hw hxK, hd hxK, matTVec_zero, smul_zero, sub_zero]

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Proofs.UpdateCompetitor.Cutoff
import PDEFoundation.Geometry.ConvexDomain

/-!
# The bound of `ℛ₀` off `Σ_H` (Section 11)

Freezing `F` at scale `H` on cells and `b_i` on annuli: with `M = C_F S^{1-d}`, `A = 2^d C_π`,
`c = (2√d)^{1/2}` and `b ≥ b_i`,
`|ℛ₀| ≤ (A c + 16 (2 + 2d + A c)) M ((H/S)^{1/2} + (b/S)^{1/2})`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- **The better bound off `Σ_H`** (Section 11) at a point: `|y - z₀| ≤ 6S - 6H`. -/
theorem cmp_remainder_bound_off {p : ConstructionParams d} {st : State d} {H S : ℝ}
    (G : CmpRootGeometry p st H) {z0 : Vec d} {I : Finset (Label d)}
    (hI : ∀ i ∈ I, i ∈ oldRoots p st) (hH : 0 < H) (hHS : 1000 * H ≤ S)
    {F V : Vec d → Vec d} {g Φ : Vec d → ℝ} {CF M : ℝ} (hCF : 0 ≤ CF)
    (hM : M = CF * S ^ (1 - (d : ℝ)))
    (hΦdef : Φ = fun x => cmpEta H S z0 x * g x) (hΦB : CmpBLip univ Φ)
    (hΦc : Continuous Φ)
    (hgd : ∀ x ∈ eBall z0 (6 * S),
      DifferentiableAt ℝ g x ∧ ∀ v, fderiv ℝ g x v = vecDot (F x - V x) v)
    (hFh : ∀ x ∈ eBall z0 (6 * S), ∀ x' ∈ eBall z0 (6 * S),
      vecEuclideanNorm (F x - F x') ≤
        CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (x - x')))
    (hVl : ∀ x x', vecEuclideanNorm (V x - V x') ≤
      d * (CF * S ^ (-(d : ℝ))) * vecEuclideanNorm (x - x'))
    {y : Vec d} (hy : vecEuclideanNorm (y - z0) ≤ 6 * S - 6 * H)
    {P : Vec d} {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hP : vecEuclideanNorm (F y - P) ≤ A * c * M * Real.sqrt (H / S))
    {gΦ : Vec d} (hgΦ : gΦ = cmpEta H S z0 y • (F y - V y) +
      g y • classicalGradient (cmpEta H S z0) y)
    {D : Label d → Vec d}
    (hDn : ∀ i ∈ I, vecEuclideanNorm (D i) ≤ 5 / i.radius)
    (hDs : ∀ i ∈ I, D i ≠ 0 → y ∈ clearA i.center i.radius)
    (hDu : ∀ i ∈ I, ∀ j ∈ I, D i ≠ 0 → D j ≠ 0 → i = j)
    {b : ℝ} (hb : ∀ i ∈ oldRoots p st, i.radius ≤ b) :
    vecEuclideanNorm (cmpR I (piAnn p st y) (Φ y) (F y) (V y) P gΦ
        (fun i => cmpAnnMean p st i Φ) (fun i => V i.center)
        (fun i => y - cmpAnnBar p st i) D) ≤
      (A * c + 16 * (2 + 2 * d + A * c)) * M *
        (Real.sqrt (H / S) + Real.sqrt (b / S)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : 0 < S := by linarith only [hH, hHS]
  have hM0 : 0 ≤ M := hM ▸ mul_nonneg hCF (Real.rpow_nonneg hS.le _)
  have hPi := G.pi_mem y
  set σ := Real.sqrt (H / S) with hσ
  set β := Real.sqrt (b / S) with hβ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have h1 : vecEuclideanNorm (-((1 - piAnn p st y) • (F y - P))) ≤ A * c * M * σ := by
    rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul,
      abs_of_nonneg (sub_nonneg.mpr hPi.2)]
    exact (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _)
      (sub_le_self _ hPi.1)).trans hP
  have h2 : piAnn p st y • (gΦ - (F y - V y)) = 0 := by
    have hη : cmpEta H S z0 y = 1 := cmpEta_eq_one hH (by linarith only [hy, hH])
    have h0 : classicalGradient (cmpEta H S z0) y = 0 := by
      funext j
      change fderiv ℝ (cmpEta H S z0) y (basisVec j) = 0
      have : fderiv ℝ (cmpEta H S z0) y = 0 := by
        by_contra h
        have := (cmpEta_transition hH h).1
        linarith only [this, hy, hH]
      rw [this, zero_apply]
    rw [hgΦ, hη, h0, one_smul, smul_zero, add_zero, sub_self, smul_zero]
  have h3 : vecEuclideanNorm (∑ i ∈ I, (Φ y - cmpAnnMean p st i Φ +
        vecDot (V i.center - P) (y - cmpAnnBar p st i)) • D i) ≤
      16 * (2 + 2 * d + A * c) * M * (σ + β) := by
    have hrhs : 0 ≤ 16 * (2 + 2 * (d : ℝ) + A * c) * M * (σ + β) :=
      mul_nonneg (mul_nonneg (by positivity) hM0) (add_nonneg hσ0 hβ0)
    by_cases hex : ∃ i ∈ I, D i ≠ 0
    swap
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi => by rw [hex i hi, smul_zero],
        (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      exact hrhs
    obtain ⟨i, hi, hDi⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by
      have h0 : D j = 0 := by
        by_contra h
        exact hne (hDu j hj i hi h hDi)
      rw [h0, smul_zero]]
    have hr := (G.radius i (hI i hi))
    have hyA := hDs i hi hDi
    have hy16 : vecEuclideanNorm (y - i.center) < 1.60 * i.radius := hyA.2
    set E := clearA i.center i.radius ∩ Vext p st.labels with hE
    have hEsub : ∀ x ∈ E, vecEuclideanNorm (x - i.center) < 1.60 * i.radius :=
      fun x hx => hx.1.2
    have hEb : Bornology.IsBounded E := by
      refine Metric.isBounded_closedBall.subset
        (t := Metric.closedBall i.center (1.60 * i.radius)) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans (hEsub x hx).le
    have hEt : volume E ≠ ⊤ := hEb.measure_lt_top.ne
    have hE0 : volume E ≠ 0 := (G.volume_pos i (hI i hi)).ne'
    have hfin : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEt
    have hΦint : IntegrableOn Φ E := by
      obtain ⟨N, -, hN⟩ := hΦB.bound
      refine Integrable.of_bound hΦc.aestronglyMeasurable N
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hN x (mem_univ _)
    have hxint (j : Fin d) : IntegrableOn (fun x : Vec d => x j) E := by
      obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hEb
      refine Integrable.of_bound (continuous_apply j).aestronglyMeasurable N ?_
      have hEm : MeasurableSet E := by
        refine MeasurableSet.inter ?_ isClosed_closure.isOpen_compl.measurableSet
        have hc' : Continuous fun x : Vec d => vecEuclideanNorm (x - i.center) :=
          continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
        exact ((isOpen_lt continuous_const hc').inter
          (isOpen_lt hc' continuous_const)).measurableSet
      filter_upwards [ae_restrict_mem hEm] with x hx
      exact (norm_le_pi_norm x j).trans (hN x hx)
    set Y : ℝ := (2 + 2 * d + A * c) * M * (σ + β) with hY
    have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (by positivity) hM0) (add_nonneg hσ0 hβ0)
    have hbr : |Φ y - cmpAnnMean p st i Φ +
        vecDot (V i.center - P) (y - cmpAnnBar p st i)| ≤ 3.2 * i.radius * Y := by
      refine cmp_abs_bracket_le hE0 hEt hΦint hxint _ y (Φ y) fun x hx => ?_
      set B := eBall i.center (1.62 * i.radius) with hB
      have hyB : y ∈ B := hy16.trans (mul_lt_mul_of_pos_right (by norm_num) hr.1)
      have hxB : x ∈ B :=
        (hEsub x hx).trans (mul_lt_mul_of_pos_right (by norm_num) hr.1)
      have hyx : vecEuclideanNorm (y - x) ≤ 3.2 * i.radius := by
        have h := vecEuclideanNorm_add_le (y - i.center) (i.center - x)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center x] at h
        linarith only [h, hy16, hEsub x hx]
      have hBin : ∀ w ∈ B, vecEuclideanNorm (w - z0) < 6 * S - 4 * H := by
        intro w hw
        have hw' : vecEuclideanNorm (w - i.center) < 1.62 * i.radius := hw
        have h1 := vecEuclideanNorm_add_le (w - i.center) (i.center - y)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center y] at h1
        have h2 := vecEuclideanNorm_add_le (w - y) (y - z0)
        rw [sub_add_sub_cancel] at h2
        linarith only [h1, h2, hw', hy16, hy, hr.2, hH]
      have hBU : B ⊆ eBall z0 (6 * S) := fun w hw =>
        (hBin w hw).trans (by linarith only [hH])
      have hΦg : ∀ w ∈ B, Φ w = g w := by
        intro w hw
        simp only [hΦdef, cmpEta_eq_one hH (hBin w hw).le, one_mul]
      have hconv : Convex ℝ B := by
        have h : B = euclideanBall i.center (1.62 * i.radius) := by
          ext w
          exact (mem_euclideanBall_iff_vecEuclideanNorm_lt
            (mul_pos (by norm_num) hr.1)).symm
        rw [h]
        exact (isOpenBoundedConvexDomain_euclideanBall _
          (mul_pos (by norm_num) hr.1)).convex
      -- the mean value theorem along `[x, y]`
      have hline (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          x + s • (y - x) ∈ B := hconv.add_smul_sub_mem hxB hyB hs
      have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          HasDerivAt (fun s : ℝ => g (x + s • (y - x)))
            (fderiv ℝ g (x + s • (y - x)) (y - x)) s := by
        have hγ : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := by
          simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
        exact (hgd _ (hBU (hline s hs))).1.hasFDerivAt.comp_hasDerivAt s hγ
      obtain ⟨s, hs, hmv⟩ := exists_hasDerivAt_eq_slope
        (fun s : ℝ => g (x + s • (y - x)))
        (fun s => fderiv ℝ g (x + s • (y - x)) (y - x)) zero_lt_one
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => hder s (Ioo_subset_Icc_self hs))
      simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at hmv
      set ξ := x + s • (y - x) with hξ
      have hξB : ξ ∈ B := hline s (Ioo_subset_Icc_self hs)
      have hsum : Φ y - Φ x + vecDot (V i.center - P) (y - x) =
          vecDot ((F ξ - F y) + (F y - P) - (V ξ - V i.center)) (y - x) := by
        rw [hΦg y hyB, hΦg x hxB, ← hmv, (hgd ξ (hBU hξB)).2]
        unfold vecDot
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have hξ' : vecEuclideanNorm (ξ - i.center) < 1.62 * i.radius := hξB
      have hξy : vecEuclideanNorm (ξ - y) ≤ 4 * i.radius := by
        have h := vecEuclideanNorm_add_le (ξ - i.center) (i.center - y)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center y] at h
        linarith only [h, hξ', hy16, hr.1]
      have hbS : i.radius / S ≤ 1 := by
        rw [div_le_one hS]
        linarith only [hr.2, hHS, hH]
      have hbb : Real.sqrt (i.radius / S) ≤ β :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hb i (hI i hi)) hS.le)
      have hbb' : i.radius / S ≤ Real.sqrt (i.radius / S) := by
        have h0 : 0 ≤ i.radius / S := div_nonneg hr.1.le hS.le
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_of_le_one_left h0 hbS
      have ha : vecEuclideanNorm (F ξ - F y) ≤ 2 * M * β := by
        refine (hFh ξ (hBU hξB) y (hBU hyB)).trans ?_
        have hsq : Real.sqrt (vecEuclideanNorm (ξ - y)) ≤ 2 * Real.sqrt i.radius := by
          refine (Real.sqrt_le_sqrt hξy).trans_eq ?_
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have hpow : S ^ (1 / 2 - (d : ℝ)) * Real.sqrt i.radius =
            S ^ (1 - (d : ℝ)) * Real.sqrt (i.radius / S) := by
          rw [Real.sqrt_div hr.1.le, Real.sqrt_eq_rpow S,
            show 1 / 2 - (d : ℝ) = (1 - d) - 1 / 2 by ring, Real.rpow_sub hS]
          ring
        calc CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (ξ - y))
            ≤ CF * S ^ (1 / 2 - (d : ℝ)) * (2 * Real.sqrt i.radius) :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg hCF (Real.rpow_nonneg hS.le _))
          _ = 2 * CF * (S ^ (1 / 2 - (d : ℝ)) * Real.sqrt i.radius) := by ring
          _ = 2 * M * Real.sqrt (i.radius / S) := by
              rw [hpow, hM]
              ring
          _ ≤ 2 * M * β := mul_le_mul_of_nonneg_left hbb (mul_nonneg (by norm_num) hM0)
      have hc' : vecEuclideanNorm (V ξ - V i.center) ≤ 2 * d * M * β := by
        refine (hVl ξ i.center).trans ?_
        have hpow : S ^ (-(d : ℝ)) * i.radius = S ^ (1 - (d : ℝ)) * (i.radius / S) := by
          rw [show -(d : ℝ) = (1 - d) - 1 by ring, Real.rpow_sub hS, Real.rpow_one]
          ring
        calc (d : ℝ) * (CF * S ^ (-(d : ℝ))) * vecEuclideanNorm (ξ - i.center)
            ≤ (d : ℝ) * (CF * S ^ (-(d : ℝ))) * (2 * i.radius) :=
              mul_le_mul_of_nonneg_left (by linarith only [hξ', hr.1])
                (mul_nonneg hd0 (mul_nonneg hCF (Real.rpow_nonneg hS.le _)))
          _ = 2 * d * CF * (S ^ (-(d : ℝ)) * i.radius) := by ring
          _ = 2 * d * M * (i.radius / S) := by
              rw [hpow, hM]
              ring
          _ ≤ 2 * d * M * β := mul_le_mul_of_nonneg_left (hbb'.trans hbb)
              (mul_nonneg (by positivity) hM0)
      have hvec : vecEuclideanNorm ((F ξ - F y) + (F y - P) - (V ξ - V i.center)) ≤ Y := by
        have h1 := vecEuclideanNorm_add_le ((F ξ - F y) + (F y - P))
          (-(V ξ - V i.center))
        rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h1
        have h2 := vecEuclideanNorm_add_le (F ξ - F y) (F y - P)
        have h3 : 2 * M * β + A * c * M * σ + 2 * d * M * β ≤ Y := by
          have e1 : 0 ≤ (2 + 2 * (d : ℝ)) * M * σ :=
            mul_nonneg (mul_nonneg (by positivity) hM0) hσ0
          have e2 : 0 ≤ A * c * M * β :=
            mul_nonneg (mul_nonneg (mul_nonneg hA hc) hM0) hβ0
          have e3 : Y = (2 * M * β + A * c * M * σ + 2 * d * M * β) +
              ((2 + 2 * (d : ℝ)) * M * σ + A * c * M * β) := by
            rw [hY]
            ring
          linarith only [e1, e2, e3]
        linarith only [h1, h2, h3, ha, hc', hP]
      rw [hsum]
      refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
      rw [mul_comm (3.2 * i.radius)]
      exact mul_le_mul hvec hyx (vecEuclideanNorm_nonneg _) hY0
    rw [vecEuclideanNorm_smul]
    refine (mul_le_mul hbr (hDn i hi) (vecEuclideanNorm_nonneg _)
      (mul_nonneg (by linarith only [hr.1]) hY0)).trans_eq ?_
    have := hr.1
    rw [hY]
    field_simp
    ring
  unfold cmpR
  rw [h2, add_zero, sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg (∑ i ∈ I, _ • D i)]
  have hlast : A * c * M * σ ≤ A * c * M * (σ + β) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hβ0)
      (mul_nonneg (mul_nonneg hA hc) hM0)
  have he : (A * c + 16 * (2 + 2 * d + A * c)) * M * (σ + β) =
      A * c * M * (σ + β) + 16 * (2 + 2 * d + A * c) * M * (σ + β) := by ring
  linarith only [h1, h3, hlast, he]

end IsotropicDrift.UpdateCompetitor

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Proofs.UpdateCompetitor.Cutoff
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Geometry.ConvexDomain

/-!
# The bound of `ℛ₀` at every point (Section 11), and the cell slopes

At a point `y ∈ U`, with `M = C_F S^{1-d}` the size of `F` and `A = 2^d C_π`,
`|ℛ₀| ≤ ((1 + A) + 5(1+4d) + 16 (5(1+4d) + 4d + A)) M`.  The slopes `p_W` stay within any ball
containing the values of `F` on `3W/2` (`cmp_slope_near`).  The bound off `Σ_H` is in
`BoundsOff.lean`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- A field with a Hölder-`1/2` bound is continuous. -/
theorem cmp_continuousOn_of_sqrt {U : Set (Vec d)} {F : Vec d → Vec d} {L : ℝ}
    (h : ∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (F y - F y') ≤
      L * Real.sqrt (vecEuclideanNorm (y - y'))) : ContinuousOn F U := by
  intro y hy
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ y' in nhdsWithin y U, ‖F y' - F y‖ ≤
      L * Real.sqrt (vecEuclideanNorm (y' - y)) := by
    filter_upwards [self_mem_nhdsWithin] with y' hy'
    exact (norm_le_vecEuclideanNorm _).trans (h y' hy' y hy)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have hc : Continuous fun y' : Vec d => L * Real.sqrt (vecEuclideanNorm (y' - y)) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)))
  have h0 := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := U))
  rwa [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl, Real.sqrt_zero, mul_zero] at h0

private theorem cmp_cube_facts {c : Vec d} {L : ℝ} (hL : 0 < L) :
    volume (cube c L) ≠ 0 ∧ volume (cube c L) ≠ ⊤ ∧ MeasurableSet (cube c L) := by
  have ho : IsOpen (cube c L) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hb : Bornology.IsBounded (cube c L) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  refine ⟨(ho.measure_pos volume ⟨c, cmp_mem_cube.mpr fun i => ?_⟩).ne',
    hb.measure_lt_top.ne, ho.measurableSet⟩
  rw [sub_self, abs_zero]
  linarith only [hL]

/-- A field continuous and bounded on `U` has its average over a cube `Q ⊆ U` within `M` of `a`
whenever its values on `Q` are. -/
theorem cmp_slope_near {U : Set (Vec d)} {F : Vec d → Vec d} (hF : ContinuousOn F U) {B : ℝ}
    (hB : ∀ y ∈ U, vecEuclideanNorm (F y) ≤ B) {H : ℝ} (hH : 0 < H) {xW : Vec d}
    (hQ : cube xW (1.5 * H) ⊆ U) {a : Vec d} {M : ℝ}
    (hM : ∀ x ∈ cube xW (1.5 * H), vecEuclideanNorm (F x - a) ≤ M) :
    vecEuclideanNorm (cmpSlope H F xW - a) ≤ M := by
  obtain ⟨h0, ht, hm⟩ := cmp_cube_facts (c := xW) (show 0 < 1.5 * H by linarith only [hH])
  have hfin : IsFiniteMeasure (volume.restrict (cube xW (1.5 * H))) :=
    isFiniteMeasure_restrict.mpr ht
  have hint : IntegrableOn F (cube xW (1.5 * H)) := by
    refine Integrable.of_bound ((hF.mono hQ).aestronglyMeasurable hm) B ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    exact (norm_le_vecEuclideanNorm _).trans (hB y (hQ hy))
  exact cmp_norm_average_sub_le h0 ht hint hM

/-- **The bound of `ℛ₀` everywhere** (Section 11), at a point where the gradients `D i = ∇λ_i(y)`
satisfy `|D i| ≤ 5/b_i`, vanish off `A_i`, and at most one of them is nonzero. -/
theorem cmp_remainder_bound {p : ConstructionParams d} {st : State d} {H S : ℝ}
    (G : CmpRootGeometry p st H) {z0 : Vec d} {I : Finset (Label d)}
    (hI : ∀ i ∈ I, i ∈ oldRoots p st) (hd : 0 < d) (hH : 0 < H) (hS : 0 < S)
    {F V : Vec d → Vec d} {g Φ : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : EucLip ((1 + 4 * d) * M) g) (hg0 : ∀ y ∉ eBall z0 (6 * S), g y = 0)
    (hΦ : EucLip (5 * ((1 + 4 * d) * M)) Φ) (hΦB : CmpBLip univ Φ)
    {y : Vec d} (hFy : vecEuclideanNorm (F y) ≤ M)
    (hVb : ∀ x, vecEuclideanNorm (V x) ≤ 4 * d * M)
    {P : Vec d} {A : ℝ} (hA : 0 ≤ A) (hP : vecEuclideanNorm P ≤ A * M)
    {gΦ : Vec d} (hgΦ : gΦ = cmpEta H S z0 y • (F y - V y) +
      g y • classicalGradient (cmpEta H S z0) y)
    (hGy : vecEuclideanNorm (F y - V y) ≤ (1 + 4 * d) * M)
    {D : Label d → Vec d}
    (hDn : ∀ i ∈ I, vecEuclideanNorm (D i) ≤ 5 / i.radius)
    (hDs : ∀ i ∈ I, D i ≠ 0 → y ∈ clearA i.center i.radius)
    (hDu : ∀ i ∈ I, ∀ j ∈ I, D i ≠ 0 → D j ≠ 0 → i = j) :
    vecEuclideanNorm (cmpR I (piAnn p st y) (Φ y) (F y) (V y) P gΦ
        (fun i => cmpAnnMean p st i Φ) (fun i => V i.center)
        (fun i => y - cmpAnnBar p st i) D) ≤
      ((1 + A) + 5 * (1 + 4 * d) + 16 * (5 * (1 + 4 * d) + 4 * d + A)) * M := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set K : ℝ := (1 + 4 * d) * M with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) hM
  have hPi := G.pi_mem y
  -- the first term
  have h1 : vecEuclideanNorm (-((1 - piAnn p st y) • (F y - P))) ≤ (1 + A) * M := by
    rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul,
      abs_of_nonneg (sub_nonneg.mpr hPi.2)]
    refine (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _)
      (sub_le_self _ hPi.1)).trans ?_
    have h := vecEuclideanNorm_add_le (F y) (-P)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
    linarith only [h, hFy, hP]
  -- the second term
  have h2 : vecEuclideanNorm (piAnn p st y • (gΦ - (F y - V y))) ≤
      5 * (1 + 4 * d) * M := by
    rw [vecEuclideanNorm_smul, abs_of_nonneg hPi.1]
    refine (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) hPi.2).trans ?_
    have he : gΦ - (F y - V y) = (cmpEta H S z0 y - 1) • (F y - V y) +
        g y • classicalGradient (cmpEta H S z0) y := by
      rw [hgΦ, sub_smul, one_smul]
      abel
    rw [he]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    have hη := cmpEta_mem_Icc H S z0 y
    have ha : vecEuclideanNorm ((cmpEta H S z0 y - 1) • (F y - V y)) ≤ K := by
      rw [vecEuclideanNorm_smul]
      refine (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ?_).trans hGy
      exact abs_le.mpr ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
    have hb : vecEuclideanNorm (g y • classicalGradient (cmpEta H S z0) y) ≤ 4 * K := by
      by_cases h0 : classicalGradient (cmpEta H S z0) y = 0
      · rw [h0, smul_zero, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
        linarith only [hK0]
      have hfd : fderiv ℝ (cmpEta H S z0) y ≠ 0 := by
        intro h
        refine h0 (funext fun j => ?_)
        change fderiv ℝ (cmpEta H S z0) y (basisVec j) = 0
        rw [h, zero_apply]
      have hgy := cmp_abs_le_near_boundary hd hg hK0 hg0 hH hS.le
        (cmpEta_transition hH hfd).1.le
      have hdiff : DifferentiableAt ℝ (cmpEta H S z0) y := by
        by_contra h
        exact hfd (fderiv_zero_of_not_differentiableAt h)
      have hgrad := (cmpEta_eucLip hH S z0).vecEuclideanNorm_classicalGradient_le
        (inv_nonneg.mpr hH.le) hdiff
      rw [vecEuclideanNorm_smul]
      refine (mul_le_mul hgy hgrad (vecEuclideanNorm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hK0) hH.le)).trans_eq ?_
      field_simp
    have : K + 4 * K = 5 * (1 + 4 * d) * M := by
      rw [hK]
      ring
    linarith only [ha, hb, this]
  -- the third term
  have h3 : vecEuclideanNorm (∑ i ∈ I, (Φ y - cmpAnnMean p st i Φ +
        vecDot (V i.center - P) (y - cmpAnnBar p st i)) • D i) ≤
      16 * (5 * (1 + 4 * d) + 4 * d + A) * M := by
    have hrhs : 0 ≤ 16 * (5 * (1 + 4 * (d : ℝ)) + 4 * d + A) * M :=
      mul_nonneg (by positivity) hM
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
    have hr := (G.radius i (hI i hi)).1
    have hyA := hDs i hi hDi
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
      refine Integrable.of_bound (hΦ.continuous (by positivity)).aestronglyMeasurable N
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hN x (mem_univ _)
    have hxint (j : Fin d) : IntegrableOn (fun x : Vec d => x j) E := by
      obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp hEb
      refine Integrable.of_bound (continuous_apply j).aestronglyMeasurable N ?_
      have hEm : MeasurableSet E := by
        refine MeasurableSet.inter ?_ isClosed_closure.isOpen_compl.measurableSet
        have hc : Continuous fun x : Vec d => vecEuclideanNorm (x - i.center) :=
          continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
        exact ((isOpen_lt continuous_const hc).inter
          (isOpen_lt hc continuous_const)).measurableSet
      filter_upwards [ae_restrict_mem hEm] with x hx
      exact (norm_le_pi_norm x j).trans (hN x hx)
    set X : ℝ := (5 * (1 + 4 * d) + 4 * d + A) * M with hX
    have hX0 : 0 ≤ X := mul_nonneg (by positivity) hM
    have hbr : |Φ y - cmpAnnMean p st i Φ +
        vecDot (V i.center - P) (y - cmpAnnBar p st i)| ≤ 3.2 * i.radius * X := by
      refine cmp_abs_bracket_le hE0 hEt hΦint hxint _ y (Φ y) fun x hx => ?_
      have hyx : vecEuclideanNorm (y - x) ≤ 3.2 * i.radius := by
        have h := vecEuclideanNorm_add_le (y - i.center) (i.center - x)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center x] at h
        have h' : vecEuclideanNorm (y - i.center) < 1.60 * i.radius := hyA.2
        linarith only [h, h', hEsub x hx]
      have hq : vecEuclideanNorm (V i.center - P) ≤ 4 * d * M + A * M := by
        have h := vecEuclideanNorm_add_le (V i.center) (-P)
        rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
        linarith only [h, hVb i.center, hP]
      have ha : |Φ y - Φ x| ≤ 5 * K * (3.2 * i.radius) :=
        (hΦ y x).trans (mul_le_mul_of_nonneg_left hyx (mul_nonneg (by norm_num) hK0))
      have hb : |vecDot (V i.center - P) (y - x)| ≤
          (4 * d * M + A * M) * (3.2 * i.radius) :=
        (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
          (mul_le_mul hq hyx (vecEuclideanNorm_nonneg _)
            (add_nonneg (mul_nonneg (by positivity) hM) (mul_nonneg hA hM)))
      have he : 5 * K * (3.2 * i.radius) + (4 * d * M + A * M) * (3.2 * i.radius) =
          3.2 * i.radius * X := by
        rw [hK, hX]
        ring
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq he)
    rw [vecEuclideanNorm_smul]
    refine (mul_le_mul hbr (hDn i hi) (vecEuclideanNorm_nonneg _)
      (mul_nonneg (by linarith only [hr]) hX0)).trans_eq ?_
    rw [hX]
    field_simp
    ring
  unfold cmpR
  rw [sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg]
  refine (add_le_add (vecEuclideanNorm_add_le _ _) le_rfl).trans ?_
  linarith only [h1, h2, h3]

end IsotropicDrift.UpdateCompetitor

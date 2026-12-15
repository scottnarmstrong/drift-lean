/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentValue
public import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Derivative bound for component interpolation

Section 4 of an earlier version. Small neighboring cells use the interior
chain bound. Neighboring cells reaching the cutoff scale only cost the
inverse component size times the maximal function of the original values.
-/

public section

open MeasureTheory Set Metric PDE PDE.Gehring
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

private theorem exists_lipschitzOnWith_reflectedExtend_of_coefficients
    (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
    (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι) {u : Vec d → ℝ}
    (hne : V.Nonempty) {x : Vec d} (hx : x ∉ closure V)
    (i : WE.ι) (hxi : dist x (WE.center i) ≤ WE.side i / 2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcoeff : ∀ j, (closedBall (WE.center i) (2 * WE.side i) ∩
      closedBall (WE.center j) (2 * WE.side j)).Nonempty →
      |reflectedCoefficient WI WE b R u j - reflectedCoefficient WI WE b R u i| ≤ L) :
    ∃ r > 0, LipschitzOnWith
      (((2 + 4 * (57 : ℝ) ^ d) * (57 : ℝ) ^ d * L * 19 / WE.side i).toNNReal)
      (reflectedExtend WI WE b R u) (ball x r) := by
  have hE : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have hne' : ((closure V)ᶜ)ᶜ.Nonempty := by rw [compl_compl]; exact hne.closure
  obtain ⟨r, hr, hL⟩ := exists_lipschitzOnWith_whitneyInterpolate_near WE hE hne'
    (reflectedCoefficient WI WE b R u) (show x ∈ (closure V)ᶜ from hx) i hxi hL hcoeff
  have hW : ball x r ∩ (closure V)ᶜ ∈ 𝓝 x :=
    Filter.inter_mem (ball_mem_nhds x hr) (hE.mem_nhds hx)
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r', hr', LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [reflectedExtend, ite_eq_right (hsub hy).2, reflectedExtend, ite_eq_right (hsub hz).2]
  exact hL.dist_le_mul y (hsub hy).1 z (hsub hz).1

/-- The Jones value representative is locally Lipschitz inside the exterior
for every family of coefficients. Only finitely many neighbors occur. -/
theorem exists_lipschitzOnWith_reflectedExtend_near (WI : WhitneyCover V 4)
    (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
    (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι) (u : Vec d → ℝ)
    (hne : V.Nonempty) {x : Vec d} (hx : x ∉ closure V) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ LipschitzOnWith K (reflectedExtend WI WE b R u) (ball x r) := by
  classical
  obtain ⟨i, hxi⟩ := exists_whitney_center_dist_le WE (show x ∈ (closure V)ᶜ from hx)
  let T : Set WE.ι := {j | (closedBall (WE.center i) (2 * WE.side i) ∩
    closedBall (WE.center j) (2 * WE.side j)).Nonempty}
  have hfin : T.Finite := by
    by_contra hf
    obtain ⟨N, hN⟩ := exists_nat_gt ((204 : ℝ) ^ d)
    obtain ⟨S, hS, hcard⟩ := (show T.Infinite from hf).exists_subset_card_eq N
    exact hN.not_ge (hcard ▸ card_le_exterior_whitney_neighbors WE hne i S (fun j hj => hS hj))
  let a := reflectedCoefficient WI WE b R u
  let L := ∑ j ∈ hfin.toFinset, |a j - a i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcoeff (j : WE.ι) (hj : j ∈ T) : |a j - a i| ≤ L :=
    Finset.single_le_sum (f := fun j => |a j - a i|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.mpr hj)
  obtain ⟨r, hr, h⟩ := exists_lipschitzOnWith_reflectedExtend_of_coefficients WI WE b R hne hx i hxi hL hcoeff
  exact ⟨r, _, hr, h⟩

private theorem integral_reflectedCharge_div_le_maximal (WE : WhitneyCover (closure V)ᶜ 4)
    (hd : 0 < d) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (i : WE.ι) {x : Vec d} (hx : dist x (WE.center i) ≤ WE.side i / 2)
    {f : Vec d → ℝ} (hnonneg : ∀ y, 0 ≤ f y) (hf : IntegrableOn f V)
    (hmax : uncenteredBallMaximal (V.indicator f) x ≠ ⊤) :
    (∫ y in reflectedCharge WE c M i, f y) / WE.side i ^ d ≤
      (((M + 1) * Real.sqrt (d : ℝ)) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        (uncenteredBallMaximal (V.indicator f) x).toReal := by
  let s := WE.side i
  let D := Real.sqrt (d : ℝ)
  let r := (M + 1) * D * s
  let Q := reflectedCharge WE c M i
  let B := euclideanBall x r
  have hs : 0 < s := WE.side_pos _
  have hD : 0 < D := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hd)
  have hr : 0 < r := by dsimp [r]; positivity
  have hQV : Q ⊆ V := reflectedCharge_subset WE hc i
  have hQ : MeasurableSet Q := by
    have ha : Continuous (fun z : Vec d => dist z (WE.center i)) := continuous_id.dist continuous_const
    exact (isClosed_le ha continuous_const).measurableSet.inter
      (isClosed_le continuous_const (lipschitz_infDist_pt (s := Vᶜ)).continuous).measurableSet
  have hQB : Q ⊆ B := by
    intro z hz
    have hdist : dist z x ≤ M * s + s / 2 := (dist_triangle _ (WE.center i) _).trans
      (add_le_add hz.1 ((dist_comm _ _).trans_le hx))
    have hn := vecEuclideanNorm_le_sqrt_natCast_mul_norm (z - x)
    rw [← dist_eq_norm] at hn
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr (hn.trans_lt ?_)
    change D * dist z x < (M + 1) * D * s
    nlinarith only [mul_le_mul_of_nonneg_left hdist hD.le, mul_pos hD hs]
  have hxB : x ∈ B := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  have hI := eLpNorm_restrict_le_powerBallMaximal hr (show (0 : ℝ) < 1 by norm_num)
    hxB hQ hQB hQV (hf.mono_set hQV).aestronglyMeasurable
  simp only [ENNReal.ofReal_one, div_one, ENNReal.rpow_one, powerBallMaximal,
    Real.rpow_one, uncenteredBallMaximal, abs_abs] at hI
  rw [← ofReal_integral_abs_eq_eLpNorm_one (hf.mono_set hQV)] at hI
  simp_rw [abs_of_nonneg (hnonneg _)] at hI
  have heg := ENNReal.toReal_mono (ENNReal.mul_ne_top (volume_euclideanBall_ne_top _ hr.le) hmax) hI
  rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_mul,
    volume_euclideanBall_toReal_eq_unit_mul_of_pos x hr] at heg
  rw [div_le_iff₀ (pow_pos hs _)]
  have hrpow : r ^ d = ((M + 1) * D) ^ d * s ^ d := mul_pow _ _ _
  rw [hrpow] at heg
  have he : (((M + 1) * D) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        (uncenteredBallMaximal (V.indicator f) x).toReal * s ^ d =
      (((M + 1) * D) ^ d * s ^ d) * (volume (euclideanBall (0 : Vec d) 1)).toReal *
        (uncenteredBallMaximal (V.indicator f) x).toReal := by ring
  exact heg.trans_eq he.symm

private theorem norm_fderiv_reflectedExtend_le_of_coefficients
    (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
    (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι) {u : Vec d → ℝ}
    (hne : V.Nonempty) {x : Vec d} (hx : x ∉ closure V)
    (i : WE.ι) (hxi : dist x (WE.center i) ≤ WE.side i / 2)
    {L : ℝ} (hL : 0 ≤ L)
    (hcoeff : ∀ j, (closedBall (WE.center i) (2 * WE.side i) ∩
      closedBall (WE.center j) (2 * WE.side j)).Nonempty →
      |reflectedCoefficient WI WE b R u j - reflectedCoefficient WI WE b R u i| ≤ L) :
    ‖fderiv ℝ (reflectedExtend WI WE b R u) x‖ ≤
      ((2 + 4 * (57 : ℝ) ^ d) * (57 : ℝ) ^ d * 19) * (L / WE.side i) := by
  obtain ⟨r, hr, h⟩ := exists_lipschitzOnWith_reflectedExtend_of_coefficients WI WE b R hne hx i hxi hL hcoeff
  have hder := norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hr) h
  have hi : 0 < WE.side i := WE.side_pos i
  rw [Real.coe_toNNReal _ (by positivity)] at hder
  exact hder.trans_eq (by ring)

/-- On a uniform component choose one reflected assignment before any of
the Sobolev data. Its pointwise derivative estimate has a gradient term
and a cutoff term at scale (b); both constants are independent of the
Whitney covers and the component. -/
theorem exists_reflectedExtend_derivative_bound (d : ℕ) (hd : 0 < d) {A κ : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ Cg Cu : ℝ, 0 ≤ Cg ∧ 0 ≤ Cu ∧
      ∀ {V : Set (Vec d)}, HasUniformPaths V A κ → Vᶜ.Nonempty →
        ∀ (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4)
          {a b : Vec d}, a ∈ V → b ∈ V → a ≠ b →
          ∃ R : {i : WE.ι // 24 * WE.side i ≤ dist a b} → WI.ι,
            (∀ i, κ / 9 * WE.side i.1 ≤ WI.side (R i) ∧ WI.side (R i) ≤ 4 * WE.side i.1 ∧
              dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1) ∧
            ∀ u : W1pFunction V 1, ∀ x ∉ closure V,
              uncenteredBallMaximal (V.indicator u.toFun) x ≠ ⊤ →
              uncenteredBallMaximal (V.indicator (fun y => vecEuclideanNorm (u.grad y))) x ≠ ⊤ →
              ‖fderiv ℝ (reflectedExtend WI WE (dist a b) R u.toFun) x‖ ≤
                Cg * (uncenteredBallMaximal
                  (V.indicator (fun y => vecEuclideanNorm (u.grad y))) x).toReal +
                (Cu / dist a b) * (uncenteredBallMaximal (V.indicator u.toFun) x).toReal := by
  classical
  obtain ⟨C, hC, hR⟩ := exists_reflection_with_average_estimates (d := d) hA hκ hκ₁
  let c := κ ^ 2 / 144
  let M := (2 * A + 1) * 100 + 12
  let D := (2 + 4 * (57 : ℝ) ^ d) * (57 : ℝ) ^ d * 19
  let B := ((M + 1) * Real.sqrt (d : ℝ)) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal
  let K := reflectedValueConstant d κ
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K, reflectedValueConstant]; positivity
  refine ⟨D * C * B, D * (288 * K), by positivity, by positivity, ?_⟩
  intro V hpath hVn WI WE a b ha hb hab
  obtain ⟨R, href, havg⟩ := hR hpath hVn WI WE ha hb
  refine ⟨R, href, fun u x hx hu hg => ?_⟩
  let ρ := dist a b
  let f := fun y => vecEuclideanNorm (u.grad y)
  let I := (uncenteredBallMaximal (V.indicator u.toFun) x).toReal
  let J := (uncenteredBallMaximal (V.indicator f) x).toReal
  let a₀ := reflectedCoefficient WI WE ρ R u.toFun
  have hρ : 0 < ρ := dist_pos.mpr hab
  have hne : V.Nonempty := ⟨a, ha⟩
  have hI : 0 ≤ I := ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hint : IntegrableOn u.toFun V := memLp_one_iff_integrable.mp u.memLp
  have hIntG : IntegrableOn f V := memLp_one_iff_integrable.mp u.gradMemLp.memLp_vecEuclideanNorm
  obtain ⟨i, hxi⟩ := exists_whitney_center_dist_le WE (show x ∈ (closure V)ᶜ from hx)
  let s := WE.side i
  let T : Set WE.ι := {j | (closedBall (WE.center i) (2 * s) ∩
    closedBall (WE.center j) (2 * WE.side j)).Nonempty}
  have hs : 0 < s := WE.side_pos i
  have hself : i ∈ T := ⟨WE.center i, mem_closedBall_self (by positivity),
    mem_closedBall_self (mul_nonneg (by norm_num) (WE.side_pos i).le)⟩
  by_cases hsmall : ∀ j ∈ T, 24 * WE.side j ≤ ρ
  · let Q := reflectedCharge WE c M i
    let L := C * (s / s ^ d) * ∫ y in Q, f y
    have hL : 0 ≤ L := mul_nonneg (mul_nonneg hC (by positivity))
      (integral_nonneg fun _ => vecEuclideanNorm_nonneg _)
    have hcoeff (j : WE.ι) (hj : j ∈ T) : |a₀ j - a₀ i| ≤ L := by
      have hiS := hsmall i hself
      have hjS := hsmall j hj
      change |reflectedCoefficient WI WE ρ R u.toFun j -
        reflectedCoefficient WI WE ρ R u.toFun i| ≤ L
      rw [reflectedCoefficient, reflectedCoefficient, dite_eq_left hjS, dite_eq_left hiS,
        abs_sub_comm]
      exact havg ⟨i, hiS⟩ ⟨j, hjS⟩ hj u
    have hder := norm_fderiv_reflectedExtend_le_of_coefficients WI WE ρ R hne hx i hxi hL hcoeff
    have hq := integral_reflectedCharge_div_le_maximal WE hd hc hM i hxi
      (fun _ => vecEuclideanNorm_nonneg _) hIntG hg
    have hLs : L / s ≤ C * B * J := by
      have he : L / s = C * ((∫ y in Q, f y) / s ^ d) := by
        dsimp only [L]
        field_simp
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left hq hC
    calc
      _ ≤ D * (L / s) := hder
      _ ≤ D * (C * B * J) := mul_le_mul_of_nonneg_left hLs hD
      _ ≤ _ := by
        change D * (C * B * J) ≤ D * C * B * J + (D * (288 * K) / ρ) * I
        rw [← mul_assoc D (C * B) J, ← mul_assoc D C B]
        exact le_add_of_nonneg_right (by positivity)
  · push Not at hsmall
    obtain ⟨j, hj, hjlarge⟩ := hsmall
    have hjs := (sides_le_of_exterior_whitney_neighbors WE hne hj).2
    have hlarge : ρ / 144 ≤ s := by linarith
    have hnear (k : WE.ι) (hk : k ∈ T) : dist x (WE.center k) ≤ 17 * WE.side k := by
      have hcomp := (sides_le_of_exterior_whitney_neighbors WE hne hk).1
      obtain ⟨y, hyi, hyk⟩ := hk
      have h₁ := dist_triangle x (WE.center i) (WE.center k)
      have h₂ := dist_triangle (WE.center i) y (WE.center k)
      rw [dist_comm (WE.center i) y] at h₂
      linarith only [h₁, h₂, hxi, mem_closedBall.mp hyi, mem_closedBall.mp hyk, hcomp]
    have hval (k : WE.ι) (hk : k ∈ T) : |a₀ k| ≤ K * I := by
      have hv := enorm_reflectedCoefficient_le WI WE ρ R hd hκ href hint k (hnear k hk)
      have hv' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu) hv
      rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hv'
      exact hv'
    let L := 2 * K * I
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hcoeff (k : WE.ι) (hk : k ∈ T) : |a₀ k - a₀ i| ≤ L := by
      have h := abs_sub_le (a₀ k) 0 (a₀ i)
      rw [sub_zero, zero_sub, abs_neg] at h
      exact h.trans ((add_le_add (hval k hk) (hval i hself)).trans_eq (by dsimp [L]; ring))
    have hder := norm_fderiv_reflectedExtend_le_of_coefficients WI WE ρ R hne hx i hxi hL hcoeff
    have hLs : L / s ≤ (288 * K / ρ) * I := by
      refine (div_le_div_of_nonneg_left hL (by positivity : 0 < ρ / 144) hlarge).trans_eq ?_
      dsimp [L]
      ring
    calc
      _ ≤ D * (L / s) := hder
      _ ≤ D * ((288 * K / ρ) * I) := mul_le_mul_of_nonneg_left hLs hD
      _ ≤ _ := by
        change D * ((288 * K / ρ) * I) ≤ D * C * B * J + (D * (288 * K) / ρ) * I
        have he : D * ((288 * K / ρ) * I) = (D * (288 * K) / ρ) * I := by ring
        rw [he]
        exact le_add_of_nonneg_left (by positivity)

end IsotropicDrift.Foundations.Extension

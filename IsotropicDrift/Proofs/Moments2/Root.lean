/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Hit
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The root cube `Q_top` and its inclusions (Section 14)

`Q_top` is the cube centred at the point of `r_{h_*}ℤ^d` nearest to the core centre `y`
(coordinatewise rounding), with side the least odd multiple of `r_{h_*}` which is at least `.2u`.
Here `b = n + 1`, `h_* = b - 5 = n - 4`, `u = u_b`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The point of `hℤ^d` nearest to `y`, by coordinatewise rounding (Section 14). -/
@[expose] noncomputable def momTopCenter (h : ℝ) (y : Vec d) : Vec d :=
  fun i => h * (round (y i / h) : ℝ)

/-- The least odd multiple of `h` which is at least `u/5` (Section 14). -/
@[expose] noncomputable def momTopSide (h u : ℝ) : ℝ :=
  h * (2 * (⌈(u / 5 / h - 1) / 2⌉ : ℝ) + 1)

/-- The centre of `Q_top` is within `h/2` of `y` in every coordinate. -/
theorem momTopCenter_coord {h : ℝ} (hh : 0 < h) (y : Vec d) (i : Fin d) :
    |momTopCenter h y i - y i| ≤ h / 2 := by
  have he : momTopCenter h y i - y i = h * ((round (y i / h) : ℝ) - y i / h) := by
    change h * (round (y i / h) : ℝ) - y i = _
    rw [mul_sub, mul_div_cancel₀ _ hh.ne']
  rw [he, abs_mul, abs_of_pos hh, abs_sub_comm]
  have h' := mul_le_mul_of_nonneg_left (abs_sub_round (y i / h)) hh.le
  linarith only [h']

/-- The centre of `Q_top` is a point of `hℤ^d` nearest to `y`. -/
theorem momTopCenter_nearest {h : ℝ} (hh : 0 < h) (y : Vec d) :
    (∃ k : Fin d → ℤ, momTopCenter h y = h • latticePoint k) ∧
      ∀ k : Fin d → ℤ, vecEuclideanNorm (momTopCenter h y - y) ≤
        vecEuclideanNorm (h • latticePoint k - y) := by
  refine ⟨⟨fun i => round (y i / h), rfl⟩, fun k => ?_⟩
  have hsq : vecEuclideanNorm (momTopCenter h y - y) ^ 2 ≤
      vecEuclideanNorm (h • latticePoint k - y) ^ 2 := by
    rw [vecEuclideanNorm_sq, vecEuclideanNorm_sq]
    unfold vecNormSq vecDot
    refine Finset.sum_le_sum fun i _ => ?_
    have habs : |momTopCenter h y i - y i| ≤ |h * (k i : ℝ) - y i| := by
      have e (m : ℤ) : h * (m : ℝ) - y i = h * ((m : ℝ) - y i / h) := by
        rw [mul_sub, mul_div_cancel₀ _ hh.ne']
      change |h * (round (y i / h) : ℝ) - y i| ≤ _
      rw [e, e, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_sub_comm, abs_sub_comm (k i : ℝ)]
      exact round_le (y i / h) (k i)
    have h2 := mul_self_le_mul_self (abs_nonneg _) habs
    rw [abs_mul_abs_self, abs_mul_abs_self] at h2
    exact h2
  exact le_of_pow_le_pow_left₀ two_ne_zero (vecEuclideanNorm_nonneg _) hsq

/-- The side of `Q_top` is an odd multiple of `h` in `[.2u, .2u + 2h]`. -/
theorem momTopSide_spec {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) :
    (∃ k : ℕ, momTopSide h u = (2 * (k : ℝ) + 1) * h) ∧
      u / 5 ≤ momTopSide h u ∧ momTopSide h u ≤ u / 5 + 2 * h := by
  set t := (u / 5 / h - 1) / 2 with ht
  have hk : 0 ≤ ⌈t⌉ := by
    have h0 : -1 < t := by
      have : 0 ≤ u / 5 / h := div_nonneg (div_nonneg hu (by norm_num)) hh.le
      rw [ht]; linarith only [this]
    have h1 : ((-1 : ℤ) : ℝ) < (⌈t⌉ : ℝ) := by
      push_cast; exact h0.trans_le (Int.le_ceil t)
    have h2 : (-1 : ℤ) < ⌈t⌉ := Int.cast_lt.mp h1
    omega
  have hcast : ((⌈t⌉.toNat : ℕ) : ℝ) = (⌈t⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk
  have he : momTopSide h u = h * (2 * (⌈t⌉ : ℝ) + 1) := rfl
  have hmul : h * (u / 5 / h) = u / 5 := mul_div_cancel₀ _ hh.ne'
  refine ⟨⟨⌈t⌉.toNat, by rw [he, hcast, mul_comm]⟩, ?_, ?_⟩
  · have h1 : u / 5 / h ≤ 2 * (⌈t⌉ : ℝ) + 1 := by
      have := Int.le_ceil t
      rw [ht] at this ⊢
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [he]; linarith only [h2, hmul]
  · have h1 : 2 * (⌈t⌉ : ℝ) + 1 ≤ u / 5 / h + 2 := by
      have := Int.ceil_lt_add_one t
      rw [ht] at this ⊢
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [he]; linarith only [h2, hmul]

/-- The hit data of Step 2 lie in the candidate and group families, and the core is a core. -/
theorem mom_hit_data (c : RepairCtx d) {n : ℕ} {γ : GroupBall d} (hγ : γ ∈ c.admitted n)
    {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry) {co : CoreBall d} (hco : co ∈ ξ.ancestry) :
    ξ ∈ c.candidates (c.activeAfter n) n ∧ co ∈ groupCores γ ∧
      co ∈ c.cores (c.activeAfter n) n := by
  have h := contactGroup_candidate_data (c := c) (n := n) hγ
  have hc : co ∈ groupCores γ := mem_iUnion₂.mpr ⟨ξ, hξ, hco⟩
  exact ⟨(h.1 ξ hξ).1, hc, h.2.1 co hc⟩

/-- **Step 1, the core ball** (Section 14): `u_b ≤ r̃_ξ`,
`B̄_{3.7 r_core}(y) ⊆ B_{r̃_ξ}(x_ξ)` and `B_{r̃_ξ}(x_ξ) ⊆ B_{R_rep}(x_γ)`. The last inclusion
refines the printed `⊆ W_γ`. The scale inputs are `10⁴ ≤ r_{b-1}^{.2τ}`,
`r_{b-1}^{-2.25τ} < L_{b-1}^{-1/4}`, and the radius clause of (H2) for the new label of `ξ`. -/
theorem mom_core_ball (hd : 0 < d) (c : RepairCtx d) {n : ℕ} {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry) {co : CoreBall d}
    (hco : co ∈ ξ.ancestry)
    (hC : (10 : ℝ) ^ 4 ≤ c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α))
    (hD : c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) < c.p.S.bigL n ^ (-(1 / 4 : ℝ)))
    (hlab : cRad d * ξ.radius ≤
      c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1)) :
    momU c.p n co.radius + vecEuclideanNorm (co.center - ξ.center) ≤ ξ.radius ∧
      closedEBall co.center (3.7 * co.radius) ⊆ eBall ξ.center ξ.radius ∧
      eBall ξ.center ξ.radius ⊆ eBall γ.center γ.radius ∧
      eBall γ.center γ.radius ⊆ repairBall γ := by
  obtain ⟨hξc, _, hcore⟩ := mom_hit_data c hγ hξ hco
  have hrc : 0 < co.radius := lt_of_lt_of_le (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (by exact_mod_cast hd))) (mom_core_radius_large hd c hcore)
  have hu : 10 ^ 4 * co.radius ≤ momU c.p n co.radius :=
    (mul_le_mul_of_nonneg_right hC hrc.le).trans (le_max_right _ _)
  have hu0 : 0 ≤ momU c.p n co.radius := (mul_nonneg (by norm_num) hrc.le).trans hu
  have h1 := mom_closedEBall_dist hd hu0 (mom_candidate_contains c hξc hco)
  have hrad : 0 ≤ ξ.radius :=
    (add_nonneg (vecEuclideanNorm_nonneg _) hu0).trans h1
  have hrt : 0 < c.p.S.r (n + 1) := hierarchy_radius_pos c.p.S _
  have hL0 : 0 ≤ c.p.S.bigL n ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (div_nonneg hrt.le (hierarchy_radius_pos c.p.S n).le) _
  have h2 := mom_closedEBall_dist hd
    (mul_nonneg (mul_nonneg (by norm_num) hL0) hrt.le) (mom_group_contains c hγ hξ)
  have hcR : 1 ≤ cRad d := by
    unfold cRad
    have : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [this]
  have hsmall : ξ.radius < c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) :=
    ((le_mul_of_one_le_left hrad hcR).trans hlab).trans_lt
      (mul_lt_mul_of_pos_right hD hrt)
  have hγrad : 0 ≤ γ.radius := by
    refine le_trans (add_nonneg (vecEuclideanNorm_nonneg _) ?_) h2
    exact mul_nonneg (mul_nonneg (by norm_num) hL0) hrt.le
  refine ⟨by linarith only [h1], fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : vecEuclideanNorm (x - co.center) ≤ 3.7 * co.radius := hx
    have htri := norm_sub_triangle x co.center ξ.center
    change vecEuclideanNorm (x - ξ.center) < ξ.radius
    linarith only [htri, hx', h1, hu, hrc]
  · have hx' : vecEuclideanNorm (x - ξ.center) < ξ.radius := hx
    have htri := norm_sub_triangle x ξ.center γ.center
    have hnn := mul_nonneg hL0 hrt.le
    change vecEuclideanNorm (x - γ.center) < γ.radius
    linarith only [htri, hx', h2, hsmall, hnn]
  · have hx' : vecEuclideanNorm (x - γ.center) < γ.radius := hx
    change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
    linarith only [hx', hγrad]

/-- **Step 2, the root** (Section 14). With `b = n + 1`, `h = r_{b-5}`, `u = u_b`,
`R = R_top` and `x_Q` the centre of `Q_top`: `10⁶√d h ≤ u`, the side `R` lies in
`[.2u, .21u]`, `10⁴√d ≤ R/h ≤ L_{h_*}`, `B_{4r_core}(y) ⊆ .1Q_top`,
`5Q_top ⊆ B_{(1+.6√d)r̃_ξ}(x_ξ) ⊆ B_{3.5 r̂_ξ}(x_ξ) ⊆ 𝒩_b`. The hypotheses `hA`–`hD` are the
scale inequalities of `mom_scale_thresholds`; `hlab` is the radius clause of (H2) at stage `b`. -/
theorem mom_root (hd : 3 ≤ d) (c : RepairCtx d) {n : ℕ} (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.admitted n) {ξ : CandBall d} (hξ : ξ ∈ γ.ancestry) {co : CoreBall d}
    (hco : co ∈ ξ.ancestry)
    (hA : 10 ^ 6 * Real.sqrt d * c.p.S.r (n - 4) ≤
      c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n - 8))
    (hB : c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1) ≤ c.p.S.r (n - 3))
    (hC : (10 : ℝ) ^ 4 ≤ c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α))
    (hD : c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) < c.p.S.bigL n ^ (-(1 / 4 : ℝ)))
    (hlab : cRad d * ξ.radius ≤
      c.p.S.r n ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r (n + 1)) :
    let h := c.p.S.r (n - 4)
    let u := momU c.p n co.radius
    let R := momTopSide h u
    let xQ := momTopCenter h co.center
    10 ^ 6 * Real.sqrt d * h ≤ u ∧ (0.2 * u ≤ R ∧ R ≤ 0.21 * u) ∧
      (10 ^ 4 * Real.sqrt d ≤ R / h ∧ R / h ≤ c.p.S.bigL (n - 4)) ∧
      eBall co.center (4 * co.radius) ⊆ cube xQ (0.1 * R) ∧
      cube xQ (5 * R) ⊆ eBall ξ.center ((1 + 0.6 * Real.sqrt d) * ξ.radius) ∧
      eBall ξ.center ((1 + 0.6 * Real.sqrt d) * ξ.radius) ⊆
        eBall ξ.center (3.5 * (cRad d * ξ.radius)) ∧
      eBall ξ.center (3.5 * (cRad d * ξ.radius)) ⊆ c.newRegion n := by
  intro h u R xQ
  have hd0 : 0 < d := by omega
  obtain ⟨_, _, hcore⟩ := mom_hit_data c hγ hξ hco
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hrc : 0 < co.radius := lt_of_lt_of_le (mul_pos (by norm_num)
    (lt_of_lt_of_le one_pos hsd)) (mom_core_radius_large hd0 c hcore)
  have hh : 0 < h := hierarchy_radius_pos c.p.S _
  have hAu : 10 ^ 6 * Real.sqrt d * h ≤ u := by
    refine hA.trans (le_trans (le_of_eq ?_) (le_max_left _ _))
    rw [show n + 1 - 9 = n - 8 by omega]
  have hCu : 10 ^ 4 * co.radius ≤ u :=
    (mul_le_mul_of_nonneg_right hC hrc.le).trans (le_max_right _ _)
  have hu0 : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) hrc) hCu
  have h6 : 10 ^ 6 * h ≤ u := by
    refine le_trans ?_ hAu
    have := mul_le_mul_of_nonneg_right hsd hh.le
    linarith only [this]
  obtain ⟨_, hRlo, hRhi⟩ := momTopSide_spec hh hu0.le
  change u / 5 ≤ R at hRlo
  change R ≤ u / 5 + 2 * h at hRhi
  have hR1 : 0.2 * u ≤ R := by linarith only [hRlo]
  have hR2 : R ≤ 0.21 * u := by linarith only [hRhi, h6, hu0]
  have hball := mom_core_ball hd0 c hγ hξ hco hC hD hlab
  have h1 : u + vecEuclideanNorm (co.center - ξ.center) ≤ ξ.radius := hball.1
  have hrad : 0 < ξ.radius :=
    lt_of_lt_of_le hu0 (le_trans (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)) h1)
  have hcR : (30 : ℝ) ≤ cRad d := by
    unfold cRad
    have h12 : (12 : ℝ) ^ 3 ≤ 12 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h12]
  refine ⟨hAu, ⟨hR1, hR2⟩, ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [le_div_iff₀ hh]
    have hnn := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hh.le
    linarith only [hAu, hR1, hnn]
  · have hRr : R ≤ c.p.S.r (n - 3) := by
      have h2 : u ≤ ξ.radius :=
        le_trans (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)) h1
      have h3 : ξ.radius ≤ cRad d * ξ.radius :=
        le_mul_of_one_le_left hrad.le (le_trans (by norm_num) hcR)
      linarith only [hR2, h2, h3, hlab, hB, hu0]
    change R / h ≤ c.p.S.r (n - 4 + 1) / h
    rw [show n - 4 + 1 = n - 3 by omega]
    exact div_le_div_of_nonneg_right hRr hh.le
  · have hx' : vecEuclideanNorm (x - co.center) < 4 * co.radius := hx
    intro i _
    have hxi := (abs_apply_le_vecEuclideanNorm (x - co.center) i).trans hx'.le
    have hci : |momTopCenter h co.center i - co.center i| ≤ h / 2 := momTopCenter_coord hh _ i
    have hdi : |x i - xQ i| < 0.1 * R / 2 := by
      have htri : |x i - xQ i| ≤ |(x - co.center) i| + |xQ i - co.center i| := by
        rw [abs_sub_comm (xQ i)]
        exact abs_sub_le (x i) (co.center i) (xQ i)
      change |xQ i - co.center i| ≤ h / 2 at hci
      linarith only [htri, hxi, hci, hCu, h6, hR1, hu0]
    obtain ⟨ha, hb⟩ := abs_lt.mp hdi
    exact ⟨by linarith only [ha], by linarith only [hb]⟩
  · have hcoord : ‖x - xQ‖ ≤ 5 * R / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by linarith only [hR1, hu0])).mpr fun i => ?_
      have hi := hx i (mem_univ i)
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
    have hxQ : vecEuclideanNorm (x - xQ) ≤ Real.sqrt d * (5 * R / 2) :=
      (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
        (mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg _))
    have hcy : vecEuclideanNorm (xQ - co.center) ≤ Real.sqrt d * (h / 2) := by
      refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (half_pos hh).le).mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact momTopCenter_coord hh _ i
    have htri1 := norm_sub_triangle x xQ ξ.center
    have htri2 := norm_sub_triangle xQ co.center ξ.center
    have hs0 := Real.sqrt_nonneg (d : ℝ)
    have e1 : Real.sqrt d * (5 * R / 2) ≤ Real.sqrt d * (0.525 * u) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR2]) hs0
    have e2 : Real.sqrt d * (h / 2) ≤ Real.sqrt d * (0.005 * u) :=
      mul_le_mul_of_nonneg_left (by linarith only [h6, hu0]) hs0
    have hur : u ≤ ξ.radius :=
      le_trans (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)) h1
    have e3 : Real.sqrt d * u ≤ Real.sqrt d * ξ.radius := mul_le_mul_of_nonneg_left hur hs0
    have e4 : 0 ≤ Real.sqrt d * ξ.radius := mul_nonneg hs0 hrad.le
    change vecEuclideanNorm (x - ξ.center) < (1 + 0.6 * Real.sqrt d) * ξ.radius
    linarith only [htri1, htri2, hxQ, hcy, e1, e2, e3, e4, h1, hu0]
  · have hx' : vecEuclideanNorm (x - ξ.center) < (1 + 0.6 * Real.sqrt d) * ξ.radius := hx
    refine lt_of_lt_of_le hx' ?_
    have hsd12 : Real.sqrt d ≤ 12 ^ d := by
      have h1d : Real.sqrt d ≤ d := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        exact (Real.sqrt_le_left (by positivity)).mpr
          (by rw [pow_two]; exact le_mul_of_one_le_left (by positivity) hd1)
      have h2d : (d : ℝ) ≤ 12 ^ d := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 12)).le
      exact h1d.trans h2d
    have h12 : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    have hco' : 1 + 0.6 * Real.sqrt d ≤ 3.5 * cRad d := by
      unfold cRad; linarith only [hsd12, h12]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hco' hrad.le
  · intro x hx
    exact mem_iUnion₂.mpr ⟨γ, hγ, mem_iUnion₂.mpr ⟨ξ, hξ, hx⟩⟩

end IsotropicDrift.Construction

end

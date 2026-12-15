/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Membership
import IsotropicDrift.Proofs.UpdateCompetitor.Cutoff

/-!
# The remainder `ℛ₀` of `e.upd.expand` (Section 11)

The algebraic identity behind `e.upd.expand`, the bounds on the field `V` of a test pair
(Section 11), and the two bounds of the remainder at a point:

`ℛ₀ = -(1 - Π)(F - P) + Π(∇(η_∂Ψ̄) - (F - V))
  - Σ_i [Φ - c_i + (V(p_i) - P) · (y - x̄_i)] ∇λ_i`,   `P = Σ_W π_W p_W`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- The remainder at a point: `Pi_` is `Π(y)`, `Fy = F(y)`, `Vy = V(y)`, `P = Σ_W π_W p_W`,
`gΦ = ∇Φ(y)`, and for each root ball `i`, `Φy - c i` is the oscillation, `Vi i = V(p_i)`,
`w i = y - x̄_i` and `D i = ∇λ_i(y)`. -/
@[expose] noncomputable def cmpR {ι : Type*} (I : Finset ι) (Pi_ Φy : ℝ) (Fy Vy P gΦ : Vec d)
    (c : ι → ℝ) (Vi w D : ι → Vec d) : Vec d :=
  -((1 - Pi_) • (Fy - P)) + Pi_ • (gΦ - (Fy - Vy)) -
    ∑ i ∈ I, (Φy - c i + vecDot (Vi i - P) (w i)) • D i

private theorem cmp_vecDot_sum_smul {κ : Type*} (J : Finset κ) (a : κ → ℝ) (q : κ → Vec d)
    (w : Vec d) : vecDot (∑ k ∈ J, a k • q k) w = ∑ k ∈ J, a k * vecDot (q k) w := by
  unfold vecDot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem cmp_vecDot_sub_left (a b w : Vec d) :
    vecDot (a - b) w = vecDot a w - vecDot b w := by
  unfold vecDot
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- **The identity of `e.upd.expand`**: `Ṽ + ∇Ψ⁰ - F - Σ_W [π_W(∇u_W - p_W) + t_W∇π_W] = ℛ₀`. -/
theorem cmp_expand_identity {ι κ : Type*} (I : Finset ι) (J : Finset κ) (Pi_ Φy : ℝ)
    (Fy Vy gΦ : Vec d) (c lam : ι → ℝ) (Vi w D : ι → Vec d) (a t : κ → ℝ)
    (q Du Dπ : κ → Vec d) (hPi : Pi_ = 1 - ∑ i ∈ I, lam i) :
    (Pi_ • Vy - ∑ i ∈ I, vecDot (Vi i) (w i) • D i) +
        ((Pi_ • gΦ - ∑ i ∈ I, (Φy - c i) • D i) +
          ∑ k ∈ J, (a k • (Du k - q k + ∑ i ∈ I, (lam i • q k + vecDot (q k) (w i) • D i)) +
            t k • Dπ k)) -
        Fy - ∑ k ∈ J, (a k • (Du k - q k) + t k • Dπ k) =
      cmpR I Pi_ Φy Fy Vy (∑ k ∈ J, a k • q k) gΦ c Vi w D := by
  set P := ∑ k ∈ J, a k • q k with hP
  have hcell : ∑ k ∈ J, a k • ∑ i ∈ I, (lam i • q k + vecDot (q k) (w i) • D i) =
      (∑ i ∈ I, lam i) • P + ∑ i ∈ I, vecDot P (w i) • D i := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP, Finset.smul_sum, cmp_vecDot_sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    module
  have hsplit : ∑ k ∈ J, (a k • (Du k - q k +
          ∑ i ∈ I, (lam i • q k + vecDot (q k) (w i) • D i)) + t k • Dπ k) =
      ∑ k ∈ J, (a k • (Du k - q k) + t k • Dπ k) +
        ((∑ i ∈ I, lam i) • P + ∑ i ∈ I, vecDot P (w i) • D i) := by
    rw [← hcell, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_add]
    abel
  have hsum : ∑ i ∈ I, (Φy - c i + vecDot (Vi i - P) (w i)) • D i =
      ∑ i ∈ I, (Φy - c i) • D i + ∑ i ∈ I, vecDot (Vi i) (w i) • D i -
        ∑ i ∈ I, vecDot P (w i) • D i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cmp_vecDot_sub_left]
    module
  have h1 : (1 - Pi_) = ∑ i ∈ I, lam i := by
    rw [hPi]
    ring
  unfold cmpR
  rw [hsplit, hsum, h1]
  have h2 : Pi_ • (gΦ - (Fy - Vy)) =
      Pi_ • gΦ - Fy + (∑ i ∈ I, lam i) • Fy + Pi_ • Vy := by
    rw [← h1]
    module
  rw [h2]
  module

/-! ### The field `V` of a test pair -/

/-- A Euclidean norm is at most `√d` times a coordinate bound. -/
private theorem cmp_norm_le_coord {v : Vec d} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, |v k| ≤ B) :
    vecEuclideanNorm v ≤ Real.sqrt d * B := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm v).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun k => by
    rw [Real.norm_eq_abs]
    exact h k

/-- `|∇V| ≤ B` entrywise gives `|V(x) - V(y)| ≤ d B |x - y|`. -/
theorem cmp_testField_lip {V : Vec d → Vec d} (hV : ContDiff ℝ 1 V) {B : ℝ} (hB : 0 ≤ B)
    (hVd : ∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ B) (x y : Vec d) :
    vecEuclideanNorm (V x - V y) ≤ d * B * vecEuclideanNorm (x - y) := by
  have hsum : ∀ v : Vec d, ∑ j, |v j| ≤ Real.sqrt d * vecEuclideanNorm v := by
    intro v
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun j => |v j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    refine h.trans_eq ?_
    congr 1
    unfold vecEuclideanNorm vecNormSq vecDot
    simp only [sq]
  have hcomp : ∀ k, |V x k - V y k| ≤ B * (Real.sqrt d * vecEuclideanNorm (x - y)) := by
    intro k
    have hline (s : ℝ) : HasDerivAt (fun s : ℝ => V (y + s • (x - y)) k)
        (fderiv ℝ V (y + s • (x - y)) (x - y) k) s := by
      have hγ : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
        simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
      have h := (hV.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hγ
      exact hasDerivAt_pi.mp h k
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => V (y + s • (x - y)) k)
      (f' := fun s => fderiv ℝ V (y + s • (x - y)) (x - y) k)
      (C := B * (Real.sqrt d * vecEuclideanNorm (x - y)))
      (fun s _ => (hline s).hasDerivWithinAt) (fun s _ => by
        have hbasis : x - y = ∑ j, (x - y) j • (basisVec j : Vec d) := by
          funext i
          simp [basisVec, Finset.sum_apply, Pi.single_apply]
        have happ : ∀ (A : Vec d →L[ℝ] Vec d) (v : Vec d),
            v = ∑ j, v j • (basisVec j : Vec d) → A v k = ∑ j, v j * A (basisVec j) k := by
          intro A v hv
          have h : A v = ∑ j, v j • A (basisVec j) := by
            conv_lhs => rw [hv]
            rw [map_sum]
            simp only [map_smul]
          rw [h, Finset.sum_apply]
          rfl
        rw [Real.norm_eq_abs, happ _ _ hbasis]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun j => B * |(x - y) j|) fun j _ => ?_).trans ?_
        · rw [abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hVd _ j k) (abs_nonneg _)
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum _) hB)
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] at h
    exact h
  have h := cmp_norm_le_coord (v := V x - V y)
    (mul_nonneg hB (mul_nonneg (Real.sqrt_nonneg d) (vecEuclideanNorm_nonneg (x - y))))
    fun k => by
      rw [Pi.sub_apply]
      exact hcomp k
  refine h.trans_eq ?_
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  calc Real.sqrt d * (B * (Real.sqrt d * vecEuclideanNorm (x - y)))
      = (Real.sqrt d * Real.sqrt d) * B * vecEuclideanNorm (x - y) := by ring
    _ = _ := by rw [hs]

/-- `V ∈ C¹_c(B_{2S}(z₀))` with `|∇V| ≤ B` entrywise satisfies `|V| ≤ 4 d B S`. -/
theorem cmp_testField_bound (hd : 0 < d) {V : Vec d → Vec d} (hV : ContDiff ℝ 1 V)
    {B S : ℝ} (hB : 0 ≤ B) (hS : 0 < S)
    (hVd : ∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ B) {z0 : Vec d}
    (hsupp : tsupport V ⊆ eBall z0 (2 * S)) (y : Vec d) :
    vecEuclideanNorm (V y) ≤ 4 * d * B * S := by
  have hzero : ∀ x : Vec d, 2 * S ≤ vecEuclideanNorm (x - z0) → V x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => not_lt.mpr hx (hsupp h)
  by_cases hy : 2 * S ≤ vecEuclideanNorm (y - z0)
  · rw [hzero y hy, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    have := hS.le
    positivity
  set x : Vec d := y + (4 * S) • basisVec ⟨0, hd⟩ with hx
  have hxy : vecEuclideanNorm (x - y) = 4 * S := by
    rw [hx, add_sub_cancel_left, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec,
      abs_of_pos (by positivity), mul_one]
  have hx0 : V x = 0 := by
    refine hzero x ?_
    have h := vecEuclideanNorm_add_le (x - z0) (z0 - y)
    rw [sub_add_sub_cancel, hxy, vecEuclideanNorm_sub_comm z0 y] at h
    linarith only [h, not_le.mp hy]
  have h := cmp_testField_lip hV hB hVd y x
  rw [hx0, sub_zero, vecEuclideanNorm_sub_comm, hxy] at h
  exact h.trans_eq (by ring)

/-! ### Norms and averages -/

theorem cmp_norm_sum_le {ι : Type*} (t : Finset ι) (f : ι → Vec d) :
    vecEuclideanNorm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, vecEuclideanNorm (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [(vecEuclideanNorm_eq_zero_iff).mpr rfl]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- A weighted sum of vectors of norm at most `M` (where the weight is nonzero). -/
theorem cmp_norm_weighted_sum_le {ι : Type*} (t : Finset ι) (a : ι → ℝ) (f : ι → Vec d)
    {M A : ℝ} (hM : 0 ≤ M) (ha : ∑ i ∈ t, |a i| ≤ A)
    (hf : ∀ i ∈ t, a i ≠ 0 → vecEuclideanNorm (f i) ≤ M) :
    vecEuclideanNorm (∑ i ∈ t, a i • f i) ≤ A * M := by
  refine (cmp_norm_sum_le t _).trans ((Finset.sum_le_sum (g := fun i => |a i| * M)
    fun i hi => ?_).trans ?_)
  · rw [vecEuclideanNorm_smul]
    by_cases h : a i = 0
    · rw [h, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hf i hi h) (abs_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha hM

/-- The bracket `Φ(y) - ⨍Φ + q · (y - ⨍x)` is the average of `Φ(y) - Φ(x) + q · (y - x)`, so it
is bounded by any bound of that integrand. -/
theorem cmp_abs_bracket_le {s : Set (Vec d)} (h0 : volume s ≠ 0)
    (ht : volume s ≠ ⊤) {Φ : Vec d → ℝ} (hΦ : IntegrableOn Φ s)
    (hx : ∀ j : Fin d, IntegrableOn (fun x : Vec d => x j) s) (q y : Vec d) (a : ℝ) {M : ℝ}
    (hM : ∀ x ∈ s, |a - Φ x + vecDot q (y - x)| ≤ M) :
    |a - (⨍ x in s, Φ x) + vecDot q (y - fun j => ⨍ x in s, x j)| ≤ M := by
  have hfin : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr ht
  have hr : 0 < volume.real s := ENNReal.toReal_pos h0 ht
  have hdot : IntegrableOn (fun x : Vec d => vecDot q (y - x)) s := by
    unfold vecDot
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((integrableOn_const (C := y j) ht).sub (hx j)).const_mul (q j)
  have hdotint : ∫ x in s, vecDot q (y - x) =
      vecDot q (fun j => volume.real s * y j - ∫ x in s, x j) := by
    unfold vecDot
    rw [integral_finsetSum _ fun j _ => by
      exact ((integrableOn_const (C := y j) ht).sub (hx j)).const_mul (q j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply]
    rw [integral_const_mul, integral_sub (integrableOn_const (C := y j) ht) (hx j),
      setIntegral_const, smul_eq_mul]
  have hkey : a - (⨍ x in s, Φ x) + vecDot q (y - fun j => ⨍ x in s, x j) =
      (volume.real s)⁻¹ * ∫ x in s, (a - Φ x + vecDot q (y - x)) := by
    rw [integral_add (f := fun x => a - Φ x) ((integrableOn_const (C := a) ht).sub hΦ) hdot,
      integral_sub (integrableOn_const (C := a) ht) hΦ, setIntegral_const, smul_eq_mul, hdotint,
      setAverage_eq, smul_eq_mul]
    have h : vecDot q (y - fun j => ⨍ x in s, x j) =
        (volume.real s)⁻¹ * vecDot q (fun j => volume.real s * y j - ∫ x in s, x j) := by
      unfold vecDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.sub_apply, setAverage_eq, smul_eq_mul]
      field_simp
    rw [h]
    field_simp
  rw [hkey, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_comm]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := s)
    (f := fun x => a - Φ x + vecDot q (y - x)) (C := M) ht.lt_top fun x hx => by
      rw [Real.norm_eq_abs]
      exact hM x hx
  rwa [Real.norm_eq_abs] at h

end IsotropicDrift.UpdateCompetitor

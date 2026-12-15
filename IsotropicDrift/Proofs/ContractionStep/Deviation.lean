/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Foundations.Gamma.Hoeffding
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents

/-! # Separation and concentration within a contraction residue class (Section 10) -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.PoincareForms

variable {d : ℕ}

private theorem dist_lt_of_mem_tile_window {H r : ℝ} (hH : 0 < H) (hr : 0 < r)
    {c x : PDE.Vec d} (hx : x ∈ thicken (H / 2 + 30 * r) (cube c H)) :
    dist x c < H + 30 * r := by
  have hc {y : PDE.Vec d} (hy : y ∈ cube c H) : dist y c < H / 2 := by
    rwa [cube_eq_metric_ball _ hH, Metric.mem_ball] at hy
  rcases hx with hx | ⟨y, hy, hxy⟩
  · linarith only [hc hx, hH, hr]
  · linarith only [hc hy, hxy, dist_triangle x y c]

/-- All tile windows of a tested cube lie in the test window of side
`5T` (Section 10). -/
theorem contr_tile_window_subset_test_window (p : ConstructionParams d) (n : ℕ)
    (z y : Fin d → ℤ)
    (hy : cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hgap : contrSide p n + 60 * p.S.r n ≤ p.S.r (n + 1))
    (j : Fin d → ℤ) (hj : j ∈ contrTiles p n) :
    thicken (contrSide p n / 2 + 30 * p.S.r n)
      (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) ⊆
        cube (latticePoint z) (5 * p.S.r (n + 1)) := by
  let H := contrSide p n
  let r := p.S.r n
  let T := p.S.r (n + 1)
  let c := latticePoint y + H • latticePoint j
  have hH : 0 < H := by dsimp [H, contrSide, ScaleParameters.r]; positivity
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hT : 0 < T := by dsimp [T, ScaleParameters.r]; positivity
  have hV : cube c H ⊆ cube (latticePoint z) (4 * T) :=
    ((contrTiles_partition p n (latticePoint y)).1 j hj).trans hy
  intro x hx
  have hV' (a) (ha : a ∈ cube c H) : dist a (latticePoint z) < 2 * T := by
    have hh := hV ha
    rw [cube_eq_metric_ball _ (by positivity : 0 < 4 * T), Metric.mem_ball] at hh
    linarith only [hh]
  change x ∈ cube (latticePoint z) (5 * T)
  rw [cube_eq_metric_ball _ (by positivity : 0 < 5 * T), Metric.mem_ball]
  change H + 60 * r ≤ T at hgap
  rcases hx with hx | ⟨a, ha, hxa⟩
  · linarith only [hV' x hx, hT]
  · change dist x a < H / 2 + 30 * r at hxa
    linarith only [hV' a ha, hxa, dist_triangle x a (latticePoint z), hgap]

private theorem dist_tile_centers_ge_four {j j' : Fin d → ℤ}
    (hne : j ≠ j') (hres : ∀ i, j i % 4 = j' i % 4)
    (y : PDE.Vec d) {H : ℝ} (hH : 0 < H) :
    4 * H ≤ dist (y + H • latticePoint j) (y + H • latticePoint j') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h : j i + 4 ≤ j' i ∨ j' i + 4 ≤ j i := by
    have := hres i
    omega
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hH, mul_comm 4 H]
  apply mul_le_mul_of_nonneg_left _ hH.le
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  rw [Real.dist_eq]
  change 4 ≤ |(j i : ℝ) - (j' i : ℝ)|
  rcases h with ha | hb
  · have hh : (j i : ℝ) + 4 ≤ j' i := by exact_mod_cast ha
    exact (by linarith only [hh] : 4 ≤ -((j i : ℝ) - (j' i : ℝ))).trans (neg_le_abs _)
  · have hh : (j' i : ℝ) + 4 ≤ j i := by exact_mod_cast hb
    exact (by linarith only [hh] : 4 ≤ (j i : ℝ) - (j' i : ℝ)).trans (le_abs_self _)

/-- The tile windows in one residue class modulo four are separated by at
least `2H - 60r` in the supremum distance. -/
theorem contr_residue_windows_separated {j j' : Fin d → ℤ}
    (hne : j ≠ j') (hres : ∀ i, j i % 4 = j' i % 4)
    (y : PDE.Vec d) {H r : ℝ} (hH : 0 < H) (hr : 0 < r)
    {x x' : PDE.Vec d}
    (hx : x ∈ thicken (H / 2 + 30 * r) (cube (y + H • latticePoint j) H))
    (hx' : x' ∈ thicken (H / 2 + 30 * r) (cube (y + H • latticePoint j') H)) :
    2 * H - 60 * r ≤ dist x x' := by
  let c := y + H • latticePoint j
  let c' := y + H • latticePoint j'
  have hcc : 4 * H ≤ dist c c' := dist_tile_centers_ge_four hne hres y hH
  have h₁ := dist_triangle c x c'
  have h₂ := dist_triangle x x' c'
  rw [dist_comm c x] at h₁
  linarith only [hcc, h₁, h₂, dist_lt_of_mem_tile_window hH hr hx,
    dist_lt_of_mem_tile_window hH hr hx']

/-- The window separation supplies the independence required in Section 10,
for observables measurable on the individual tile windows. -/
theorem iIndepFun_contr_residue_class {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {lam η α : ℝ} (hscale : ScaleDecomposition P lam η α a bs)
    (m : ℕ) {H r : ℝ} (hH : 0 < H) (hr : 0 < r) (hgap : (3 : ℝ) ^ m < 2 * H - 60 * r)
    (y : PDE.Vec d) (J : ι → Fin d → ℤ) (hJ : Function.Injective J)
    (hres : ∀ i j k, J i k % 4 = J j k % 4)
    (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable[fieldSigma a bs m
      (thicken (H / 2 + 30 * r) (cube (y + H • latticePoint (J i)) H))] (X i)) :
    iIndepFun X P := by
  let U (i : ι) := cube (y + H • latticePoint (J i)) H
  refine Foundations.iIndepFun_fieldSigma hscale m hgap
    (fun i => thicken (H / 2 + 30 * r) (U i)) ?_ ?_ hX
  · intro i
    change IsOpen (U i ∪ {x | ∃ z ∈ U i, dist x z < H / 2 + 30 * r})
    have heq : {x | ∃ z ∈ U i, dist x z < H / 2 + 30 * r} =
        ⋃ z ∈ U i, Metric.ball z (H / 2 + 30 * r) := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Metric.mem_ball]
    rw [heq]
    exact (isOpen_cube _ _).union (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      Metric.isOpen_ball)
  · intro i j hij x hx x' hx'
    exact contr_residue_windows_separated (fun he => hij (hJ he)) (hres i j) y hH hr hx hx'

/-- The two-sided estimate in Section 10 for one matrix entry in a residue
class. The common bound on the centered entries is 14 times the stage
tolerance, and (N) is a lower bound for the class size. -/
theorem contr_class_entry_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    {ε s N : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (hcard : N ≤ (Fintype.card ι : ℝ))
    (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 14 * ε)
    (hcenter : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    P {ω | s < |(∑ i, X i ω) / (Fintype.card ι : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(N * s ^ 2) / (2 * (14 * ε) ^ 2))) := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hv : (∑ _ : ι, (14 * ε) ^ 2) = n * (14 * ε) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hh := Foundations.measure_abs_finsetSum_ge_le_hoeffding (P := P)
    (s := Finset.univ) (X := X) (b := fun _ => 14 * ε)
    (hind.precomp Subtype.val_injective) (fun i _ => hX i)
    (fun i _ => (hb i).mono fun _ h => abs_le.mp h) (fun i _ => hcenter i)
    (by rw [hv]; positivity) (u := s * n) (mul_nonneg hs hn.le)
  refine (measure_mono ?_).trans (hh.trans ?_)
  · intro ω hω
    change s < |(∑ i, X i ω) / n| at hω
    rw [abs_div, abs_of_pos hn, lt_div_iff₀ hn] at hω
    exact hω.le
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [hv, show -(s * n) ^ 2 / (2 * (n * (14 * ε) ^ 2)) =
        -(n * s ^ 2) / (2 * (14 * ε) ^ 2) by field_simp [hn.ne', hε.ne']]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))) (by positivity)

private theorem mod4_card_ge (a k : ℤ) (hk₀ : 0 ≤ k) (hk : k < 4) (K : ℕ) :
    K / 4 ≤ ((Finset.Icc a (a + K - 1)).filter (fun j => j % 4 = k)).card := by
  let f (i : ℕ) := a + (k - a) % 4 + 4 * (i : ℤ)
  have hc : (Finset.range (K / 4)).card ≤
      ((Finset.Icc a (a + K - 1)).filter (fun j => j % 4 = k)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hd : (4 : ℤ) * (K / 4 : ℕ) ≤ (K : ℤ) := by
        exact_mod_cast (show 4 * (K / 4) ≤ K by omega)
      have hi'' : (i : ℤ) < (K / 4 : ℕ) := by exact_mod_cast hi'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp [f]
        omega
      · dsimp [f]
        omega
      · dsimp [f]
        omega
    · intro i _ j _ h
      dsimp [f] at h
      omega
  rwa [Finset.card_range] at hc

/-- Each residue class of the contraction tiling has at least
`(T/(5H))^d` cells once there are at least twenty tiles along each axis. -/
theorem contr_residue_class_card_ge (p : ConstructionParams d) (n : ℕ)
    (hsize : 20 ≤ p.S.r (n + 1) / contrSide p n) (k : Fin d → Fin 4) :
    ((p.S.r (n + 1) / contrSide p n) / 5) ^ d ≤
      (((contrTiles p n).filter
        (fun j => ∀ i, j i % 4 = ((k i : ℕ) : ℤ))).card : ℝ) := by
  classical
  let e := p.S.m (n + 1) - p.S.m n - contrExp p n
  let K := (3 : ℕ) ^ e
  obtain ⟨hside, q, hq⟩ := contrSide_mul_odd p n
  change K = 2 * q + 1 at hq
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hdiv : p.S.r (n + 1) / contrSide p n = (K : ℝ) := by
    apply (div_eq_iff hH.ne').mpr
    simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using hside.symm
  have htiles : contrTiles p n =
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(q : ℤ)) (q : ℤ)) := by
    change Fintype.piFinset (fun _ : Fin d =>
      Finset.Icc (-(((K - 1) / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ)) = _
    rw [hq, show (2 * q + 1 - 1) / 2 = q by omega]
  let S (i : Fin d) :=
    (Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun j => j % 4 = ((k i : ℕ) : ℤ))
  have hfilter : ((contrTiles p n).filter (fun j => ∀ i, j i % 4 = ((k i : ℕ) : ℤ))) =
      Fintype.piFinset S := by
    rw [htiles]
    ext j
    simp only [Finset.mem_filter, Fintype.mem_piFinset, S, forall_and]
  have hK : 20 ≤ K := by rw [hdiv] at hsize; exact_mod_cast hsize
  have hfloor : (K : ℝ) / 5 ≤ ((K / 4 : ℕ) : ℝ) := by
    have h : K ≤ 5 * (K / 4) := by omega
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    rw [mul_comm]
    exact_mod_cast h
  have hcard (i : Fin d) : K / 4 ≤ (S i).card := by
    have h := mod4_card_ge (-(q : ℤ)) ((k i : ℕ) : ℤ) (by positivity)
      (by exact_mod_cast (k i).isLt) K
    have heq : -(q : ℤ) + (K : ℤ) - 1 = q := by
      rw [hq]
      push_cast
      ring
    rwa [heq] at h
  have hprod : (K / 4) ^ d ≤ (Fintype.piFinset S).card := by
    rw [Fintype.card_piFinset]
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
      (f := fun _ => K / 4) (g := fun i => (S i).card)
      (fun i _ => hcard i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  rw [hdiv, hfilter]
  refine (pow_le_pow_left₀ (by positivity) hfloor d).trans ?_
  exact_mod_cast hprod

/-- Increasing the base exponent ensures the scale margins for locality
and concentration in Section 10, uniformly in the stage. -/
theorem eventually_contr_window_margins (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ M : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → M ≤ p.S.mBase →
      ∀ n : ℕ, 2000 * p.S.r n ≤ contrSide p n ∧
        20 ≤ p.S.r (n + 1) / contrSide p n ∧
        contrSide p n + 60 * p.S.r n ≤ p.S.r (n + 1) ∧
        p.S.r n < 2 * contrSide p n - 60 * p.S.r n := by
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_bigL_rpow K hα (3 ^ (16 : ℕ))
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨M, ?_⟩
  rintro ⟨K', E, α', S, η, Lam⟩ rfl rfl hbase n
  let p : ConstructionParams d := ⟨K', E, α', S, η, Lam⟩
  let Δ := S.m (n + 1) - S.m n
  let h := contrExp p n
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  have hM' := hM S hbase n
  rw [Real.rpow_one] at hM'
  have hm : S.m n ≤ S.m (n + 1) := by
    have hc : S.m (n + 1) = ⌈(1 + K'.tau α' / 2) * (S.m n : ℝ)⌉₊ := rfl
    rw [hc]
    have ht := K'.tau_pos hα
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (S.m n))
      (by linarith only [ht] : 1 ≤ 1 + K'.tau α' / 2)).trans (Nat.le_ceil _)
  have heq : S.bigL n = (3 : ℝ) ^ Δ := by
    change (3 : ℝ) ^ S.m (n + 1) / (3 : ℝ) ^ S.m n = _
    rw [pow_sub₀ (3 : ℝ) (by norm_num) hm, div_eq_mul_inv]
  have hΔ : 16 ≤ Δ := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (heq ▸ hM')
  have hh : h = 3 * Δ / 4 := rfl
  have hlarge : 2000 * S.r n ≤ contrSide p n := by
    have hk : 12 ≤ h := by omega
    have hp : (2000 : ℝ) ≤ 3 ^ h :=
      (by norm_num : (2000 : ℝ) ≤ 3 ^ (12 : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num) hk)
    exact mul_comm (2000 : ℝ) (S.r n) ▸ mul_le_mul_of_nonneg_left hp hr.le
  have hsmall : 20 ≤ S.r (n + 1) / contrSide p n := by
    have hk : 4 ≤ Δ - h := by omega
    have hh := (contrSide_mul_odd p n).1
    change (3 : ℝ) ^ (Δ - h) * contrSide p n = S.r (n + 1) at hh
    rw [← hh, mul_div_cancel_right₀ _ hH.ne']
    exact (by norm_num : (20 : ℝ) ≤ 3 ^ (4 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) hk)
  change 2000 * S.r n ≤ contrSide p n ∧ 20 ≤ S.r (n + 1) / contrSide p n ∧
    contrSide p n + 60 * S.r n ≤ S.r (n + 1) ∧
    S.r n < 2 * contrSide p n - 60 * S.r n
  exact ⟨hlarge, hsmall, by linarith only [hlarge, (le_div_iff₀ hH).mp hsmall, hr, hH],
    by linarith only [hlarge, hr]⟩

end IsotropicDrift.Construction

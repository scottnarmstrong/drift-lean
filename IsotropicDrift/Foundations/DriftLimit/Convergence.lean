/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Absolute local convergence of the drift series -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace IsotropicDrift.DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {lam η α : ℝ} {a : Ω → PDE.Vec d → PDE.Mat d}
variable {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

private theorem ae_cube_increment_finite (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam)
    (z : Fin d → ℤ) (k l : ℕ) (hlk : l ≤ k) :
    ∀ᵐ ω ∂P, driftCubeNorm z k (increment bs l ω) < ⊤ := by
  let D := 2 * (d : ℝ)
  let X (ω : Ω) := driftCubeNorm z k (increment bs l ω)
  have hD : 0 < D := by dsimp [D]; exact mul_pos (by norm_num) (by exact_mod_cast hd)
  have hX : Measurable X := measurable_driftCubeNorm hd (measurable_increment henv.2 l) z k
  have hm := moment_increment_le_of_le hd henv hscale hA (p := D) (le_refl D) z hlk
  have hfinite : (∫⁻ ω, X ω ^ D ∂P) ≠ ⊤ := by
    intro htop
    have hh : moment P D X = ⊤ := by
      rw [moment, htop, ENNReal.top_rpow_of_pos (inv_pos.mpr hD)]
    exact (hm.trans_lt ENNReal.ofReal_lt_top).ne hh
  filter_upwards [ae_lt_top (hX.pow_const D) hfinite] with ω hω
  exact lt_top_iff_ne_top.mpr (fun heq => hω.ne (heq ▸ ENNReal.top_rpow_of_pos hD))

private theorem lintegral_tsum_late_lt_top (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam) (hα : 1 < α)
    (z : Fin d → ℤ) (k : ℕ) :
    (∫⁻ ω, ∑' j, driftCubeNorm z k (increment bs (k + j) ω) ∂P) < ⊤ := by
  let X (j : ℕ) (ω : Ω) := driftCubeNorm z k (increment bs (k + j) ω)
  have hX (j : ℕ) : Measurable (X j) :=
    measurable_driftCubeNorm hd (measurable_increment henv.2 (k + j)) z k
  let r : ℝ := (3 : ℝ) ^ (1 / 2 - α)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hα])
  let A := 2 * 1 * (η * lam * (3 : ℝ) ^ (-(α * k)))
  change (∫⁻ ω, ∑' j, X j ω ∂P) < ⊤
  rw [lintegral_tsum (fun j => (hX j).aemeasurable)]
  refine (ENNReal.tsum_le_tsum (g := fun j => ENNReal.ofReal (A * r ^ j)) fun j => ?_).trans_lt
    (((summable_geometric_of_lt_one hr0 hr).mul_left A).tsum_ofReal_lt_top)
  have hm := moment_increment_le_of_add hd henv hscale hA le_rfl z k j
  simpa only [moment, inv_one, ENNReal.rpow_one, X, A, r,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] using hm

private theorem tsum_lt_top_of_prefix_tail (X : ℕ → ℝ≥0∞) (k : ℕ)
    (hprefix : ∀ l < k, X l < ⊤) (htail : (∑' j, X (k + j)) < ⊤) :
    (∑' l, X l) < ⊤ := by
  have hsum : (∑ l ∈ Finset.range k, X l) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun l hl => hprefix l (Finset.mem_range.mp hl)
  refine (ENNReal.tsum_le_of_sum_range_le (c :=
    (∑ l ∈ Finset.range k, X l) + ∑' j, X (k + j)) fun n => ?_).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hsum, htail⟩)
  rcases le_total n k with hnk | hkn
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk)
      (fun _ _ _ => bot_le)).trans le_self_add
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [Finset.sum_range_add]
    exact add_le_add_right (ENNReal.sum_le_tsum (s := Finset.range j) (f := fun i => X (k + i))) _

private theorem ae_tsum_cube_increment_finite (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam) (hα : 1 < α)
    (z : Fin d → ℤ) (k : ℕ) :
    ∀ᵐ ω ∂P, (∑' l, driftCubeNorm z k (increment bs l ω)) < ⊤ := by
  let X (l : ℕ) (ω : Ω) := driftCubeNorm z k (increment bs l ω)
  have hX (l : ℕ) : Measurable (X l) :=
    measurable_driftCubeNorm hd (measurable_increment henv.2 l) z k
  have hsum : (∫⁻ ω, ∑' j, X (k + j) ω ∂P) < ⊤ :=
    lintegral_tsum_late_lt_top hd henv hscale hA hα z k
  have hprefix : ∀ᵐ ω ∂P, ∀ l : ℕ, l < k → X l ω < ⊤ := by
    apply ae_all_iff.mpr
    intro l
    by_cases hlk : l < k
    · exact (ae_cube_increment_finite hd henv hscale hA z k l hlk.le).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hlk h).elim
  have hmeas : Measurable (fun ω => ∑' j, X (k + j) ω) := Measurable.tsum fun j => hX (k + j)
  have htail : ∀ᵐ ω ∂P, (∑' j, X (k + j) ω) < ⊤ := ae_lt_top hmeas hsum.ne
  filter_upwards [hprefix, htail] with ω hp ht
  exact tsum_lt_top_of_prefix_tail (fun l => X l ω) k hp ht

private theorem ae_tsum_centered_eLpNorm_finite (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam) (hα : 1 < α) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      (∑' l, eLpNorm (increment bs l ω) (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ k)))) < ⊤ := by
  apply ae_all_iff.mpr
  intro k
  filter_upwards [ae_tsum_cube_increment_finite hd henv hscale hA hα 0 k] with ω hω
  have hbound (l : ℕ) :
      eLpNorm (increment bs l ω) (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ k))) ≤
        ENNReal.ofReal (((3 : ℝ) ^ k) ^ (1 / 2 : ℝ)) * driftCubeNorm 0 k (increment bs l ω) := by
    have hmeas : Measurable (increment bs l ω) :=
      (measurable_increment henv.2 l).comp measurable_prodMk_left
    have hz : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
      funext i
      exact Int.cast_zero
    rw [driftCubeNorm, hz]
    exact (eLpNorm_vec_le hmeas.aestronglyMeasurable).trans_eq
      (restrict_eLpNorm_cube_eq hd 0 (R := (3 : ℝ) ^ k) (by positivity)
        (fun x => PDE.vecEuclideanNorm (increment bs l ω x)))
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

private theorem local_sum_convergence (hd : 0 < d) (ω : Ω)
    (hbs : ∀ m, Measurable (Function.uncurry (bs m))) (μ : Measure (PDE.Vec d))
    (hs : (∑' l, eLpNorm (increment bs l ω) (2 * d : ℕ) μ) < ⊤) :
    AEStronglyMeasurable (fun x => ∑' l, increment bs l ω x) μ ∧
      Tendsto (fun m => eLpNorm
        (fun x => PDE.vecEuclideanNorm (bs m ω x - ∑' l, increment bs l ω x))
        (2 * d : ℕ) μ) atTop (𝓝 0) := by
  let p : ℝ≥0∞ := (2 * d : ℕ)
  let : Fact (1 ≤ p) := ⟨exponent_one_le hd⟩
  let f (l : ℕ) := increment bs l ω
  have hf (l : ℕ) : MemLp (f l) p μ :=
    (ENNReal.le_tsum (f := fun j => eLpNorm (f j) p μ) l).trans_lt hs
  let F (l : ℕ) : Lp (PDE.Vec d) p μ := (hf l).toLp (f l)
  have hF : (∑' l, ‖F l‖ₑ) ≠ ⊤ := by
    simpa only [F, Lp.enorm_toLp] using hs.ne
  let G := ∑' l, F l
  have hG : (⇑G) =ᵐ[μ] fun x => ∑' l, f l x := by
    refine (Lp.coeFn_tsum hF).trans ?_
    filter_upwards [ae_all_iff.mpr (fun l => (hf l).coeFn_toLp)] with x hx
    exact tsum_congr hx
  have hb : AEStronglyMeasurable (fun x => ∑' l, f l x) μ :=
    (Lp.aestronglyMeasurable G).congr hG
  refine ⟨hb, ?_⟩
  let S (m : ℕ) := ∑ l ∈ Finset.range (m + 1), F l
  have hsum : Tendsto S atTop (𝓝 G) :=
    (Summable.of_enorm hF).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hS (m : ℕ) : (⇑(S m)) =ᵐ[μ] bs m ω := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun l => (hf l).coeFn_toLp)] with x hx
    change (∑ l ∈ Finset.range (m + 1), F l x) = bs m ω x
    trans ∑ l ∈ Finset.range (m + 1), f l x
    · exact Finset.sum_congr rfl fun l _ => hx l
    induction m with
    | zero => simp [f, increment]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      change bs m ω x + (bs (m + 1) ω x - bs m ω x) = _
      abel
  have hdif (m : ℕ) : (⇑(S m) - ⇑G) =ᵐ[μ] (bs m ω - fun x => ∑' l, f l x) :=
    (hS m).sub hG
  have ht : Tendsto (fun m => eLpNorm (bs m ω - fun x => ∑' l, f l x) p μ) atTop (𝓝 0) := by
    refine (tendsto_iff_edist_tendsto_0.mp hsum).congr fun m => ?_
    rw [Lp.edist_def, eLpNorm_congr_ae (hdif m)]
  have hsmall := (ENNReal.continuous_const_mul (a := ENNReal.ofReal (Real.sqrt d))
    ENNReal.ofReal_ne_top).tendsto 0 |>.comp ht
  simp only [mul_zero] at hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
    (fun _ => bot_le) (fun m => eLpNorm_euclidean_le
      (((hbs m).comp measurable_prodMk_left).aestronglyMeasurable.sub hb))

private theorem exists_triadic_side_ge (R : ℝ) : ∃ k : ℕ, R ≤ (3 : ℝ) ^ k := by
  have ht : Tendsto (fun k : ℕ => (3 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (ht.eventually (eventually_ge_atTop R)).exists

private theorem iUnion_centered_cubes :
    (⋃ k : ℕ, cube (0 : PDE.Vec d) ((3 : ℝ) ^ k)) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨k, hk⟩ := exists_triadic_side_ge (2 * ‖x‖ + 1)
  refine mem_iUnion.mpr ⟨k, ?_⟩
  apply cube_subset_cube 0 hk
  intro i _
  have hi : |x i| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm x i
  rcases abs_le.mp hi with ⟨hl, hu⟩
  change 0 - (2 * ‖x‖ + 1) / 2 < x i ∧ x i < 0 + (2 * ‖x‖ + 1) / 2
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The pointwise series represents the local (L^{2d}) limit almost surely. -/
theorem isDriftLimit_tsum (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam) (hα : 1 < α) :
    IsDriftLimit P bs (fun ω x => ∑' l, increment bs l ω x) := by
  filter_upwards [ae_tsum_centered_eLpNorm_finite hd henv hscale hA hα] with ω hω
  have hloc (k : ℕ) := local_sum_convergence hd ω henv.2 _ (hω k)
  refine ⟨?_, fun R => ?_⟩
  · have hmeas := AEStronglyMeasurable.iUnion (fun k => (hloc k).1)
    simpa only [iUnion_centered_cubes, Measure.restrict_univ] using hmeas
  · obtain ⟨k, hk⟩ := exists_triadic_side_ge R
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hloc k).2
      (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _
        (Measure.restrict_mono_set volume (cube_subset_cube 0 hk)))

private theorem ae_eq_on_cube_of_limits (hd : 0 < d)
    {f : ℕ → PDE.Vec d → PDE.Vec d} {g h : PDE.Vec d → PDE.Vec d}
    {μ : Measure (PDE.Vec d)}
    (hf : ∀ m, AEStronglyMeasurable (f m) μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ)
    (htg : Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (f m x - g x))
      (2 * d : ℕ) μ) atTop (𝓝 0))
    (hth : Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (f m x - h x))
      (2 * d : ℕ) μ) atTop (𝓝 0)) :
    g =ᵐ[μ] h := by
  let p : ℝ≥0∞ := (2 * d : ℕ)
  have h₁ : Tendsto (fun m => eLpNorm (f m - g) p μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htg (fun _ => bot_le)
      (fun m => eLpNorm_vec_le ((hf m).sub hg))
  have h₂ : Tendsto (fun m => eLpNorm (f m - h) p μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hth (fun _ => bot_le)
      (fun m => eLpNorm_vec_le ((hf m).sub hh))
  have hsum : Tendsto (fun m => eLpNorm (f m - h) p μ + eLpNorm (f m - g) p μ) atTop (𝓝 0) := by
    simpa only [add_zero] using h₂.add h₁
  have hle (m : ℕ) : eLpNorm (g - h) p μ ≤ eLpNorm (f m - h) p μ + eLpNorm (f m - g) p μ := by
    rw [show g - h = (f m - h) + -(f m - g) by abel, ← eLpNorm_neg (f m - g)]
    exact eLpNorm_add_le (exponent_one_le hd)
  have hz : eLpNorm (g - h) p μ = 0 :=
    le_antisymm (ge_of_tendsto hsum (Eventually.of_forall hle)) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff (exponent_ne_zero hd)).mp hz] with x hx
  exact sub_eq_zero.mp hx

omit [IsProbabilityMeasure P] in
/-- Two local limits agree almost everywhere in space, almost surely. -/
theorem ae_eq_of_isDriftLimit (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    {b b' : Ω → PDE.Vec d → PDE.Vec d} (hb : IsDriftLimit P bs b) (hb' : IsDriftLimit P bs b') :
    ∀ᵐ ω ∂P, b ω =ᵐ[volume] b' ω := by
  filter_upwards [hb, hb'] with ω h h'
  have hc (k : ℕ) : b ω =ᵐ[volume.restrict (cube 0 ((3 : ℝ) ^ k))] b' ω :=
    ae_eq_on_cube_of_limits hd
      (fun m => ((henv.2 m).comp measurable_prodMk_left).aestronglyMeasurable)
      h.1.restrict h'.1.restrict (h.2 _) (h'.2 _)
  have hall : ∀ᵐ x : PDE.Vec d ∂volume, ∀ k : ℕ,
      x ∈ cube 0 ((3 : ℝ) ^ k) → b ω x = b' ω x :=
    ae_all_iff.mpr fun k => (ae_restrict_iff' (isOpen_cube 0 _).measurableSet).mp (hc k)
  filter_upwards [hall] with x hx
  have hmem : x ∈ ⋃ k : ℕ, cube (0 : PDE.Vec d) ((3 : ℝ) ^ k) :=
    iUnion_centered_cubes.symm ▸ mem_univ x
  obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
  exact hx k hk

end IsotropicDrift.DriftLimit

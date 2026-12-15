/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Moments
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Foundations.CoverProb.Concentration
import IsotropicDrift.Foundations.CoverProb.LocalColours
import IsotropicDrift.Foundations.CoverProb.BlockCells
import IsotropicDrift.Foundations.CoverProb.BlockTail
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The concentration test of the cover events

Clause (c) of the events of Section 15 and its failure probability
(Section 15).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The mean of `∫_{□₀} ρ_n^e`. -/
noncomputable def cellMean (P : Measure Ω) (bad : Set Ω) (run : Run d)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (n e : ℕ) : ℝ :=
  ∫ ω, cellInt bad run a bs n e 0 ω ∂P

/-- The side `L_D = 3^{⌊(τ/2) log₃ D⌋}` (Section 15). -/
noncomputable def blockSide (τ D : ℝ) : ℕ := 3 ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊

/-- The average of `ρ_n^e` over the block `L z + L□₀`. -/
noncomputable def blockAvg (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (L n e : ℕ) (z : Fin d → ℤ) (ω : Ω) : ℝ :=
  ⨍ x in cube ((L : ℝ) • latticePoint z) (L : ℝ), regRho bad run a bs n ω x ^ e

theorem measurable_blockAvg (D : IsCoverData p kit P run a bs bad) (L n e : ℕ)
    (z : Fin d → ℤ) : Measurable (blockAvg bad run a bs L n e z) := by
  have h : StronglyMeasurable (Function.uncurry
      fun (ω : Ω) (x : PDE.Vec d) => regRho bad run a bs n ω x ^ e) :=
    ((measurable_regRho D n).pow_const e).stronglyMeasurable
  have h' := (h.integral_prod_right
    (ν := volume.restrict (cube ((L : ℝ) • latticePoint z) (L : ℝ)))).measurable
  have heq : blockAvg bad run a bs L n e z = fun ω =>
      (volume.real (cube ((L : ℝ) • latticePoint z) (L : ℝ)))⁻¹ •
        ∫ x in cube ((L : ℝ) • latticePoint z) (L : ℝ), regRho bad run a bs n ω x ^ e :=
    funext fun ω => setAverage_eq _ _ _
  rw [heq]
  exact measurable_const.mul h'

private theorem stage_exponent_pos {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (k : ℕ) : 0 < S.m k := by
  have h (n : ℕ) : 0 < S.mShifted n := by
    induction n with
    | zero => exact S.one_le_mBase
    | succ n ih =>
      rw [ScaleParameters.mShifted]
      apply Nat.ceil_pos.mpr
      have ht := K.tau_pos S.one_lt_alpha
      exact mul_pos (by positivity) (by exact_mod_cast ih)
  exact h (k + 2)

private theorem card_residue_image_le {ι : Type*} (s : Finset ι) (z : ι → Fin d → ℤ) {b : ℕ}
    (hb : 0 < b) : (s.image (fun i j => z i j % (b : ℤ))).card ≤ b ^ d := by
  classical
  let f : (Fin d → Fin b) → (Fin d → ℤ) := fun x j => (x j : ℕ)
  have hs : s.image (fun i j => z i j % (b : ℤ)) ⊆ Finset.univ.image f := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.1 hu
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hnon j : 0 ≤ z i j % (b : ℤ) := Int.emod_nonneg _ hb'.ne'
    refine mem_image.2 ⟨fun j => ⟨(z i j % (b : ℤ)).toNat, ?_⟩, mem_univ _, ?_⟩
    · have h := Int.emod_lt_of_pos (z i j) hb'
      rw [← Int.toNat_of_nonneg (hnon j)] at h
      exact_mod_cast h
    · exact funext fun j => Int.toNat_of_nonneg (hnon j)
  exact (Finset.card_le_card hs).trans <| card_image_le.trans (by simp)

/-- The moment bound for the block averages (Section 15), from the increment
estimate `hinc`. -/
theorem block_moment (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
        {p : ConstructionParams d} {kit : Kit d} {run : Run d} {bad : Set Ω},
        IsCoverData p kit P run a bs bad → Stationarity P a bs →
        ScaleDecomposition P 1 p.η p.α a bs → p.K = K → p.α = α →
        (∀ (k : ℕ) (w : Fin d → ℤ) (e : ℕ), 1 ≤ e → e ≤ 2 →
          let q : ℕ := 2 * ⌈48000 * (d : ℝ) / K.tau α ^ 2⌉₊
          let F := fun ω => ∫ x in cube (latticePoint w) 1,
            |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e|
          MemLp F q P ∧ lpNorm F q P ≤ p.S.r k ^ (K.delta1 α - K.tau α)) →
        ∀ D : ℝ, 1 ≤ D → ∀ (n e : ℕ) (z : Fin d → ℤ), 1 ≤ e → e ≤ 2 →
          let q : ℕ := 2 * ⌈48000 * (d : ℝ) / K.tau α ^ 2⌉₊
          let Z := fun ω => blockAvg bad run a bs (blockSide (K.tau α) D) n e z ω -
            cellMean P bad run a bs n e
          MemLp Z q P ∧ lpNorm Z q P ≤ C * D ^ (-3 * K.tau α ^ 2 / 8) := by
  obtain ⟨C, hC, h⟩ := CoverProb.block_concentration K hd hα
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ a bs p kit run bad Dat hstat hscale hK hα' hinc D hD n e z he he2
  subst hK hα'
  intro q Z
  set τ := p.K.tau p.α with hτ
  let L : ℕ := blockSide τ D
  obtain ⟨l, hl⟩ : Odd L := (show Odd (3 : ℕ) from ⟨1, by decide⟩).pow
  let s : Finset (Fin d → Fin (2 * l + 1)) := univ
  let z' : Fin d → ℤ := fun j => (L : ℤ) * z j
  let w : (Fin d → Fin (2 * l + 1)) → Fin d → ℤ := DriftLimit.tileCenter z' 0 l
  let c : ℕ → (Fin d → Fin (2 * l + 1)) → Fin d → ℤ :=
    fun k i j => w i j % (27 * (3 : ℤ) ^ p.S.m (k + 1))
  have hw : Function.Injective w := by
    intro i j hij
    funext k
    apply Fin.ext
    have hh := congrFun hij k
    simp only [w, DriftLimit.tileCenter, pow_zero, mul_one] at hh
    omega
  -- the local versions of the cell integrals
  choose g hg hgf using fun (k : ℕ) (v : Fin d → ℤ) => exists_local_cellInt Dat k e v
  let X : ℕ → (Fin d → Fin (2 * l + 1)) → Ω → ℝ :=
    fun k i => if k = 0 then fun _ => 1 else g k (w i)
  have hvol (v : Fin d → ℤ) : volume (cube (latticePoint v) (1 : ℝ)) = 1 := by
    rw [DriftLimit.volume_cube, ENNReal.ofReal_one, one_pow]
  have hXae (k : ℕ) (i : Fin d → Fin (2 * l + 1)) :
      X k i =ᵐ[P] cellInt bad run a bs k e (w i) := by
    filter_upwards [Dat.ae_notMem] with ω hω
    by_cases hk : k = 0
    · subst hk
      simp only [X, cellInt, regRho_zero Dat.run_spec.state_zero, one_pow, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, hvol, ENNReal.toReal_one, ite_true]
    · simp only [X, ite_eq_right hk]
      exact hgf k (w i) ω hω
  have hXlocal (k : ℕ) (i : Fin d → Fin (2 * l + 1)) :
      Measurable[fieldSigma a bs (p.S.m k) (Metric.ball (latticePoint (w i))
        (12 * p.S.r k + 1))] (X k i) := by
    by_cases hk : k = 0
    · simp only [X, ite_eq_left hk]
      exact measurable_const
    · simp only [X, ite_eq_right hk]
      exact hg k (w i)
  have hXm (k : ℕ) (i : Fin d → Fin (2 * l + 1)) : Measurable (X k i) :=
    (hXlocal k i).mono (Foundations.fieldSigma_le Dat.env _ _) le_rfl
  have hXint (k : ℕ) (i : Fin d → Fin (2 * l + 1)) : Integrable (X k i) P :=
    (integrable_cellInt Dat hd k (w i) he he2).1.congr (hXae k i).symm
  have hXmean (k : ℕ) (i : Fin d → Fin (2 * l + 1)) :
      (∫ ω, X k i ω ∂P) = cellMean P bad run a bs k e := by
    rw [integral_congr_ae (hXae k i)]
    exact integral_cellInt_eq Dat hstat k e (w i)
  have hX0 (i : Fin d → Fin (2 * l + 1)) (ω : Ω) : X 0 i ω = 1 := by
    simp only [X, ite_true]
  have hcard : (s.card : ℝ) =
      ((3 : ℝ) ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊) ^ d := by
    simp only [s, card_univ, Fintype.card_fun, Fintype.card_fin, ← hl, Nat.cast_pow, L,
      blockSide, Nat.cast_ofNat]
  have hcount (k : ℕ) : (↑(s.image (c k)).card : ℝ) ≤ (27 * p.S.r (k + 1)) ^ d := by
    have hcc := card_residue_image_le s w (b := 27 * 3 ^ p.S.m (k + 1)) (by positivity)
    have hh : (s.image (c k)).card ≤ (27 * 3 ^ p.S.m (k + 1) : ℕ) ^ d := by
      simpa only [c, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hcc
    unfold ScaleParameters.r
    exact_mod_cast hh
  have hdiff (k : ℕ) (i : Fin d → Fin (2 * l + 1)) :
      MemLp (fun ω => X (k + 1) i ω - X k i ω) q P ∧
        lpNorm (fun ω => X (k + 1) i ω - X k i ω) q P ≤
          p.S.r k ^ (p.K.delta1 p.α - τ) := by
    obtain ⟨hF, hFn⟩ := hinc k (w i) e he he2
    set F := fun ω => ∫ x in cube (latticePoint (w i)) 1,
      |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e| with hFdef
    have hm : ∀ᵐ ω ∂P, ‖X (k + 1) i ω - X k i ω‖ ≤ F ω := by
      filter_upwards [hXae (k + 1) i, hXae k i] with ω h1 h2
      rw [h1, h2]
      have hi1 := integrableOn_regRho_pow Dat (k + 1) e ω (latticePoint (w i)) 1
      have hi2 := integrableOn_regRho_pow Dat k e ω (latticePoint (w i)) 1
      unfold cellInt
      rw [← integral_sub hi1 hi2]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (μ := volume.restrict (cube (latticePoint (w i)) 1))
          (fun x => regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e)
    have hsm : AEStronglyMeasurable (fun ω => X (k + 1) i ω - X k i ω) P :=
      ((hXm _ _).sub (hXm _ _)).aestronglyMeasurable
    refine ⟨hF.mono' hsm hm, ?_⟩
    refine le_trans ?_ hFn
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono hF.ne (eLpNorm_mono_ae_real hsm hm)
  have hind (k : ℕ) (j : Fin d → ℤ) :
      iIndepFun (fun i : s.filter (fun i => c k i = j) =>
        fun ω => X (k + 1) i.val ω - X k i.val ω) P := by
    refine CoverProb.iIndepFun_block_increments hscale (p.S.m (k + 1))
      (stage_exponent_pos p.S _)
      (fun i : s.filter (fun i => c k i = j) => w i.val)
      (hw.comp Subtype.val_injective) ?_
      (fun i ω => X (k + 1) i.val ω - X k i.val ω) ?_
    · intro i i' t
      have hi := (mem_filter.1 i.property).2
      have hi' := (mem_filter.1 i'.property).2
      exact congrFun (hi.trans hi'.symm) t
    · intro i
      have hrmono : p.S.m k ≤ p.S.m (k + 1) := by
        have hτpos := p.K.tau_pos p.S.one_lt_alpha
        have h' : ∀ j, p.S.mShifted j ≤ p.S.mShifted (j + 1) := by
          intro j
          rw [ScaleParameters.mShifted]
          refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
          exact le_mul_of_one_le_left (Nat.cast_nonneg _)
            (by linarith only [hτpos])
        exact h' (k + 2)
      have hr : p.S.r k ≤ p.S.r (k + 1) := pow_le_pow_right₀ (by norm_num) hrmono
      have h2 : Measurable[fieldSigma a bs (p.S.m (k + 1))
          (Metric.ball (latticePoint (w i.val)) (12 * p.S.r (k + 1) + 1))] (X k i.val) := by
        refine (hXlocal k i.val).mono (le_trans
          (Foundations.fieldSigma_mono_scale a bs hrmono _)
          (Foundations.fieldSigma_mono_set a bs _
            (Metric.ball_subset_ball (by linarith only [hr])))) le_rfl
      change Measurable[fieldSigma a bs (p.S.m (k + 1))
        (Metric.ball (latticePoint (w i.val)) (12 * (3 : ℝ) ^ p.S.m (k + 1) + 1))]
          (fun ω => X (k + 1) i.val ω - X k i.val ω)
      exact (hXlocal (k + 1) i.val).sub h2
  have hmain := h p.S D hD s c X (fun k => cellMean P bad run a bs k e) n hcard hXm hXint
    hXmean hX0 (fun k _ => hcount k) (fun k _ i _ => (hdiff k i).1)
    (fun k _ i _ => (hdiff k i).2) (fun k _ j _ => hind k j)
  have heq : (fun ω => (∑ i ∈ s, X n i ω) / s.card - cellMean P bad run a bs n e)
      =ᵐ[P] Z := by
    have hall : ∀ᵐ ω ∂P, ∀ i, X n i ω = cellInt bad run a bs n e (w i) ω :=
      ae_all_iff.mpr fun i => hXae n i
    filter_upwards [hall] with ω hω
    have hcenter : (L : ℝ) • latticePoint z = latticePoint z' := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, latticePoint, z', Int.cast_mul, Int.cast_natCast]
    have havg : blockAvg bad run a bs L n e z ω =
        (∑ i ∈ s, cellInt bad run a bs n e (w i) ω) / s.card := by
      unfold blockAvg
      rw [hcenter]
      have hW : IntegrableOn (fun x => regRho bad run a bs n ω x ^ e)
          (cube (latticePoint z') ((2 * l + 1 : ℕ) : ℝ)) :=
        integrableOn_regRho_pow Dat n e ω _ _
      have h := CoverProb.cube_average_eq_unit_sum z' l _ hW
      have hL' : (L : ℝ) = ((2 * l + 1 : ℕ) : ℝ) := by rw [hl]
      have hs : (s.card : ℝ) = ((2 * l + 1 : ℕ) : ℝ) ^ d := by
        simp only [s, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hL', hs]
      exact h
    change _ = blockAvg bad run a bs L n e z ω - cellMean P bad run a bs n e
    rw [havg, sum_congr rfl fun i _ => hω i]
  have hnorm : lpNorm Z q P =
      lpNorm (fun ω => (∑ i ∈ s, X n i ω) / s.card - cellMean P bad run a bs n e) q P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae heq]
  exact ⟨hmain.1.ae_eq heq, hnorm.le.trans hmain.2⟩

/-- The failure of clause (c) (Section 15) for the dates in `[N₀, N₁]`. -/
def concBad (P : Measure Ω) (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (τ D : ℝ) (N₀ N₁ : ℕ) : Set Ω :=
  {ω | ∃ n ∈ Finset.Icc N₀ N₁, ∃ z : Fin d → ℤ,
    cube ((blockSide τ D : ℝ) • latticePoint z) (blockSide τ D : ℝ) ⊆ cube 0 D ∧
      ((1 / 2 : ℝ) * D ^ (-τ ^ 2 / 4) <
          |blockAvg bad run a bs (blockSide τ D) n 1 z ω - cellMean P bad run a bs n 1| ∨
        9 < blockAvg bad run a bs (blockSide τ D) n 2 z ω)}

theorem measurableSet_concBad (D : IsCoverData p kit P run a bs bad) (τ R : ℝ) (N₀ N₁ : ℕ) :
    MeasurableSet (concBad P bad run a bs τ R N₀ N₁) := by
  have heq : concBad P bad run a bs τ R N₀ N₁ =
      ⋃ n ∈ Finset.Icc N₀ N₁, ⋃ (z : Fin d → ℤ)
        (_ : cube ((blockSide τ R : ℝ) • latticePoint z) (blockSide τ R : ℝ) ⊆ cube 0 R),
        ({ω | (1 / 2 : ℝ) * R ^ (-τ ^ 2 / 4) <
            |blockAvg bad run a bs (blockSide τ R) n 1 z ω - cellMean P bad run a bs n 1|} ∪
          {ω | 9 < blockAvg bad run a bs (blockSide τ R) n 2 z ω}) := by
    ext ω
    simp only [concBad, mem_ofPred_eq, mem_iUnion, mem_union, exists_prop]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.Icc N₀ N₁).countable_toSet fun n _ => ?_
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => ?_
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_blockAvg D _ _ _ _).sub measurable_const))
  · exact measurableSet_lt measurable_const (measurable_blockAvg D _ _ _ _)

/-- A block `Lz + L□₀` inside `D□₀` has `2|z_j| + 1 ≤ D/L`. -/
private theorem block_coord_le {L D : ℝ} (hL : 0 < L) {z : Fin d → ℤ}
    (h : cube (L • latticePoint z) L ⊆ cube 0 D) (j : Fin d) :
    L * |(z j : ℝ)| + L / 2 ≤ D / 2 := by
  by_contra! hlt
  have hD : 0 < D := by
    have hc : L • latticePoint z ∈ cube (L • latticePoint z) L := fun i _ =>
      ⟨by linarith only [hL], by linarith only [hL]⟩
    have h0 := h hc j (mem_univ _)
    have h1 := h0.1
    have h2 := h0.2
    simp only [Pi.zero_apply] at h1 h2
    linarith only [h1, h2]
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : σ * (L * (z j : ℝ)) = L * |(z j : ℝ)|) :
      False := by
    let t : ℝ := max (D / 2) (L * |(z j : ℝ)|)
    have ht : t < L * |(z j : ℝ)| + L / 2 := max_lt hlt (by linarith only [hL])
    let x : PDE.Vec d := Function.update (L • latticePoint z) j (σ * t)
    have hx : x ∈ cube (L • latticePoint z) L := by
      intro i _
      change x i ∈ Set.Ioo (L * (z i : ℝ) - L / 2) (L * (z i : ℝ) + L / 2)
      by_cases hi : i = j
      · subst hi
        have hx : x i = σ * t := Function.update_self ..
        rw [hx]
        have h1 : L * |(z i : ℝ)| ≤ t := le_max_right _ _
        rcases hσ with rfl | rfl
        · exact ⟨by linarith only [h1, hs, hL], by linarith only [ht, hs]⟩
        · exact ⟨by linarith only [ht, hs], by linarith only [h1, hs, hL]⟩
      · have hx : x i = L * (z i : ℝ) := Function.update_of_ne hi ..
        rw [hx]
        exact ⟨by linarith only [hL], by linarith only [hL]⟩
    have h0 := h hx j (mem_univ _)
    have hx' : x j = σ * t := Function.update_self ..
    have h1 := h0.1
    have h2 := h0.2
    simp only [Pi.zero_apply, hx'] at h1 h2
    have h3 : D / 2 ≤ t := le_max_left _ _
    rcases hσ with rfl | rfl
    · linarith only [h2, h3]
    · linarith only [h1, h3]
  rcases le_total 0 (z j : ℝ) with hz | hz
  · exact key 1 (Or.inl rfl) (by rw [abs_of_nonneg hz, one_mul])
  · exact key (-1) (Or.inr rfl) (by rw [abs_of_nonpos hz]; ring)

private theorem block_indices (hd : 0 < d) {L : ℕ} (hL : 1 ≤ L) {D : ℝ} (hD : 1 ≤ D) :
    ∃ s : Finset (Fin d → ℤ), (s.card : ℝ) ≤ D ^ d ∧
      ∀ z : Fin d → ℤ, cube ((L : ℝ) • latticePoint z) (L : ℝ) ⊆ cube 0 D → z ∈ s := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hL'
  by_cases hLD : (L : ℝ) ≤ D
  swap
  · refine ⟨∅, by simp [pow_nonneg (zero_le_one.trans hD)], fun z hz => ?_⟩
    have h := block_coord_le hLpos hz ⟨0, hd⟩
    have h0 := mul_nonneg hLpos.le (abs_nonneg (z ⟨0, hd⟩ : ℝ))
    exact absurd (show (L : ℝ) ≤ D by linarith only [h, h0]) hLD
  let M : ℤ := ⌊(D / L - 1) / 2⌋
  have hM : 0 ≤ M := by
    refine Int.floor_nonneg.mpr (div_nonneg ?_ (by norm_num))
    have : 1 ≤ D / L := (one_le_div hLpos).mpr hLD
    linarith only [this]
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-M) M, ?_, fun z hz => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have hcard : ((Finset.Icc (-M) M).card : ℤ) = 2 * M + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      ring
    have hcard' : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
      exact_mod_cast hcard
    have hfl : (M : ℝ) ≤ (D / L - 1) / 2 := Int.floor_le _
    have hDL : D / L ≤ D := div_le_self (zero_le_one.trans hD) hL'
    rw [hcard']
    linarith only [hfl, hDL]
  · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have h := block_coord_le hLpos hz j
    have h' : |(z j : ℝ)| ≤ (D / L - 1) / 2 := by
      have h2 : |(z j : ℝ)| + 1 / 2 ≤ D / L / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        linarith only [h]
      linarith only [h2]
    have habs : |z j| ≤ M := Int.le_floor.mpr (by rwa [Int.cast_abs])
    exact abs_le.mp habs

/-- The probability that clause (c) fails (Section 15). -/
theorem measure_concBad_le (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
        {p : ConstructionParams d} {kit : Kit d} {run : Run d} {bad : Set Ω},
        IsCoverData p kit P run a bs bad → Stationarity P a bs →
        ScaleDecomposition P 1 p.η p.α a bs → p.K = K → p.α = α →
        (∀ (k : ℕ) (w : Fin d → ℤ) (e : ℕ), 1 ≤ e → e ≤ 2 →
          let q : ℕ := 2 * ⌈48000 * (d : ℝ) / K.tau α ^ 2⌉₊
          let F := fun ω => ∫ x in cube (latticePoint w) 1,
            |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e|
          MemLp F q P ∧ lpNorm F q P ≤ p.S.r k ^ (K.delta1 α - K.tau α)) →
        ∀ D : ℝ, 1 ≤ D → ∀ N₀ N₁ : ℕ, N₁ ≤ N₀ + 1 →
          P (concBad P bad run a bs (K.tau α) D N₀ N₁) ≤
            ENNReal.ofReal (B * D ^ (-(11999 * d : ℝ))) := by
  obtain ⟨C, hC, hmom⟩ := block_moment hd K hα
  obtain ⟨B, hB, htail⟩ := CoverProb.measure_block_tests_fail K hd hα C hC
  refine ⟨B, hB, ?_⟩
  intro Ω _ P _ a bs p kit run bad Dat hstat hscale hK hα' hinc D hD N₀ N₁ hN
  classical
  set τ := K.tau α with hτ
  set L := blockSide τ D with hLdef
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨sz, hsz, hmem⟩ := block_indices (d := d) (by omega) hL hD
  let s : Finset (ℕ × (Fin d → ℤ)) := (Finset.Icc N₀ N₁) ×ˢ sz
  have hcard : (s.card : ℝ) ≤ 2 * D ^ d := by
    have hc : (Finset.Icc N₀ N₁).card ≤ 2 := by
      rw [Nat.card_Icc]
      omega
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hc) hsz (Nat.cast_nonneg _) (by norm_num)
  have h := htail (P := P) D hD s
    (fun i => blockAvg bad run a bs L i.1 1 i.2)
    (fun i => blockAvg bad run a bs L i.1 2 i.2)
    (fun i => cellMean P bad run a bs i.1 1) (fun i => cellMean P bad run a bs i.1 2) hcard
    (fun i _ => (integrable_cellInt Dat hd i.1 0 (by norm_num) le_rfl).2)
    (fun i _ => ⟨(hmom Dat hstat hscale hK hα' hinc D hD i.1 1 i.2 le_rfl (by norm_num)).1,
      (hmom Dat hstat hscale hK hα' hinc D hD i.1 2 i.2 (by norm_num) le_rfl).1⟩)
    (fun i _ => ⟨(hmom Dat hstat hscale hK hα' hinc D hD i.1 1 i.2 le_rfl (by norm_num)).2,
      (hmom Dat hstat hscale hK hα' hinc D hD i.1 2 i.2 (by norm_num) le_rfl).2⟩)
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨n, hn, z, hz, hbad⟩ := hω
  refine mem_iUnion.mpr ⟨(n, z), mem_iUnion.mpr ⟨?_, hbad⟩⟩
  exact Finset.mem_product.mpr ⟨hn, hmem z hz⟩

end IsotropicDrift.Cover

end

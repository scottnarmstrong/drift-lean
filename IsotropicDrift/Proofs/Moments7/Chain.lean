/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.Moments1.StageProduct
public import IsotropicDrift.Proofs.Moments2.Marks
public import IsotropicDrift.Proofs.Moments7.DriftSummands
import IsotropicDrift.Proofs.Moments2.MarkBound
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Steps 7–9 for the construction: e.mom.chain (Section 14)

For the run of the construction, `b = k + 5`, `I = k + 1 = b - 4`, the comparison records have
their top cubes in `mom7Top p k z`, `J_q` is the mark `momMarked`, and `Φ` is `mom7Phi` of the
realized fields. `mom7_chain` gives, for large base scale and small `η`:

* `∑_Π ν(Π) ≤ (3r_b)^{d+1}`;
* the exponential bound of Step 8 for every record;
* measurability of `Y_b` and `(E Y_b²)^{1/2} ≤ r_{b-9}^{Υδ₁/8}`;
* `(M/H)^Υ ≤ Y_b` wherever some record satisfies the outputs of Steps 5 and 6: the visit count
  e.mom.count, the charging of the paper and the cost e.mom.cost.

The only hypotheses beyond the induction are the `Γ₁` bounds of the drift summands
(e.mom.sizes and the paragraph after it). `mom7_hit_chain` puts the conclusion in the form used by
the last-hit decomposition of Step 1.
-/

public section

open MeasureTheory Filter Set Finset PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Moments7

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The top cubes of Step 2 at `z`, for `b = k + 5`: centre in `r_{b-5}ℤ^d` within `4 r_b` of `z`,
side `(2M+1) r_{b-5}` with `10⁴√d ≤ 2M+1 ≤ L_{b-5}`. -/
@[expose] noncomputable def mom7Top (p : ConstructionParams d) (k : ℕ) (z : Fin d → ℤ) :
    Finset ((Fin d → ℤ) × ℕ) :=
  mom7TopSet (latticePoint z) (p.S.r k) (p.S.r (k + 5)) (10 ^ 4 * Real.sqrt d) (mom7L p.S k)

/-- The comparison records at `z` for `b = k + 5`. -/
abbrev Mom7Rec (p : ConstructionParams d) (k : ℕ) (z : Fin d → ℤ) : Type :=
  Mom7Record (mom7L p.S) k (mom7Top p k z)

/-- `∑_{h<I} B_h` of the record `Π` at the realization. -/
@[expose] noncomputable def mom7B (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    {k : ℕ} {z : Fin d → ℤ} {Ω : Type} (X : Ω → Realization d) (rec : Mom7Rec p k z) (ω : Ω) :
    ℝ :=
  (mom7MarkSum rec (fun h q => momMarked p kit run h q (X ω)) : ℝ)

/-- `Φ` of the record `Π` at the realization. -/
@[expose] noncomputable def mom7F (p : ConstructionParams d) (CS CT : ℝ)
    {k : ℕ} {z : Fin d → ℤ} {Ω : Type} (X : Ω → Realization d) (rec : Mom7Rec p k z) (ω : Ω) :
    ℝ :=
  mom7Phi p.S CS CT rec (X ω)

/-- The random variable `Y_b` of the construction, `b = k + 5`. -/
@[expose] noncomputable def mom7Yb (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (CS CT : ℝ) (k : ℕ) (z : Fin d → ℤ) {Ω : Type} (X : Ω → Realization d) : Ω → ℝ≥0∞ :=
  mom7Y (L := mom7L p.S) (k := k) (T := mom7Top p k z) (p.K.upsilon p.α) CS (p.S.r (k + 5))
    (mom7B p kit run X) (mom7F p CS CT X)

/-- **e.mom.chain, Steps 7–9** (Section 14), `b = k + 5`, `I = k + 1`.

`C_S, C_T ≥ 1` depend only on `d`; `C_σ` is the constant of e.mom.sizes. The `Γ₁` hypotheses are
the printed bounds: the summands of `μ̄_i X_i` (`1 ≤ i < I`) are `O_{Γ₁}(C_σ η r_{i-1}^{-15τ})`,
the five root summands are `O_{Γ₁}(C_σ η r_{I-1}^{-15τ})`, and the base summands, with their
factor `C_S`, are `O_{Γ₁}(C_σ η r_0)`. -/
theorem mom7_chain (hd : 3 ≤ d) {CS CT Cσ : ℝ} (hCS : 1 ≤ CS) (hCσ : 0 < Cσ) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
      -- the Γ₁ bounds of the drift summands
      (∀ rec : Mom7Rec p k z,
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftCell p.S CS CT i U (X ω)))
            (mom7Sigma p.S Cσ p.η i)) ∧
        (∀ u ∈ mom7Cubes rec 0,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftBase p.S CS u (X ω)))
            (mom7Sigma p.S Cσ p.η 0)) ∧
        (∀ j ∈ Finset.Icc k (k + 4),
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftRoot p.S CS CT rec j (X ω)))
            (mom7Sigma p.S Cσ p.η (k + 1)))) →
      -- Step 7: the weights
      (∑' rec : Mom7Rec p k z, ENNReal.ofReal (mom7Nu rec) ≤
        ENNReal.ofReal ((3 * p.S.r (k + 5)) ^ (d + 1))) ∧
      -- Step 8: the exponential bound
      (∀ rec : Mom7Rec p k z,
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          (2 * mom7A' d (p.K.upsilon p.α) CS * mom7B p kit run X rec ω +
            2 * (p.K.upsilon p.α : ℝ) * mom7F p CS CT X rec ω)) ∂P ≤
          ENNReal.ofReal (Real.exp ((1 + (mom7Count rec : ℝ)) / 100))) ∧
      -- Step 9: measurability and the second moment
      AEMeasurable (mom7Yb p kit run CS CT k z X) P ∧
      (∫⁻ ω, mom7Yb p kit run CS CT k z X ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (p.S.r (k - 4) ^
          ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) ∧
      -- Step 9: the realized record dominates
      (∀ (ω : Ω) (M H : ℝ), 0 < M → 0 < H → ∀ (rec : Mom7Rec p k z)
        (dense : ℕ → (Fin d → ℤ) → Prop)
        (start : ℕ → (Fin d → ℤ) → Fin 2 → Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)),
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ a, mom7Leg rec i U a ≠ none →
          ¬ dense i U → ∀ i' V e, start i U a = Sum.inr (i', V, e) →
            i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec i' ∧ dense i' V) →
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ U' ∈ mom7Cubes rec i, ∀ a a',
          mom7Leg rec i U a ≠ none → mom7Leg rec i U' a' ≠ none → ¬ dense i U →
            ¬ dense i U' → start i U a = start i U' a' → U = U' ∧ a = a') →
        (∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes rec i, dense i V →
          (mom7L p.S (i - 1) : ℝ) / (100 * Real.sqrt d) <
            mom7CubeMarks rec (fun h q => momMarked p kit run h q (X ω)) i V) →
        (mom7LegTotal rec : ℝ) ≤
          2 * ((k + 1 : ℕ) : ℝ) + mom7C1 d * mom7B p kit run X rec ω →
        Real.log (M / H) ≤ CS * mom7Count rec + 5 ^ d * CS * mom7B p kit run X rec ω +
          mom7F p CS CT X rec ω →
        ENNReal.ofReal M ^ (p.K.upsilon p.α : ℝ) ≤
          ENNReal.ofReal H ^ (p.K.upsilon p.α : ℝ) * mom7Yb p kit run CS CT k z X ω) := by
  have hmb := mom_mark_bound hd
  intro κ
  specialize hmb κ
  refine eventuallyDim_mono (fun K E hmb α hα hαd => ?_) hmb
  have hτ := mom_tau_pos K hα
  obtain ⟨hδ1, hU⟩ := mom7_upsilon_delta1 K hd hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set Υ : ℝ := (K.upsilon α : ℝ) with hΥ
  have hΥ0 : 0 < Υ := by
    have h : 0 < Υ * K.delta1 α := lt_of_lt_of_le (by positivity) hU
    exact pos_of_mul_pos_left h hδ1.le
  have hA' := mom7_A'_pos d hΥ0 hCS
  obtain ⟨N1, h1⟩ := mom7_scale_dense K hd hα
  obtain ⟨N2, h2⟩ := mom7_scale_region K hd hα
  obtain ⟨N3, h3⟩ := mom7_scale_theta K hd hα hA'.le
  obtain ⟨N4, h4⟩ := mom7_scale_sum (α := α) K (show 0 < 15 * K.tau α by positivity)
  obtain ⟨N5, h5⟩ := mom7_scale_chain K hd hα (mom7A Υ CS)
  have e1 := hmb α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop (max N1 (max N2 (max N3 (max N4 (max N5 1)))))]
    with m a1 hm
  simp only [max_le_iff] at hm
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := hm
  set S₀ : ScaleParameters K α := ⟨hα, m, hm6⟩ with hS₀
  have heta := mom7_eta_small S₀ hCσ hΥ0.le (h4 S₀ hm4) d
  filter_upwards [a1, heta, self_mem_nhdsWithin] with η b1 b2 (hη : 0 < η)
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit run k hk hrun hIH z hΓ
  have hSS : S = S₀ := by
    obtain ⟨_, mB, _⟩ := S
    change mB = m at hS
    subst hS
    rfl
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hmark := b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2 e3 e4 e5 kit hkit run
  have hreal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) :=
    ae_realize_mem hd hα hη e1' e3 e4
  have hS1 : N1 ≤ S.mBase := hS ▸ hm1
  have hS2 : N2 ≤ S.mBase := hS ▸ hm2
  have hS3 : N3 ≤ S.mBase := hS ▸ hm3
  have hS5 : N5 ≤ S.mBase := hS ▸ hm5
  have hσ := b2 k
  rw [← hSS] at hσ
  obtain ⟨hσpos, hσsmall, hσW⟩ := hσ
  have hL : ∀ j < k, 1 ≤ mom7L S j := fun j _ => mom7_one_le_L S j
  have hrk := mom7_three_le_r S k
  have hrb := mom7_three_le_r S (k + 5)
  have hLr : (mom7L S k : ℝ) * S.r k ≤ S.r (k + 5) := by
    rw [mom7_L_mul]
    exact hierarchy_radius_mono S (by omega)
  have htopM (rec : Mom7Rec p k z) : 2 * rec.1.1.2 + 1 ≤ mom7L S k := by
    have h := rec.1.2
    exact ((mom7_mem_topSet (hierarchy_radius_pos S k)).1 h).2.2
  -- Step 7
  have hweights : ∑' rec : Mom7Rec p k z, ENNReal.ofReal (mom7Nu rec) ≤
      ENNReal.ofReal ((3 * S.r (k + 5)) ^ (d + 1)) := by
    refine mom7_nu_tsum_le hL hrk (le_trans (by norm_num) hrb) ?_
    have h : (mom7L S k : ℝ) ≤ (mom7L S k : ℝ) * S.r k :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (le_trans (by norm_num) hrk)
    have h0 := hierarchy_radius_pos S (k + 5)
    linarith only [h, hLr, h0]
  -- the marks
  have hloc (h : ℕ) (hh : h ≤ k) (q : Fin d → ℤ) :
      (∃ E' : Set Ω, MeasurableSet[fieldSigma a bs (S.m h)
          (cube ((3 : ℝ) ^ S.m h • latticePoint q) (65 * (3 : ℝ) ^ S.m h))] E' ∧
          {ω | momMarked p kit run h q (realize a bs ω)} =ᵐ[P] E') ∧
        P {ω | momMarked p kit run h q (realize a bs ω)} ≤
          ENNReal.ofReal (((3 : ℝ) ^ S.m h) ^ (-(Υ * K.delta1 α / 2))) := by
    obtain ⟨hm, hP⟩ := hmark h (hrun.restrict hh) (fun i hi => hIH i (hi.trans hh)) q
    refine ⟨?_, hP⟩
    exact exists_fieldSigma_event (S.m h) _ hreal
      (E := {ω | momMarked p kit run h q ω}) hm
  have hBm (rec : Mom7Rec p k z) :
      AEMeasurable (mom7B p kit run (realize a bs) rec) P := by
    classical
    have heq : mom7B p kit run (realize a bs) rec = fun ω =>
        ∑ h ∈ Finset.range (k + 1), ∑ q ∈ mom7Region rec h,
          ({ω | momMarked p kit run h q (realize a bs ω)} : Set Ω).indicator
            (fun _ => (1 : ℝ)) ω := by
      funext ω
      have := mom7_markSum_eq rec (fun h q ω => momMarked p kit run h q (realize a bs ω)) 1 ω
      rwa [one_mul] at this
    rw [heq]
    refine Finset.aemeasurable_fun_sum _ fun h hh => Finset.aemeasurable_fun_sum _ fun q _ => ?_
    obtain ⟨⟨E', hE', he⟩, _⟩ := hloc h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)) q
    exact aemeasurable_const.indicator₀
      ((Foundations.fieldSigma_le e1' _ _ _ hE').nullMeasurableSet.congr he.symm)
  -- the drift
  have hd' : 0 < d := by omega
  have hmeas (x : Vec d) (s : ℝ) (j : ℕ) :
      Measurable fun ω => mom7Norm x s (mom7Delta S (realize a bs ω) j) := by
    have h := mom7_measurable_norm hd' e1' x s 1 (S.m j) (S.m (j + 1))
    simp only [one_smul] at h
    exact h
  have hbasem (x : Vec d) (s : ℝ) :
      Measurable fun ω => mom7Norm x s ((realize a bs ω).b (S.m 0)) := by
    have h := mom7_measurable_norm hd' e1' x s 0 (S.m 0) (S.m 0)
    simp only [zero_smul, sub_zero] at h
    exact h
  have hrootm (rec : Mom7Rec p k z) (j : ℕ) :
      Measurable fun ω => mom7DriftRoot S CS CT rec j (realize a bs ω) :=
    (hmeas _ _ j).const_mul _
  have hFm (rec : Mom7Rec p k z) :
      AEMeasurable (mom7F p CS CT (realize a bs) rec) P := by
    refine Measurable.aemeasurable ?_
    refine ((Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun U _ => ?_).add
        (Finset.measurable_fun_sum _ fun j _ => hrootm rec j)).add
      (Finset.measurable_fun_sum _ fun u _ => (hbasem _ _).const_mul _)
    exact (hmeas _ _ _).const_mul _
  -- Step 8
  have hexp (rec : Mom7Rec p k z) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (2 * mom7A' d Υ CS * mom7B p kit run (realize a bs) rec ω +
          2 * Υ * mom7F p CS CT (realize a bs) rec ω)) ∂P ≤
        ENNReal.ofReal (Real.exp ((1 + (mom7Count rec : ℝ)) / 100)) := by
    obtain ⟨hΓc, hΓb, hΓr⟩ := hΓ rec
    refine mom7_exponential_bound (P := P) e1' e4 rec S.m
      (fun h q ω => momMarked p kit run h q (realize a bs ω))
      (fun i U ω => mom7DriftCell S CS CT i U (realize a bs ω))
      (fun j ω => mom7DriftRoot S CS CT rec j (realize a bs ω))
      (fun u ω => mom7DriftBase S CS u (realize a bs ω))
      (mom7Sigma S Cσ η) (p := Υ) (δ := K.delta1 α) hΥ0 hδ1 hA'
      (fun h hh q _ => (hloc h hh q).1) (fun h hh q _ => (hloc h hh q).2)
      (fun i hi1 hik U hU => ⟨?_, hΓc i hi1 hik U hU⟩) (fun u hu => ⟨?_, hΓb u hu⟩)
      (fun j hj => ⟨(hrootm rec j).aemeasurable, hΓr j hj⟩)
      (fun h _ => by have := mom7_m_lower S h; omega)
      (mom7L S) (fun h hh => ?_) (fun h _ => h2 S hS2 h) (h3 S hS3 (k + 1))
      hσpos hσsmall hσW
    · have hmm : S.m (i - 1) ≤ S.m i := by
        have h := hierarchy_radius_mono S (Nat.sub_le i 1)
        exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h
      have h := mom7_norm_local (P := P) (a := a) (bs := bs) hd' hreal hmm
        (S.r i • latticePoint U) (4 * S.r i) 1 (mom7MuBar S CS CT i * S.r i)
      simp only [one_smul] at h
      have e : S.m (i - 1 + 1) = S.m i := by rw [Nat.sub_add_cancel hi1]
      unfold mom7DriftCell mom7Delta
      rw [e]
      exact h
    · have h := mom7_norm_local (P := P) (a := a) (bs := bs) hd' hreal (le_refl (S.m 0))
        (S.r 0 • latticePoint u) (4 * S.r 0) 0 (CS * S.r 0)
      simp only [zero_smul, sub_zero] at h
      exact h
    · rcases eq_or_lt_of_le hh with rfl | hlt
      · simp only [mom7Ratio, ite_true]
        exact htopM rec
      · have hne : h + 1 ≠ k + 1 := by omega
        simp only [mom7Ratio, ite_eq_right hne, Nat.add_sub_cancel]
        exact le_rfl
  refine ⟨hweights, hexp, mom7_aemeasurable_Y _ _ _ hBm hFm, ?_, ?_⟩
  · exact mom7_second_moment (P := P) (δ := K.delta1 α) (hierarchy_radius_pos S _)
      (hierarchy_radius_pos S _) hBm hFm hexp hweights (h5 S hS5 k hk)
  · intro ω M H hM hH rec dense start hstart hinj hdense hvisits hcost
    have hnu : 0 < mom7Nu rec := mom7_nu_pos rec hL
    have hlevel : ((k + 1 : ℕ) : ℝ) ≤ Real.log (S.r (k + 5)) := by
      refine le_trans ?_ (mom7_m_le_log S _)
      have := mom7_m_lower S (k + 5)
      exact_mod_cast (show k + 1 ≤ S.m (k + 5) by omega)
    have htop : (2 * (rec.1.1.2 : ℝ) + 1) * S.r k ≤ S.r (k + 5) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (hierarchy_radius_pos S k).le) hLr
      exact_mod_cast htopM rec
    have hweight := mom7_nu_log_le rec (fun h q => momMarked p kit run h q (realize a bs ω))
      S.r (S.r (k + 5)) (hierarchy_radius_pos S) (hierarchy_radius_one_le S 0) hL
      (fun j _ => mom7_L_mul S j) (hierarchy_radius_one_le S _) hlevel htop
      (fun i hi _ => h1 S hS1 i hi) dense start hstart hinj hdense hvisits
    have hcount : (mom7Count rec : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 +
        mom7C1 d * mom7B p kit run (realize a bs) rec ω := by
      have h : (mom7Count rec : ℝ) ≤ 1 + mom7LegTotal rec := by
        exact_mod_cast mom7_count_le_legTotal rec
      linarith only [h, hvisits]
    exact mom7_pow_le_Y hΥ0.le hCS ω hM hH rec hnu hcount hweight hcost

/-- **e.mom.chain** in the form used by the last-hit decomposition of Step 1
(`last_hit_density_moment`): if almost every realization in `E_b` has a realized record, with the
outputs of Steps 5 and 6, then there is a measurable `Y_b` with
`1_{E_b} M_b^Υ ≤ 2^Υ H₀^{Υ N^{core}} Y_b` everywhere and `(E Y_b²)^{1/2} ≤ r_{b-9}^{Υδ₁/8}`.
Here `H₀ = 2 C_shell`. -/
theorem mom7_hit_chain (hd : 3 ≤ d) {CS CT Cσ : ℝ} (hCS : 1 ≤ CS) (hCσ : 0 < Cσ) :
    ForConstructionsK fun p kit Ω _ P X => ∀ run : Run d,
      ∀ k : ℕ, 4 ≤ k → IsRunUpTo p kit P X run k →
      (∀ i ≤ k, InductionHypothesis p kit P X run i) →
      ∀ z : Fin d → ℤ,
      -- the Γ₁ bounds of the drift summands
      (∀ rec : Mom7Rec p k z,
        (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftCell p.S CS CT i U (X ω)))
            (mom7Sigma p.S Cσ p.η i)) ∧
        (∀ u ∈ mom7Cubes rec 0,
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftBase p.S CS u (X ω)))
            (mom7Sigma p.S Cσ p.η 0)) ∧
        (∀ j ∈ Finset.Icc k (k + 4),
          IsBigOGammaOne P (fun ω => ENNReal.ofReal (mom7DriftRoot p.S CS CT rec j (X ω)))
            (mom7Sigma p.S Cσ p.η (k + 1)))) →
      -- the realized record of Steps 5 and 6 on `E_b`
      (∀ ω, InRealizationSpace p.Lam (X ω) → X ω ∈ coreHitEvent p kit run (k + 5) z →
        ∃ M : ℝ, 0 < M ∧
          Moments1.sup_osc (closure (cube (latticePoint z) 1))
            (fun x => (run.state (k + 5) (X ω)).fields.rho x) = ENNReal.ofReal M ∧
          ∃ (rec : Mom7Rec p k z) (dense : ℕ → (Fin d → ℤ) → Prop)
            (start : ℕ → (Fin d → ℤ) → Fin 2 → Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)),
            (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ a, mom7Leg rec i U a ≠ none →
              ¬ dense i U → ∀ i' V e, start i U a = Sum.inr (i', V, e) →
                i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec i' ∧ dense i' V) ∧
            (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec i, ∀ U' ∈ mom7Cubes rec i, ∀ a a',
              mom7Leg rec i U a ≠ none → mom7Leg rec i U' a' ≠ none → ¬ dense i U →
                ¬ dense i U' → start i U a = start i U' a' → U = U' ∧ a = a') ∧
            (∀ i, 1 ≤ i → i ≤ k → ∀ V ∈ mom7Cubes rec i, dense i V →
              (mom7L p.S (i - 1) : ℝ) / (100 * Real.sqrt d) <
                mom7CubeMarks rec (fun h q => momMarked p kit run h q (X ω)) i V) ∧
            (mom7LegTotal rec : ℝ) ≤
              2 * ((k + 1 : ℕ) : ℝ) + mom7C1 d * mom7B p kit run X rec ω ∧
            Real.log (M / (2 * (2 * p.K.cShell) ^ contactCores p kit run (k + 5) z (X ω))) ≤
              CS * mom7Count rec + 5 ^ d * CS * mom7B p kit run X rec ω +
                mom7F p CS CT X rec ω) →
      ∃ Y : Ω → ℝ≥0∞, AEMeasurable Y P ∧
        (∀ ω, (X ⁻¹' coreHitEvent p kit run (k + 5) z).indicator
            (fun ω => Moments1.sup_osc (closure (cube (latticePoint z) 1))
              (fun x => (run.state (k + 5) (X ω)).fields.rho x) ^
                (p.K.upsilon p.α : ℝ)) ω ≤
          (2 : ℝ≥0∞) ^ (p.K.upsilon p.α : ℝ) * ENNReal.ofReal ((2 * p.K.cShell) ^
            ((p.K.upsilon p.α : ℝ) *
              (contactCores p kit run (k + 5) z (X ω) : ℝ))) * Y ω) ∧
        (∫⁻ ω, Y ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (p.S.r (k + 5 - 9) ^
            ((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)) := by
  have hmain := mom7_chain (CT := CT) hd hCS hCσ
  intro κ
  specialize hmain κ
  refine eventuallyDim_mono (fun K E hmain α hα hαd => ?_) hmain
  have e1 := hmain α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1] with m a1
  filter_upwards [a1, self_mem_nhdsWithin] with η b1 (hη : 0 < η)
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit run k hk hrun hIH z hΓ hrec
  classical
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  obtain ⟨_, _, hYm, hY2, hdom⟩ :=
    b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2 e3 e4 e5 kit hkit run k hk hrun hIH z hΓ
  have hreal : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω) :=
    ae_realize_mem hd hα hη e1' e3 e4
  set Y₀ := mom7Yb p kit run CS CT k z (realize a bs) with hY₀
  set Y : Ω → ℝ≥0∞ := fun ω =>
    if InRealizationSpace Lam (realize a bs ω) then Y₀ ω else ⊤ with hY
  have hae : Y =ᵐ[P] Y₀ := hreal.mono fun ω h => ite_eq_left h
  have hH0 : 0 < 2 * K.cShell := by linarith only [K.two_le_cShell]
  refine ⟨Y, hYm.congr hae.symm, fun ω => ?_, ?_⟩
  · by_cases hE : ω ∈ (realize a bs) ⁻¹' coreHitEvent p kit run (k + 5) z
    swap
    · rw [indicator_of_notMem hE]
      exact bot_le
    rw [indicator_of_mem hE]
    set N := contactCores p kit run (k + 5) z (realize a bs ω) with hN
    have h2 : (2 : ℝ≥0∞) ^ (K.upsilon α : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have h3 : ENNReal.ofReal ((2 * K.cShell) ^ ((K.upsilon α : ℝ) * (N : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hH0 _)).ne'
    by_cases hr : InRealizationSpace Lam (realize a bs ω)
    swap
    · have : Y ω = ⊤ := ite_eq_right hr
      rw [this, ENNReal.mul_top (mul_ne_zero h2 h3)]
      exact le_top
    obtain ⟨M, hM, hMeq, rec, dense, start, c1, c2, c3, c4, c5⟩ := hrec ω hr hE
    have hHpos : 0 < 2 * (2 * K.cShell) ^ N := mul_pos two_pos (pow_pos hH0 _)
    have h := hdom ω M (2 * (2 * K.cShell) ^ N) hM hHpos rec dense start c1 c2 c3 c4 c5
    have hYω : Y ω = Y₀ ω := ite_eq_left hr
    have hH : ENNReal.ofReal (2 * (2 * K.cShell) ^ N) ^ (K.upsilon α : ℝ) =
        (2 : ℝ≥0∞) ^ (K.upsilon α : ℝ) *
          ENNReal.ofReal ((2 * K.cShell) ^ ((K.upsilon α : ℝ) * (N : ℝ))) := by
      rw [ENNReal.ofReal_mul zero_le_two,
        ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg _), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_rpow_of_pos (pow_pos hH0 _), ← Real.rpow_natCast_mul hH0.le,
        mul_comm (N : ℝ)]
    change Moments1.sup_osc _ _ ^ (K.upsilon α : ℝ) ≤ _
    rw [hMeq, hYω, ← hH]
    exact h
  · have h : ∫⁻ ω, Y ω ^ (2 : ℝ) ∂P = ∫⁻ ω, Y₀ ω ^ (2 : ℝ) ∂P :=
      lintegral_congr_ae (hae.mono fun ω h => by
        change Y ω ^ (2 : ℝ) = Y₀ ω ^ (2 : ℝ)
        rw [h])
    rw [h, show k + 5 - 9 = k - 4 by omega]
    exact hY2

end IsotropicDrift.Moments7

end

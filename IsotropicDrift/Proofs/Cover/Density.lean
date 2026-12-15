/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.Cover.Environment
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ProbIndep.FieldSigma

/-!
# The densities of the stages on the environment

Off a measurable null set `bad` the environment lies in the realization space, and the density
`ρ_n` of stage `n` (set equal to one on `bad`) is a jointly measurable positive continuous field
whose values on an open set `U` agree there with functions measurable for `F_{m_n}(U^{(12r_n)})`
(H1, Section 3; Section 15).
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

open Classical in
/-- The density of stage `n`, set equal to one on the exceptional set. -/
noncomputable def regRho (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (n : ℕ) (ω : Ω) (x : PDE.Vec d) : ℝ :=
  if ω ∈ bad then 1 else (run.state n (realize a bs ω)).fields.rho x

omit [MeasurableSpace Ω] in
theorem regRho_of_notMem {bad : Set Ω} {run : Run d} {n : ℕ} {ω : Ω} (h : ω ∉ bad)
    (x : PDE.Vec d) :
    regRho bad run a bs n ω x = (run.state n (realize a bs ω)).fields.rho x := by
  simp only [regRho, ite_eq_right h]

omit [MeasurableSpace Ω] in
theorem regRho_of_mem {bad : Set Ω} {run : Run d} {n : ℕ} {ω : Ω} (h : ω ∈ bad)
    (x : PDE.Vec d) : regRho bad run a bs n ω x = 1 := by
  simp only [regRho, ite_eq_left h]

/-- The data of one construction on `(Ω, P)`: a run satisfying `𝒮(n)` for all `n`, and a
measurable set off which the environment lies in the realization space. -/
structure IsCoverData (p : ConstructionParams d) (kit : Kit d) (P : Measure Ω) (run : Run d)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (bad : Set Ω) :
    Prop where
  env : IsRandomEnvironment a bs
  run_spec : IsRun p kit P (realize a bs) run
  induction_spec : ∀ n, InductionHypothesis p kit P (realize a bs) run n
  bad_meas : MeasurableSet bad
  bad_null : P bad = 0
  good_space : ∀ ω ∉ bad, InRealizationSpace p.Lam (realize a bs ω)

variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

theorem IsCoverData.ae_notMem (D : IsCoverData p kit P run a bs bad) : ∀ᵐ ω ∂P, ω ∉ bad :=
  measure_eq_zero_iff_ae_notMem.mp D.bad_null

theorem continuous_regRho (D : IsCoverData p kit P run a bs bad) (n : ℕ) (ω : Ω) :
    Continuous (regRho bad run a bs n ω) := by
  by_cases h : ω ∈ bad
  · rw [show regRho bad run a bs n ω = fun _ => 1 from funext (regRho_of_mem h)]
    exact continuous_const
  · rw [show regRho bad run a bs n ω = (run.state n (realize a bs ω)).fields.rho from
      funext (regRho_of_notMem h)]
    exact (D.run_spec.representative n (realize a bs ω)).1.1

theorem regRho_pos (D : IsCoverData p kit P run a bs bad) (n : ℕ) (ω : Ω) (x : PDE.Vec d) :
    0 < regRho bad run a bs n ω x := by
  by_cases h : ω ∈ bad
  · rw [regRho_of_mem h]
    exact zero_lt_one
  · rw [regRho_of_notMem h]
    exact ((D.induction_spec n).h3 _ (D.good_space ω h)).2.2.1 x

omit [MeasurableSpace Ω] in
theorem regRho_zero (h0 : ∀ ω, run.state 0 ω = State.initial) (ω : Ω) (x : PDE.Vec d) :
    regRho bad run a bs 0 ω x = 1 := by
  by_cases h : ω ∈ bad
  · rw [regRho_of_mem h]
  · rw [regRho_of_notMem h, h0]
    rfl

/-- The value of `ρ_n` at a point of the open set `U` is measurable on the realization space for
the restriction σ-algebra of `U^{(12r_n)}` (H1, Section 3). -/
theorem measurable_point (D : IsCoverData p kit P run a bs bad) (n : ℕ) {U : Set (PDE.Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {x : PDE.Vec d} (hx : x ∈ U) :
    Measurable[realSigmaOn p.Lam (p.S.m n) (thicken (12 * p.S.r n) U)]
      (fun y : RealSpace d p.Lam => (run.state n y.1).fields.rho x) := by
  let M := realSigmaOn (d := d) p.Lam (p.S.m n) (thicken (12 * p.S.r n) U)
  let inst : MeasurableSpace (RealSpace d p.Lam) := M
  have hloc := ((D.induction_spec n).h1_state.1 U hU hUb).1
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  let B : ℕ → Set (PDE.Vec d) := fun k => Metric.ball x (δ / (k + 1))
  have hBpos (k : ℕ) : 0 < δ / (k + 1) := div_pos hδ (by positivity)
  have hBU (k : ℕ) : B k ⊆ U := by
    refine (Metric.ball_subset_ball ?_).trans hsub
    exact div_le_self hδ.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith only [this])
  let E : ℕ → BoundedBorel U := fun k =>
    ⟨B k, Metric.isOpen_ball.measurableSet, Metric.isBounded_ball, hBU k⟩
  let f : ℕ → RealSpace d p.Lam → ℝ := fun k y =>
    (volume.real (B k))⁻¹ * ∫ z in B k, (run.state n y.1).fields.rho z
  have hf (k : ℕ) : Measurable (f k) := by
    refine measurable_const.mul ?_
    exact (measurable_pi_apply none).comp ((measurable_pi_apply (E k)).comp hloc)
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun y => ?_)
  have hc : Continuous (run.state n y.1).fields.rho :=
    (D.run_spec.representative n y.1).1.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc x (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / η)
  refine ⟨N, fun k hk => ?_⟩
  have hkη : δ / (k + 1) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : δ / η < k + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hN, this]
    rw [div_lt_iff₀ hη] at h1
    linarith only [h1]
  have hvol : 0 < volume.real (B k) := by
    refine ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
    exact (Metric.measure_ball_pos volume x (hBpos k)).ne'
  have hint : IntegrableOn (run.state n y.1).fields.rho (B k) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x (δ / (k + 1)))).mono_set
      Metric.ball_subset_closedBall
  have hdiff : f k y - (run.state n y.1).fields.rho x =
      (volume.real (B k))⁻¹ *
        ∫ z in B k, ((run.state n y.1).fields.rho z - (run.state n y.1).fields.rho x) := by
    rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]
  have hbound : ‖∫ z in B k, ((run.state n y.1).fields.rho z -
      (run.state n y.1).fields.rho x)‖ ≤ ε / 2 * volume.real (B k) := by
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz => ?_
    have h := hηc z (lt_of_lt_of_le hz hkη)
    rw [dist_eq_norm] at h
    exact h.le
  rw [Real.dist_eq, hdiff, abs_mul, abs_inv, abs_of_pos hvol]
  rw [Real.norm_eq_abs] at hbound
  calc
    _ ≤ (volume.real (B k))⁻¹ * (ε / 2 * volume.real (B k)) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hvol.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The value at a point of `U` agrees off the exceptional set with a function of the environment
measurable for `F_{m_n}(U^{(12r_n)})`. -/
theorem exists_local_point (D : IsCoverData p kit P run a bs bad) (n : ℕ) {U : Set (PDE.Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {x : PDE.Vec d} (hx : x ∈ U) :
    ∃ g : Ω → ℝ, Measurable[fieldSigma a bs (p.S.m n) (thicken (12 * p.S.r n) U)] g ∧
      ∀ ω ∉ bad, g ω = regRho bad run a bs n ω x := by
  obtain ⟨g, hg, hgf⟩ := exists_fieldFun (a := a) (bs := bs) (measurable_point D n hU hUb hx)
  refine ⟨g, hg, fun ω hω => ?_⟩
  rw [hgf ω (D.good_space ω hω), regRho_of_notMem hω]

theorem measurable_regRho_point (D : IsCoverData p kit P run a bs bad)
    (n : ℕ) (x : PDE.Vec d) : Measurable (fun ω => regRho bad run a bs n ω x) := by
  classical
  obtain ⟨g, hg, hgf⟩ := exists_local_point D n (U := Metric.ball x 1) Metric.isOpen_ball
    Metric.isBounded_ball (Metric.mem_ball_self zero_lt_one)
  have hg' : Measurable g :=
    hg.mono (Foundations.fieldSigma_le D.env _ _) le_rfl
  have heq : (fun ω => regRho bad run a bs n ω x) = fun ω => if ω ∈ bad then 1 else g ω := by
    funext ω
    by_cases h : ω ∈ bad
    · rw [ite_eq_left h, regRho_of_mem h]
    · rw [ite_eq_right h, hgf ω h]
  rw [heq]
  exact Measurable.ite D.bad_meas measurable_const hg'

theorem measurable_regRho (D : IsCoverData p kit P run a bs bad) (n : ℕ) :
    Measurable (Function.uncurry (regRho bad run a bs n)) := by
  have h : StronglyMeasurable (Function.uncurry
      (fun (x : PDE.Vec d) (ω : Ω) => regRho bad run a bs n ω x)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω => continuous_regRho D n ω)
      (fun x => (measurable_regRho_point D n x).stronglyMeasurable)
  exact h.measurable.comp measurable_swap

/-- The integral of `ρ_n^k` over the unit cube about the lattice point `w`. -/
noncomputable def cellInt (bad : Set Ω) (run : Run d) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (n k : ℕ) (w : Fin d → ℤ) (ω : Ω) : ℝ :=
  ∫ x in cube (latticePoint w) 1, regRho bad run a bs n ω x ^ k

theorem measurable_cellInt (D : IsCoverData p kit P run a bs bad) (n k : ℕ) (w : Fin d → ℤ) :
    Measurable (cellInt bad run a bs n k w) := by
  have h : StronglyMeasurable (Function.uncurry
      fun (ω : Ω) (x : PDE.Vec d) => regRho bad run a bs n ω x ^ k) :=
    ((measurable_regRho D n).pow_const k).stronglyMeasurable
  exact (h.integral_prod_right
    (ν := volume.restrict (cube (latticePoint w) 1))).measurable

/-- The integral of `ρ_n^k` over a unit cube is measurable on the realization space for the
restriction σ-algebra of its `12r_n`-neighborhood (H1, Section 3). -/
theorem measurable_realCellInt (D : IsCoverData p kit P run a bs bad) (n k : ℕ)
    (w : Fin d → ℤ) :
    Measurable[realSigmaOn p.Lam (p.S.m n)
        (thicken (12 * p.S.r n) (cube (latticePoint w) (1 : ℝ)))]
      (fun y : RealSpace d p.Lam =>
        ∫ x in cube (latticePoint w) 1, (run.state n y.1).fields.rho x ^ k) := by
  let U := cube (latticePoint w) (1 : ℝ)
  have hU : IsOpen U := Foundations.PoincareForms.isOpen_cube _ _
  have hUball : U = Metric.ball (latticePoint w) (1 / 2) :=
    Foundations.PoincareForms.cube_eq_metric_ball _ zero_lt_one
  have hUb : Bornology.IsBounded U := by
    rw [hUball]
    exact Metric.isBounded_ball
  let M := realSigmaOn (d := d) p.Lam (p.S.m n) (thicken (12 * p.S.r n) U)
  let inst : MeasurableSpace (RealSpace d p.Lam) := M
  let ν : Measure U := Measure.comap Subtype.val volume
  have hfin : IsFiniteMeasure ν := by
    constructor
    change Measure.comap Subtype.val volume univ < ∞
    rw [comap_subtype_coe_apply hU.measurableSet, image_univ, Subtype.range_coe]
    exact hUb.measure_lt_top
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (x : U) (y : RealSpace d p.Lam) => (run.state n y.1).fields.rho x.1) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun y => ((D.run_spec.representative n y.1).1.1).comp continuous_subtype_val)
      (fun x => (measurable_point D n hU hUb x.2).stronglyMeasurable)
  have h : StronglyMeasurable (Function.uncurry
      fun (y : RealSpace d p.Lam) (x : U) => (run.state n y.1).fields.rho x.1 ^ k) :=
    ((hjoint.measurable.comp measurable_swap).pow_const k).stronglyMeasurable
  have h' := (h.integral_prod_right (ν := ν)).measurable
  have heq : (fun y : RealSpace d p.Lam => ∫ x in U, (run.state n y.1).fields.rho x ^ k) =
      fun y => ∫ x : U, (run.state n y.1).fields.rho x.1 ^ k ∂ν := by
    funext y
    exact (integral_subtype_comap hU.measurableSet
      (fun x => (run.state n y.1).fields.rho x ^ k)).symm
  change Measurable (fun y : RealSpace d p.Lam =>
    ∫ x in U, (run.state n y.1).fields.rho x ^ k)
  rw [heq]
  exact h'

/-- The unit-cell integrals agree off the exceptional set with functions of the environment
measurable for `F_{m_n}(B_{12r_n+1}(w))`, as used in Section 15. -/
theorem exists_local_cellInt (D : IsCoverData p kit P run a bs bad) (n k : ℕ)
    (w : Fin d → ℤ) :
    ∃ g : Ω → ℝ, Measurable[fieldSigma a bs (p.S.m n)
        (Metric.ball (latticePoint w) (12 * p.S.r n + 1))] g ∧
      ∀ ω ∉ bad, g ω = cellInt bad run a bs n k w ω := by
  let U := cube (latticePoint w) (1 : ℝ)
  let V := Metric.ball (latticePoint w) (12 * p.S.r n + 1)
  have hUball : U = Metric.ball (latticePoint w) (1 / 2) :=
    Foundations.PoincareForms.cube_eq_metric_ball _ zero_lt_one
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hUV : thicken (12 * p.S.r n) U ⊆ V := by
    rintro x (hx | ⟨y, hy, hxy⟩)
    · rw [hUball, Metric.mem_ball] at hx
      change dist x (latticePoint w) < _
      linarith only [hx, hr]
    · rw [hUball, Metric.mem_ball] at hy
      change dist x (latticePoint w) < _
      linarith only [hy, hxy, dist_triangle x y (latticePoint w)]
  obtain ⟨g, hg, hgf⟩ := exists_fieldFun (a := a) (bs := bs) (measurable_realCellInt D n k w)
  refine ⟨g, hg.mono (Foundations.fieldSigma_mono_set a bs _ hUV) le_rfl, fun ω hω => ?_⟩
  rw [hgf ω (D.good_space ω hω)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change _ = regRho bad run a bs n ω x ^ k
    rw [regRho_of_notMem hω])

end IsotropicDrift.Cover

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Proofs.Moments7.ExpBound
public import IsotropicDrift.Proofs.Moments7.Scales
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The drift summands and `Φ` (Section 14)

`μ_0 = C_S`, `μ_i = C_S L_{i-1}^{1/2} r_{i-1}^{3δ₁}`, `μ̄_i = (i+1) C_T^i μ_i`,
`Δ_j = b_{m_{j+1}} - b_{m_j}`, and
`Φ = ∑_{k=1}^I μ̄_k X_k + μ̄_I X^+_I + C_S ∑_{u ∈ 𝒬_0} r_0 ‖b_{m_0}‖_{L̲^{2d}(4u)}`.

Each summand of level `i < I` is a function of `ω_{m_i}` on `4U`: its norm is measurable for the
local `σ`-algebra, so on the sampling space it agrees almost surely with an
`ℱ_{m_i}(4U)`-measurable function. The measurability argument follows
`measurableSet_increment_avg` of `Proofs/InductionStep/Increment`, here with a coefficient `c` in
`b_{m'} - c b_m` so that it also covers the base norm `‖b_{m_0}‖`.
-/

public section

open MeasureTheory Set Finset PDE
open scoped ENNReal

namespace IsotropicDrift.Moments7

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `‖v‖_{L̲^{2d}(x + s□₀)}` as a real number. -/
@[expose] noncomputable def mom7Norm (x : Vec d) (s : ℝ) (v : Vec d → Vec d) : ℝ :=
  (avgLpNorm (2 * d : ℕ) (cube x s) (fun y => vecEuclideanNorm (v y))).toReal

/-- `Δ_j = b_{m_{j+1}} - b_{m_j}` (Section 14). -/
@[expose] noncomputable def mom7Delta {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (ω : Realization d) (j : ℕ) : Vec d → Vec d :=
  fun y => ω.b (S.m (j + 1)) y - ω.b (S.m j) y

/-- `μ_i` (Section 14). -/
@[expose] noncomputable def mom7Mu {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (CS : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then CS
  else CS * (mom7L S (i - 1) : ℝ) ^ (1 / 2 : ℝ) * S.r (i - 1) ^ (3 * K.delta1 α)

/-- `μ̄_i = (i+1) C_T^i μ_i` (Section 14). -/
@[expose] noncomputable def mom7MuBar {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (CS CT : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * CT ^ i * mom7Mu S CS i

variable {K : DimensionalConstants d} {α : ℝ} {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)}

/-- The summand `μ̄_i r_i ‖Δ_{i-1}‖_{L̲^{2d}(4U)}` of `μ̄_i X_i`, for a cell `U` of level `i`,
`1 ≤ i < I`. -/
@[expose] noncomputable def mom7DriftCell (S : ScaleParameters K α) (CS CT : ℝ) (i : ℕ)
    (U : Fin d → ℤ) (ω : Realization d) : ℝ :=
  mom7MuBar S CS CT i * S.r i *
    mom7Norm (S.r i • latticePoint U) (4 * S.r i) (mom7Delta S ω (i - 1))

/-- The side `R_top = (2M+1) r_{I-1}` of the top cube. -/
@[expose] noncomputable def mom7RTop (S : ScaleParameters K α) (rec : Mom7Record (mom7L S) k T) :
    ℝ :=
  (2 * (rec.1.1.2 : ℝ) + 1) * S.r k

/-- The root summand `μ̄_I R_top ‖Δ_j‖_{L̲^{2d}(4Q_top)}`. -/
@[expose] noncomputable def mom7DriftRoot (S : ScaleParameters K α) (CS CT : ℝ)
    (rec : Mom7Record (mom7L S) k T) (j : ℕ) (ω : Realization d) : ℝ :=
  mom7MuBar S CS CT (k + 1) * mom7RTop S rec *
    mom7Norm (S.r k • latticePoint rec.1.1.1) (4 * mom7RTop S rec) (mom7Delta S ω j)

/-- The base summand `C_S r_0 ‖b_{m_0}‖_{L̲^{2d}(4u)}`, `u ∈ 𝒬_0`. -/
@[expose] noncomputable def mom7DriftBase (S : ScaleParameters K α) (CS : ℝ) (u : Fin d → ℤ)
    (ω : Realization d) : ℝ :=
  CS * S.r 0 * mom7Norm (S.r 0 • latticePoint u) (4 * S.r 0) (ω.b (S.m 0))

/-- `Φ` for the record `Π` (Section 14, e.mom.cost). -/
@[expose] noncomputable def mom7Phi (S : ScaleParameters K α) (CS CT : ℝ)
    (rec : Mom7Record (mom7L S) k T) (ω : Realization d) : ℝ :=
  mom7PhiOf rec (mom7DriftCell S CS CT) (mom7DriftRoot S CS CT rec) (mom7DriftBase S CS) ω

/-- `Φ` in the form of e.mom.cost, as produced by `comparison_cost`:
`∑_{i=1}^I μ̄_i X_i + μ̄_I X^+_I + C_S ∑_{u∈𝒬_0} r_0 ‖b_{m_0}‖_{4u}`, with `b = I + 4`,
`X_I = R_top ‖Δ_{I-1}‖_{4Q_top}` and `X^+_I = ∑_{I ≤ j ≤ b-1} R_top ‖Δ_j‖_{4Q_top}`. -/
theorem mom7_Phi_eq (S : ScaleParameters K α) (CS CT : ℝ) (rec : Mom7Record (mom7L S) k T)
    (ω : Realization d) :
    mom7Phi S CS CT rec ω =
      (∑ i ∈ Finset.Icc 1 k, mom7MuBar S CS CT i * ∑ U ∈ mom7Cubes rec i,
        S.r i * mom7Norm (S.r i • latticePoint U) (4 * S.r i) (mom7Delta S ω (i - 1))) +
      mom7MuBar S CS CT (k + 1) * (mom7RTop S rec *
        mom7Norm (S.r k • latticePoint rec.1.1.1) (4 * mom7RTop S rec) (mom7Delta S ω k)) +
      mom7MuBar S CS CT (k + 1) * (∑ j ∈ Finset.Icc (k + 1) (k + 4), mom7RTop S rec *
        mom7Norm (S.r k • latticePoint rec.1.1.1) (4 * mom7RTop S rec) (mom7Delta S ω j)) +
      CS * ∑ u ∈ mom7Cubes rec 0,
        S.r 0 * mom7Norm (S.r 0 • latticePoint u) (4 * S.r 0) (ω.b (S.m 0)) := by
  have hroot : ∑ j ∈ Finset.Icc k (k + 4), mom7DriftRoot S CS CT rec j ω =
      mom7DriftRoot S CS CT rec k ω +
        ∑ j ∈ Finset.Icc (k + 1) (k + 4), mom7DriftRoot S CS CT rec j ω := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      sum_eq_sum_Ico_succ_bot (by omega)]
  rw [mom7Phi, mom7PhiOf, hroot, ← add_assoc]
  congr 1
  · congr 1
    · congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun U _ => by rw [mom7DriftCell, mul_assoc]
      · rw [mom7DriftRoot, mul_assoc]
    · rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [mom7DriftRoot, mul_assoc]
  · rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [mom7DriftBase, mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {a : Ω → Vec d → Mat d} {bs : ℕ → Ω → Vec d → Vec d}

/-- The norm of `b_{m'} - c b_m` on a cube is measurable on the sampling space. -/
theorem mom7_measurable_norm (hd : 0 < d) (henv : IsRandomEnvironment a bs) (x : Vec d)
    (s c : ℝ) (m m' : ℕ) :
    Measurable fun ω => mom7Norm x s (fun y => bs m' ω y - c • bs m ω y) := by
  refine Measurable.ennreal_toReal ?_
  refine DriftLimit.measurable_avgLpNorm_sections
    (v := fun ω y => vecEuclideanNorm (bs m' ω y - c • bs m ω y)) ?_ hd _
  exact continuous_vecEuclideanNorm.measurable.comp
    ((henv.2 m').sub ((henv.2 m).const_smul c))

/-- The norm of `b_{m'} - c b_m` on a cube is measurable for the local `σ`-algebra of level `m'`
on the cube, on realizations. -/
theorem mom7_measurable_norm_realSigma (hd : 0 < d) {Lam : ℝ} {m m' : ℕ} (hmm : m ≤ m')
    (x : Vec d) (s c : ℝ) :
    Measurable[realSigmaOn Lam m' (cube x s)] fun ω : RealSpace d Lam =>
      mom7Norm x s (fun y => ω.1.b m' y - c • ω.1.b m y) := by
  classical
  have hU : IsOpen (cube x s) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hUb : Bornology.IsBounded (cube x s) :=
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  set U := cube x s with hUdef
  let Ω' := RealSpace d Lam
  let _ : MeasurableSpace Ω' := realSigmaOn Lam m' U
  let g (ω : Ω') (y : Vec d) : Vec d := ω.1.b m' y - c • ω.1.b m y
  let datum (n : ℕ) (i : Fin d) (ω : Ω') (E : BoundedBorel U) := ∫ y in E.1, ω.1.b n y i
  have hdata (n : ℕ) (hn : n ≤ m') (i : Fin d) (E : BoundedBorel U) :
      Measurable (fun ω : Ω' => datum n i ω E) := by
    let ξ := fun (ω : Ω') (E : BoundedBorel U) =>
      ((restrictField U ω.1.a ω.1.b E).1, fun n : Fin (m' + 1) =>
        (restrictField U ω.1.a ω.1.b E).2 n)
    have hξ : Measurable ξ := by
      change Measurable[realSigmaOn Lam m' U] ξ
      rw [show realSigmaOn Lam m' U = MeasurableSpace.comap ξ inferInstance from
        MeasurableSpace.comap_comp]
      exact comap_measurable ξ
    exact (measurable_pi_apply i).comp
      ((measurable_pi_apply (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (m' + 1))).comp
        (measurable_snd.comp ((measurable_pi_apply E).comp hξ)))
  let dd (i : Fin d) (ω : Ω') : BoundedBorel U → ℝ :=
    fun E => datum m' i ω E - c * datum m i ω E
  have hdd (i : Fin d) : Measurable (dd i) :=
    Measurable.of_eval fun E => (hdata m' le_rfl i E).sub ((hdata m hmm i E).const_mul c)
  let f (ω : Ω') (y : Vec d) : Vec d :=
    fun i => Foundations.recoverScalar hU.measurableSet (dd i ω) y
  have hf : Measurable (Function.uncurry f) :=
    Measurable.of_eval fun i =>
      (Foundations.measurable_recoverScalar hU.measurableSet).comp
        (((hdd i).comp measurable_fst).prodMk measurable_snd)
  have hint (ω : Ω') (n : ℕ) (i : Fin d) : IntegrableOn (fun y => ω.1.b n y i) U := by
    have hK := hUb.isCompact_closure
    have hLp := ω.2.2.2 n (closure U) hK i
    have : IsFiniteMeasure (volume.restrict (closure U)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact IntegrableOn.mono_set (hLp.integrable (DriftLimit.exponent_one_le hd)) subset_closure
  have hdd_eq (ω : Ω') (i : Fin d) : dd i ω = fun E => ∫ y in E.1, g ω y i := by
    funext E
    have h1 : IntegrableOn (fun y => ω.1.b m' y i) E.1 := (hint ω m' i).mono_set E.2.2.2
    have h2 : IntegrableOn (fun y => c * ω.1.b m y i) E.1 :=
      ((hint ω m i).mono_set E.2.2.2).const_mul c
    change (∫ y in E.1, ω.1.b m' y i) - c * (∫ y in E.1, ω.1.b m y i) =
      ∫ y in E.1, (ω.1.b m' y i - c * ω.1.b m y i)
    rw [integral_sub h1 h2, integral_const_mul]
  have heq (ω : Ω') : f ω =ᵐ[volume.restrict U] g ω := by
    suffices h : ∀ i : Fin d, (fun y => f ω y i) =ᵐ[volume.restrict U] (fun y => g ω y i) by
      exact (ae_all_iff.mpr h).mono (fun _ hx => funext hx)
    intro i
    have := Foundations.recoverScalar_integrals_ae hU
      (f := fun y => g ω y i) ((hint ω m' i).sub ((hint ω m i).const_mul c))
    simpa only [f, hdd_eq] using this
  have hv : Measurable (fun z : Ω' × Vec d => vecEuclideanNorm (f z.1 z.2)) :=
    continuous_vecEuclideanNorm.measurable.comp hf
  have hG : Measurable (fun ω : Ω' => avgLpNorm (2 * d : ℕ) U
      (fun y => vecEuclideanNorm (f ω y))) :=
    DriftLimit.measurable_avgLpNorm_sections
      (v := fun ω y => vecEuclideanNorm (f ω y)) hv hd _
  have hsubG (ω : Ω') : avgLpNorm (2 * d : ℕ) U (fun y => vecEuclideanNorm (f ω y)) =
      avgLpNorm (2 * d : ℕ) U (fun y => vecEuclideanNorm (g ω y)) := by
    refine eLpNorm_congr_ae ?_
    exact ((heq ω).mono (fun _ hx => congrArg vecEuclideanNorm hx)).filter_mono
      (Measure.ae_smul_measure_le _)
  refine Measurable.ennreal_toReal ?_
  change Measurable (fun ω : Ω' => avgLpNorm (2 * d : ℕ) U
    (fun y => vecEuclideanNorm (g ω y)))
  simp_rw [← hsubG]
  exact hG

/-- A local observable of the realization has a version on the sampling space measurable for the
same level and window. -/
theorem mom7_exists_fieldSigma_fun {Lam : ℝ} {m : ℕ} {U : Set (Vec d)}
    (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    (F : Realization d → ℝ)
    (hF : Measurable[realSigmaOn Lam m U] fun ω : RealSpace d Lam => F ω.1) :
    ∃ g : Ω → ℝ, Measurable[fieldSigma a bs m U] g ∧
      (fun ω => F (realize a bs ω)) =ᵐ[P] g := by
  set Ξ : Realization d → BoundedBorel U → _ := fun ω E =>
    ((restrictField U ω.a ω.b E).1, fun n : Fin (m + 1) => (restrictField U ω.a ω.b E).2 n)
    with hΞ
  have hs : realSigmaOn (d := d) Lam m U =
      MeasurableSpace.comap (fun ω : RealSpace d Lam => Ξ ω.1) inferInstance :=
    MeasurableSpace.comap_comp
  rw [hs] at hF
  obtain ⟨f', hf', he⟩ := Measurable.exists_eq_measurable_comp hF
  refine ⟨fun ω => f' (Ξ (realize a bs ω)), ?_, ?_⟩
  · have h : Measurable[fieldSigma a bs m U] fun ω => Ξ (realize a bs ω) :=
      comap_measurable _
    exact hf'.comp h
  · filter_upwards [hX] with ω hω
    exact congrFun he ⟨realize a bs ω, hω⟩

/-- **A drift norm is a function of `ω_{m'}` on its cube**, up to a null set. -/
theorem mom7_norm_local (hd : 0 < d) {Lam : ℝ}
    (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω)) {m m' : ℕ} (hmm : m ≤ m')
    (x : Vec d) (s c w : ℝ) :
    ∃ g : Ω → ℝ, Measurable[fieldSigma a bs m' (cube x s)] g ∧
      (fun ω => w * mom7Norm x s (fun y => bs m' ω y - c • bs m ω y)) =ᵐ[P] g :=
  mom7_exists_fieldSigma_fun hX
    (fun ω => w * mom7Norm x s (fun y => ω.b m' y - c • ω.b m y))
    ((mom7_measurable_norm_realSigma (Lam := Lam) hd hmm x s c).const_mul w)

end IsotropicDrift.Moments7

end

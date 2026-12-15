/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateMeasStep.RandomEvents
public import IsotropicDrift.Proofs.UpdateMeasStep.Cover
public import IsotropicDrift.Foundations.MeasFields.DirichletDomains
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.MeasFields.Weak
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta

/-!
# The cell masses of the substep tests are measurable (Section 11)

The cell mass `Y_W` (`IsCellMass`) is `0` unless the cell test holds, and then
`(Y_W)_k = ∫ π_W ∇u_{W,k} · f_ν` for the solution `u_{W,k}` of a Dirichlet problem on the fixed cube
`2W` with the coefficient `a_n` and the free fill `G` as datum.  Granting that the solutions exist
(Lax–Milgram, `hex`) and that the free fill is a measurable random field on `2W` (the Borel clause of
the kit's fill), `exists_measurable_cellMass` produces a measurable `Y` with `IsCellMass` at
every parameter.  Measurability here is for the σ-algebra of the parameter; that the mass depends on
`ω` only through the window `x_W + 0.4 D_ν □₀` is the locality of the update, proved separately.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n ν : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)}
  {f : Ω → PDE.Vec d → PDE.Vec d}

/-- A function in `L²` of a bounded set is locally integrable there. -/
theorem locallyIntegrableOn_of_memLp_bounded {U : Set (PDE.Vec d)}
    (hUb : Bornology.IsBounded U) {F : PDE.Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U)) :
    LocallyIntegrableOn F U volume := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  exact IntegrableOn.locallyIntegrableOn (hF.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- The cube `2W` is open. -/
theorem isOpen_cube_ball (x : PDE.Vec d) (s : ℝ) : IsOpen (cube x s) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- **The cell masses are measurable.**  `hex`: the cell solutions exist when the cell test holds. -/
theorem exists_measurable_cellMass (hd : 0 < d) (xW : PDE.Vec d)
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hf : MeasVecField f)
    (hco : MeasMatField (fun ω x => (st ω).coeff (rl ω) x))
    (hcoer : ∀ ω, ∃ κ M : ℝ, 0 < κ ∧ IsBoundedCoercive ((st ω).coeff (rl ω))
      (cube xW (2 * p.rShifted (n + 1))) κ M)
    (hG : ∀ j : Fin d, HasMeasVersion (volume.restrict (cube xW (2 * p.rShifted (n + 1))))
      (fun ω => freeFill kit (st ω).labels xW (2 * p.rShifted (n + 1)) (fun y => y j)))
    (hex : ∀ ω (j : Fin d),
      (Disjoint (cube xW (2 * p.rShifted (n + 1))) (Pm ω) ∧
        ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) (f ω) ≤
        ENNReal.ofReal (7 ^ d * substepD p n ν)) →
      ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d), IsCellSolution p kit n (st ω) (rl ω) xW j u Du)
    (hpart : ∀ x, x ∉ cube xW (2 * p.rShifted (n + 1)) →
      kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) = 0)
    (hpartm : Measurable kit.partition) (hS : 0 < substepScale p n ν) :
    ∃ Yh : Ω → PDE.Vec d, Measurable Yh ∧
      ∀ ω, IsCellMass p kit n ν (Pm ω) (st ω) (rl ω) (f ω) xW (Yh ω) := by
  classical
  set H := p.rShifted (n + 1) with hH
  set U := cube xW (2 * H) with hU
  have hUo : IsOpen U := isOpen_cube_ball _ _
  have hUb : Bornology.IsBounded U := by
    have : U ⊆ Metric.closedBall xW (|H|) := fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      have := hy i (mem_univ i)
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      constructor <;> linarith only [this.1, this.2, le_abs_self H, neg_abs_le H]
    exact (Metric.isBounded_closedBall).subset this
  -- the cell test
  set cellTest : Ω → Prop := fun ω => Disjoint U (Pm ω) ∧
      ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) (f ω) ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν) with hct
  have hEmeas : MeasurableSet {ω | cellTest ω} := by
    have h1 : MeasurableSet {ω | Disjoint U (Pm ω)} :=
      measurableSet_disjoint_open (U := fun _ => U) (V := Pm) (fun _ => hUo) hPo
        (measurable_snd hUo.measurableSet) hPg
    have hball : MeasurableSet (eBall xW (3 * substepScale p n ν)) :=
      (IsotropicDrift.Foundations.HarnackCore.isOpen_eBall _ (by positivity)).measurableSet
    have h2 : Measurable fun ω => vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν))
        (f ω) :=
      measurable_avgLpNorm_random (A := fun _ => eBall xW (3 * substepScale p n ν))
        (measurable_snd hball) hf.hasMeasVersion.vecEuclideanNorm (ENNReal.natCast_ne_top _)
    exact h1.inter (measurableSet_le (h2.const_mul _) measurable_const)
  -- the chosen solutions
  have hsol : ∀ ω (j : Fin d), ∃ (u : PDE.Vec d → ℝ) (Du DG : PDE.Vec d → PDE.Vec d),
      cellTest ω → IsDirichletSolution U ((st ω).coeff (rl ω)) (fun _ => 0) (fun _ => 0)
        (freeFill kit (st ω).labels xW (2 * H) (fun y => y j)) DG u Du := by
    intro ω j
    by_cases h : cellTest ω
    · obtain ⟨u, Du, DG, hDG⟩ := hex ω j h
      exact ⟨u, Du, DG, fun _ => hDG⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' h⟩
  choose u Du DG hsol using hsol
  -- measurable versions on the event of the cell test
  have hGE : ∀ j : Fin d, HasMeasVersion (volume.restrict U)
      (fun ω : {ω | cellTest ω} => freeFill kit (st ω.1).labels xW (2 * H) (fun y => y j)) :=
    fun j => (hG j).subtype _
  have hDGv : ∀ j : Fin d, HasMeasVersion (volume.restrict U)
      (fun ω : {ω | cellTest ω} => DG ω.1 j) := fun j =>
    hasMeasVersion_weakGradient hUo (hGE j)
      (fun ω i => locallyIntegrableOn_of_memLp_bounded hUb ((hsol ω.1 j ω.2).2.1 i))
      (fun ω => (hsol ω.1 j ω.2).2.2.1)
  have hDuv : ∀ j : Fin d, HasMeasVersion (volume.restrict U)
      (fun ω : {ω | cellTest ω} => Du ω.1 j) := fun j => by
    choose κ M hκ hAc using fun ω : {ω | cellTest ω} => hcoer ω.1
    exact (hasMeasVersion_dirichlet hd hUo hUb
      (A := fun ω : {ω | cellTest ω} => (st ω.1).coeff (rl ω.1))
      (F := fun _ _ => 0) (Dg := fun ω => DG ω.1 j) (Du := fun ω => Du ω.1 j)
      (s := fun _ _ => 0) (g := fun ω : {ω | cellTest ω} =>
        freeFill kit (st ω.1).labels xW (2 * H) (fun y => y j)) (u := fun ω => u ω.1 j)
      ((hco.hasMeasVersion.restrict U).subtype _) (HasMeasVersion.of_measurable measurable_const)
      (HasMeasVersion.of_measurable measurable_const) (hGE j) (hDGv j) hκ hAc
      (fun ω i => by exact MemLp.zero') (fun ω => MemLp.zero') (fun ω => hsol ω.1 j ω.2)).2
  -- the cell mass formula
  have hmassE : ∀ j : Fin d, Measurable fun ω : {ω | cellTest ω} =>
      ∫ x, kit.partition (H⁻¹ • (x - xW)) * PDE.vecDot (Du ω.1 j x) (f ω.1 x) := fun j => by
    have hπ : HasMeasVersion (volume.restrict U)
        (fun (_ : {ω | cellTest ω}) (x : PDE.Vec d) => kit.partition (H⁻¹ • (x - xW))) :=
      HasMeasVersion.of_measurable ((hpartm.comp ((measurable_id.sub measurable_const).const_smul
        H⁻¹)).comp measurable_snd)
    have hint := (hπ.mul ((hDuv j).vecDot ((hf.hasMeasVersion.restrict U).subtype _))).measurable_integral
    convert hint using 1
    funext ω
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hpart x hx, zero_mul]).symm
  refine ⟨fun ω j => if cellTest ω then ∫ x, kit.partition (H⁻¹ • (x - xW)) *
      PDE.vecDot (Du ω j x) (f ω x) else 0, ?_, fun ω => ?_⟩
  · refine measurable_pi_iff.2 fun j => ?_
    have := measurable_ite_event (E := {ω | cellTest ω}) hEmeas (g := fun ω => ∫ x,
      kit.partition (H⁻¹ • (x - xW)) * PDE.vecDot (Du ω j x) (f ω x)) (hmassE j)
    convert this using 3
    exact Iff.rfl
  · refine ⟨fun hn => ?_, fun hc j => ⟨u ω j, Du ω j, ⟨DG ω j, hsol ω j hc⟩, ?_⟩⟩
    · have hn' : ¬ cellTest ω := hn
      funext j
      simp [hn']
    · have hc' : cellTest ω := hc
      simp only [hc', ite_true]
      rfl

end IsotropicDrift.Proofs.UpdateMeasStep

end

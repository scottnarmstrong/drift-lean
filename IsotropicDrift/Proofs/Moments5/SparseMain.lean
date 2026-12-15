/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.SparseChains
public import IsotropicDrift.Proofs.Moments5.SparseNumeric
public import IsotropicDrift.Proofs.Moments5.ZDrift
public import IsotropicDrift.Proofs.Moments5.Sobolev
public import IsotropicDrift.Proofs.KitMisc.Truncation
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The logarithmic oscillation of `v = ρ_b/ρ_h` outside the fills (Section 14)

Lemma `l.truncation`(ii)(a) on `Ω = V` with the maximal fills as holes, `Z = E = V \\ H_U`, plus the
two chains of `e.mom.ratio`. See `SparseFinal.lean` for the statement of `e.mom.sparse`.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Truncation

variable {d : ℕ}

/-- **Application of `l.truncation`(ii)(a)** (Section 14) on `Ω = V`, with the fills as holes and
`Z = E = V \ H_U`. -/
theorem sparse_trunc_apply (hd : 3 ≤ d) :
    ∃ CT : ℝ, 0 < CT ∧
    ∀ (xU : Vec d) (Rs T0 : ℝ) (ρh ρb : Vec d → ℝ) (aT : Vec d → Mat d) (D : Vec d → Vec d)
      (v : H1Function (centeredAxisCube xU Rs)) (k : ℕ) (H : Fin k → Set (Vec d))
      (_ : 0 < Rs) (_ : 1 ≤ T0)
      (_ : Continuous ρh) (_ : Continuous ρb) (_ : ∀ x, 0 < ρh x) (_ : ∀ x, 0 < ρb x)
      (_ : ∀ x, v x = ρb x / ρh x)
      (_ : AEStronglyMeasurable D (volume.restrict (centeredAxisCube xU Rs)))
      (_ : MemLp (fun x => vecEuclideanNorm (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (centeredAxisCube xU Rs)))
      (_ : AEMeasurable aT (volume.restrict (centeredAxisCube xU Rs)))
      (_ : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (centeredAxisCube xU Rs), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (aT x) ξ) ≤ B * vecEuclideanNorm ξ)
      (_ : ∀ x ∈ centeredAxisCube xU Rs, ∀ ξ : Vec d,
        ρh x * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ))
      (_ : IsWeakDivergenceFormH10SolutionOn aT (centeredAxisCube xU Rs) v 0
        (fun x => v x • D x))
      (_ : ∀ j, IsCompact (H j)) (_ : ∀ j, H j ⊆ centeredAxisCube xU Rs)
      (_ : Pairwise fun i j => Disjoint (H i) (H j))
      (_ : ∀ x ∈ exterior (centeredAxisCube xU Rs) H, T0⁻¹ ≤ ρh x),
      ∀ x ∈ exterior (centeredAxisCube xU Rs) H, ∀ y ∈ exterior (centeredAxisCube xU Rs) H,
        |Real.log (v x) - Real.log (v y)| ≤
          (volume (boundaryLogInterval v.toFun (centeredAxisCube xU Rs) ∪
            ⋃ j, boundaryLogInterval v.toFun (H j))).toReal +
          CT * (zeroBoundarySobolevConstantTwo d : ℝ) * (Real.sqrt T0⁻¹)⁻¹ *
            (volume (exterior (centeredAxisCube xU Rs) H)).toReal ^ (1 / (2 * (d : ℝ))) *
            (eLpNorm (fun x => fluxMagnitude (aT x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict (exterior (centeredAxisCube xU Rs) H))).toReal := by
  obtain ⟨CT, hCT, -, hii⟩ := l_truncation hd
  refine ⟨CT, hCT, ?_⟩
  intro xU Rs T0 ρh ρb aT D v k H hRs hT0 hρhc hρbc hρh hρb hv hDm hDL haT hbd hell heq hHc hHV
    hHdisj hZdens
  have hVball : centeredAxisCube xU Rs = Metric.ball xU Rs := sparse_axisCube_eq_ball xU hRs
  have hVo : IsOpen (centeredAxisCube xU Rs) := by rw [hVball]; exact Metric.isOpen_ball
  have hVb : Bornology.IsBounded (centeredAxisCube xU Rs) := by rw [hVball]; exact Metric.isBounded_ball
  have hdpos : 0 < d := by omega
  have hHm : MeasurableSet (⋃ j, H j) := MeasurableSet.iUnion fun j => (hHc j).measurableSet
  have hZm : MeasurableSet (exterior (centeredAxisCube xU Rs) H) := hVo.measurableSet.diff hHm
  have hZV : exterior (centeredAxisCube xU Rs) H ⊆ (centeredAxisCube xU Rs) := sdiff_subset
  have hclosedBall : IsCompact (Metric.closedBall xU Rs) := isCompact_closedBall _ _
  have hVcb : (centeredAxisCube xU Rs) ⊆ Metric.closedBall xU Rs := by rw [hVball]; exact Metric.ball_subset_closedBall
  have hne : (Metric.closedBall xU Rs).Nonempty := ⟨xU, Metric.mem_closedBall_self hRs.le⟩
  -- lower bound of `ρ_h` on `(centeredAxisCube xU Rs)̄`
  obtain ⟨x₀, -, hx₀⟩ := hclosedBall.exists_isMinOn hne hρhc.continuousOn
  have hc : 0 < ρh x₀ := hρh x₀
  -- the function `v` is continuous and bounded between positive constants
  have hvfun : v.toFun = fun x => ρb x / ρh x := funext hv
  have hvc : Continuous v.toFun := by
    rw [hvfun]; exact hρbc.div hρhc fun x => (hρh x).ne'
  have hvpos : ∀ x, 0 < v.toFun x := fun x => by
    rw [hvfun]; exact div_pos (hρb x) (hρh x)
  obtain ⟨x₁, -, hx₁⟩ := hclosedBall.exists_isMinOn hne hvc.continuousOn
  obtain ⟨x₂, -, hx₂⟩ := hclosedBall.exists_isMaxOn hne hvc.continuousOn
  have hrange : ∃ hmin hmax : ℝ, 0 < hmin ∧ ∀ x ∈ (centeredAxisCube xU Rs), hmin ≤ v x ∧ v x ≤ hmax :=
    ⟨v.toFun x₁, v.toFun x₂, hvpos x₁, fun x hx => ⟨hx₁ (hVcb hx), hx₂ (hVcb hx)⟩⟩
  -- the ellipticity
  have hell1 : ∀ᵐ x ∂volume.restrict (centeredAxisCube xU Rs), ∀ ξ : Vec d,
      ρh x₀ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ) := by
    refine ae_restrict_of_forall_mem hVo.measurableSet fun x hx ξ => ?_
    exact (mul_le_mul_of_nonneg_right (hx₀ (hVcb hx)) (vecNormSq_nonneg ξ)).trans (hell x hx ξ)
  have hlam : (0 : ℝ) < T0⁻¹ := inv_pos.mpr (by linarith only [hT0])
  have hell2 : ∀ᵐ x ∂volume.restrict (exterior (centeredAxisCube xU Rs) H), ∀ ξ : Vec d,
      T0⁻¹ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ) := by
    refine ae_restrict_of_forall_mem hZm fun x hx ξ => ?_
    exact (mul_le_mul_of_nonneg_right (hZdens x hx) (vecNormSq_nonneg ξ)).trans
      (hell x (hZV hx) ξ)
  have hSob : ∀ w : H10Function (centeredAxisCube xU Rs), IsConstantNearHoles (centeredAxisCube xU Rs) H w.toFun →
      (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict (exterior (centeredAxisCube xU Rs) H))).toReal ≤
        (zeroBoundarySobolevConstantTwo d) *
          (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2
            (volume.restrict (exterior (centeredAxisCube xU Rs) H))).toReal := fun w hw =>
    sparse_sobolev hd hVo H hHc w hw
  have hDzero : ∀ᵐ x ∂volume.restrict (exterior (centeredAxisCube xU Rs) H \ exterior (centeredAxisCube xU Rs) H), D x = 0 := by
    rw [Set.sdiff_self, Measure.restrict_empty]; simp
  -- frontier of `(centeredAxisCube xU Rs)`
  have hfrV : frontier (centeredAxisCube xU Rs) = {z | ‖z - xU‖ = Rs} := by
    rw [hVball, frontier_ball xU hRs.ne']
    ext z; simp
  have hvcl : ContinuousOn v.toFun (closure (centeredAxisCube xU Rs)) := hvc.continuousOn
  have key := hii k (centeredAxisCube xU Rs) H hVo hVb ⟨xU, Rs, hRs, Or.inr rfl⟩ hHc hHV hHdisj (exterior (centeredAxisCube xU Rs) H) hZm
    subset_rfl aT (ρh x₀) T0⁻¹ (zeroBoundarySobolevConstantTwo d) hc hlam haT hbd hell1 hell2 hSob D
    hDm hDL hDzero v hvc.continuousOn hrange heq (boundaryLogInterval v.toFun (centeredAxisCube xU Rs)) (Or.inl ⟨hvcl, rfl⟩)
  intro x hx y hy
  have hbdd : BddAbove ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) ∧
      BddBelow ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) := by
    obtain ⟨hmin, hmax, hmin0, hb⟩ := hrange
    refine ⟨⟨Real.log hmax, ?_⟩, ⟨Real.log hmin, ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact Real.log_le_log (hvpos z) (hb z (hZV hz)).2
    · rintro _ ⟨z, hz, rfl⟩
      exact Real.log_le_log hmin0 (hb z (hZV hz)).1
  have h1 : Real.log (v x) ≤ sSup ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) :=
    le_csSup hbdd.1 ⟨x, hx, rfl⟩
  have h2 : sInf ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) ≤ Real.log (v y) :=
    csInf_le hbdd.2 ⟨y, hy, rfl⟩
  have h3 : Real.log (v y) ≤ sSup ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) :=
    le_csSup hbdd.1 ⟨y, hy, rfl⟩
  have h4 : sInf ((Real.log ∘ v.toFun) '' exterior (centeredAxisCube xU Rs) H) ≤ Real.log (v x) :=
    csInf_le hbdd.2 ⟨x, hx, rfl⟩
  rw [abs_le]
  constructor <;> linarith only [key, h1, h2, h3, h4]

/-- **Logarithmic oscillation of `v` outside the fills.** For a sparse cube, with the printed
hypotheses of Step 4, `osc_{V \ H_U} log v ≤ C₁ (1 + m) + C₂ L_h^{1/2} T₀³ R ‖Δ‖`. The constants
depend only on `d` and the constant `C_R` of `e.mom.ratio`. -/
theorem sparse_logv_osc (hd : 3 ≤ d) (CR : ℝ) (hCR : 0 ≤ CR) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (xU : Vec d) (r R LU Lh Rs w T0 ε : ℝ)
      (marked : (Fin d → ℤ) → Prop) (M : Finset (Fin d → ℤ))
      (ρh ρb : Vec d → ℝ) (aT : Vec d → Mat d) (e Δ D : Vec d → Vec d)
      (v : H1Function (centeredAxisCube xU Rs))
      (k : ℕ) (H : Fin k → Set (Vec d)) (Q : Fin k → Finset (Fin d → ℤ))
      (_ : 0 < r) (_ : R = LU * r) (_ : 10 ^ 4 * Real.sqrt d ≤ LU) (_ : LU ≤ Lh)
      (_ : 1 ≤ T0) (_ : 0 ≤ ε) (_ : Lh * ε ≤ T0 ^ (-(3 / 2 : ℝ)))
      (_ : (M.card : ℝ) ≤ LU / (100 * Real.sqrt d))
      (_ : ∀ q, q ∈ M ↔ marked q ∧
        (momCell r q ∩ IsotropicDrift.cube xU (4 * R)).Nonempty)
      (_ : ∀ q, ¬ marked q → ∀ x ∈ momCell r q, T0⁻¹ ≤ ρh x ∧ ρh x ≤ T0)
      (_ : ∀ q, ¬ marked q →
        avgLpNorm (2 * d : ℕ) (momCell r q) (fun x => vecEuclideanNorm (e x)) ≤
          ENNReal.ofReal (ε / r))
      (_ : Continuous ρh) (_ : Continuous ρb) (_ : ∀ x, 0 < ρh x) (_ : ∀ x, 0 < ρb x)
      (_ : ∀ x, v x = ρb x / ρh x)
      (_ : ∀ x, D x = e x + ρh x • Δ x)
      (_ : AEStronglyMeasurable D (volume.restrict (centeredAxisCube xU Rs)))
      (_ : MemLp (fun x => vecEuclideanNorm (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (centeredAxisCube xU Rs)))
      (_ : AEStronglyMeasurable (fun x => vecEuclideanNorm (e x))
        (volume.restrict (centeredAxisCube xU Rs)))
      (_ : AEStronglyMeasurable (fun x => vecEuclideanNorm (Δ x))
        (volume.restrict (IsotropicDrift.cube xU (4 * R))))
      (_ : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
        (fun x => vecEuclideanNorm (Δ x)) ≠ ∞)
      (_ : AEMeasurable aT (volume.restrict (centeredAxisCube xU Rs)))
      (_ : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (centeredAxisCube xU Rs), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (aT x) ξ) ≤ B * vecEuclideanNorm ξ)
      (_ : ∀ x ∈ centeredAxisCube xU Rs, ∀ ξ : Vec d,
        ρh x * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ))
      (_ : IsWeakDivergenceFormH10SolutionOn aT (centeredAxisCube xU Rs) v 0
        (fun x => v x • D x))
      (_ : ∀ (x₀ : Vec d) (s : ℝ), r / 100 ≤ s → s ≤ Lh * r →
        IsotropicDrift.eBall x₀ (2 * s) ⊆ IsotropicDrift.cube xU (4 * R) →
        (∀ j, marked j → Disjoint (momCell r j) (IsotropicDrift.eBall x₀ (2 * s))) →
        ∀ y ∈ IsotropicDrift.eBall x₀ (s / 2), ∀ y' ∈ IsotropicDrift.eBall x₀ (s / 2),
          |Real.log (v y) - Real.log (v y')| ≤
            CR * (1 + T0 ^ 3 * s * (avgLpNorm (2 * d : ℕ) (IsotropicDrift.eBall x₀ (2 * s))
              (fun x => vecEuclideanNorm (Δ x))).toReal))
      (_ : ∀ j, IsCompact (H j)) (_ : ∀ j, H j ⊆ centeredAxisCube xU Rs)
      (_ : Pairwise fun i j => Disjoint (H i) (H j))
      (_ : ∀ j, IsPreconnected (frontier (H j)))
      (_ : ∀ j, frontier (H j) ⊆
        ⋃ q ∈ Q j, Metric.closedBall (r • latticePoint q) (3 * r / 4))
      (_ : Pairwise fun i j => Disjoint (Q i) (Q j)) (_ : ∀ j, Q j ⊆ M)
      (_ : ∀ j, ∀ x ∈ frontier (H j), ∀ q ∈ M, ∀ y ∈ momCell r q, r / 4 ≤ ‖x - y‖)
      (_ : ∀ q ∈ M, momCell r q ∩ centeredAxisCube xU Rs ⊆ ⋃ j, H j)
      (_ : 155 / 100 * R ≤ Rs - w / 2) (_ : Rs + w / 2 ≤ 19 / 10 * R)
      (_ : 33 / 100 * R / (1 + (M.card : ℝ)) ≤ w)
      (_ : ∀ q ∈ M, ∀ y ∈ Metric.closedBall (r • latticePoint q) (3 * r / 4),
        w / 2 ≤ |‖y - xU‖ - Rs|),
      ∀ x ∈ exterior (centeredAxisCube xU Rs) H, ∀ y ∈ exterior (centeredAxisCube xU Rs) H,
        |Real.log (v x) - Real.log (v y)| ≤ C₁ * (1 + M.card) +
          C₂ * (Real.sqrt Lh * T0 ^ 3 * R *
            (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
              (fun x => vecEuclideanNorm (Δ x))).toReal) := by
  obtain ⟨CT, hCT, htr⟩ := sparse_trunc_apply hd
  have hdpos : 0 < d := by omega
  set u : ℝ := Real.sqrt d with hu
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (by exact_mod_cast hdpos)
  set Λ : ℝ := (zeroBoundarySobolevConstantTwo d : ℝ) with hΛdef
  have hΛ : 0 ≤ Λ := NNReal.coe_nonneg _
  set C₁' : ℝ := (25 * u + 1) ^ d with hC₁'
  have hC₁'0 : 0 ≤ C₁' := by positivity
  refine ⟨380 * u * CR + C₁' * CR + 4 * CT * Λ, 95 * u * u * CR + C₁' * u * CR + 4 * CT * Λ,
    by positivity, by positivity, ?_⟩
  intro xU r R LU Lh Rs w T0 ε marked M ρh ρb aT e Δ D v k H Q hr hR hLU hLh hT0 hε0 hε hsparse hM
    hρcell hecell hρhc hρbc hρh hρb hv hD hDm hDL hem hΔm hΔfin haT hbd hell heq hratio hHc hHV
    hHdisj hconn hQcover hQdisj hQM hsep hfills hRs1 hRs2 hw hshell
  set X : ℝ := (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
    (fun x => vecEuclideanNorm (Δ x))).toReal with hXdef
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  -- scalar facts
  have hLU1000 : 1000 ≤ LU := by nlinarith only [hLU, hu1]
  have hLU0 : 0 < LU := by linarith only [hLU1000]
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hLU0 hr
  have hLh1 : 1 ≤ Lh := by linarith only [hLU1000, hLh]
  have hm0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have hmL : (M.card : ℝ) ≤ LU / 100 := by
    refine hsparse.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hu1, hLU0]
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hwR : w ≤ 35 / 100 * R := by linarith only [hRs1, hRs2]
  have hRs0 : 0 < Rs := by linarith only [hRs1, hw0, hR0]
  have hRsle : Rs ≤ 19 / 10 * R := by linarith only [hRs2, hw0]
  have hVball : centeredAxisCube xU Rs = Metric.ball xU Rs := sparse_axisCube_eq_ball xU hRs0
  have hcubeBall : IsotropicDrift.cube xU (4 * R) = Metric.ball xU (4 * R / 2) :=
    sparse_cube_eq_ball xU (by positivity)
  have hVcube : centeredAxisCube xU Rs ⊆ IsotropicDrift.cube xU (4 * R) := by
    rw [hVball, hcubeBall]; exact Metric.ball_subset_ball (by linarith only [hRsle, hR0])
  -- unmarked cells meeting `Z`
  have hZunm : ∀ j, (momCell r j ∩ exterior (centeredAxisCube xU Rs) H).Nonempty → ¬ marked j := by
    rintro j ⟨x, hxc, hxZ⟩ hmk
    have hjM : j ∈ M := (hM j).mpr ⟨hmk, ⟨x, hxc, hVcube hxZ.1⟩⟩
    exact hxZ.2 (mem_iUnion.mp (hfills j hjM ⟨hxc, hxZ.1⟩) |>.elim fun i hi => mem_iUnion.mpr ⟨i, hi⟩)
  have hZdens : ∀ x ∈ exterior (centeredAxisCube xU Rs) H, T0⁻¹ ≤ ρh x ∧ ρh x ≤ T0 := by
    intro x hx
    have hxc := mom_mem_cell_index hr x
    exact hρcell _ (hZunm _ ⟨x, hxc, hx⟩) x hxc
  have htr' := htr xU Rs T0 ρh ρb aT D v k H hRs0 hT0 hρhc hρbc hρh hρb hv hDm hDL haT hbd hell
    heq hHc hHV hHdisj (fun x hx => (hZdens x hx).1)
  have hHm : MeasurableSet (⋃ j, H j) := MeasurableSet.iUnion fun j => (hHc j).measurableSet
  have hVo : IsOpen (centeredAxisCube xU Rs) := by rw [hVball]; exact Metric.isOpen_ball
  have hZm : MeasurableSet (exterior (centeredAxisCube xU Rs) H) := hVo.measurableSet.diff hHm
  have hZV : exterior (centeredAxisCube xU Rs) H ⊆ centeredAxisCube xU Rs := sdiff_subset
  -- the drift term
  have hlam : (0 : ℝ) < T0⁻¹ := inv_pos.mpr (by linarith only [hT0])
  have hSdef : (Real.sqrt T0⁻¹)⁻¹ = Real.sqrt T0 := by
    rw [Real.sqrt_inv, inv_inv]
  have hSS : Real.sqrt T0 * Real.sqrt T0 = T0 := Real.mul_self_sqrt (by linarith only [hT0])
  have hS0 : 0 ≤ Real.sqrt T0 := Real.sqrt_nonneg _
  have hell_Z : ∀ x ∈ exterior (centeredAxisCube xU Rs) H, ∀ ξ : Vec d,
      T0⁻¹ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ) := fun x hx ξ =>
    (mul_le_mul_of_nonneg_right (hZdens x hx).1 (vecNormSq_nonneg ξ)).trans
      (hell x (hZV hx) ξ)
  have hflm : AEStronglyMeasurable (fun x => fluxMagnitude (aT x) (D x))
      (volume.restrict (exterior (centeredAxisCube xU Rs) H)) := by
    have hμ : volume.restrict (exterior (centeredAxisCube xU Rs) H) ≤
        volume.restrict (centeredAxisCube xU Rs) := Measure.restrict_mono_set _ hZV
    exact (memLp_fluxMagnitude (μ := volume.restrict (exterior (centeredAxisCube xU Rs) H))
      (a := aT) (F := D) (c := T0⁻¹) (p := ENNReal.ofReal (2 * (d : ℝ))) hlam
      (haT.mono_measure hμ) (hDm.mono_measure hμ) (hDL.mono_measure hμ)
      (ae_restrict_of_forall_mem hZm hell_Z)).aestronglyMeasurable
  have hfl : ∀ x ∈ exterior (centeredAxisCube xU Rs) H,
      |fluxMagnitude (aT x) (D x)| ≤
        (Real.sqrt T0⁻¹)⁻¹ * (vecEuclideanNorm (e x) + T0 * vecEuclideanNorm (Δ x)) := by
    intro x hx
    have h1 := fluxMagnitude_le hlam (hell_Z x hx) (D x)
    have h0 : 0 ≤ fluxMagnitude (aT x) (D x) := Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hD x]
    refine (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [vecEuclideanNorm_smul, abs_of_pos (hρh x)]
    exact mul_le_mul_of_nonneg_right (hZdens x hx).2 (vecEuclideanNorm_nonneg _)
  have hdrift := sparse_drift_Z hdpos (xU := xU) (r := r) (R := R) (Rs := Rs) (T0 := T0)
    (S := (Real.sqrt T0⁻¹)⁻¹) (E := ε / r) hr hRs0 (by rw [hR]; nlinarith only [hLU1000, hr])
    hRsle (by positivity) (by linarith only [hT0]) (by positivity) hZm
    (by rw [← hVball]; exact hZV) (fun x => vecEuclideanNorm (e x))
    (fun x => vecEuclideanNorm (Δ x)) (fun x => fluxMagnitude (aT x) (D x))
    (fun x => vecEuclideanNorm_nonneg _) (fun x => vecEuclideanNorm_nonneg _)
    (hem.mono_measure (Measure.restrict_mono_set _ hZV)) hΔfin hflm hfl
    (fun j hj => hecell j (hZunm j hj))
  have hT00 : 0 < T0 := by linarith only [hT0]
  have hTRE : T0 * (R * (ε / r)) ≤ 1 := by
    have h1 : R * (ε / r) = LU * ε := by rw [hR]; field_simp
    have h2 : LU * ε ≤ T0 ^ (-(3 / 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_right hLh hε0).trans hε
    have h3 : T0 * T0 ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      have : T0 * T0 ^ (-(3 / 2 : ℝ)) = T0 ^ (-(1 / 2 : ℝ)) := by
        have h := Real.rpow_add hT00 1 (-(3 / 2 : ℝ))
        rw [Real.rpow_one] at h
        rw [← h]; norm_num
      rw [this]
      exact Real.rpow_le_one_of_one_le_of_nonpos hT0 (by norm_num)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h2 hT00.le).trans h3
  have hsqLh : 1 ≤ Real.sqrt Lh := Real.one_le_sqrt.mpr hLh1
  have hB : CT * Λ * (Real.sqrt T0⁻¹)⁻¹ *
      (volume (exterior (centeredAxisCube xU Rs) H)).toReal ^ (1 / (2 * (d : ℝ))) *
      (eLpNorm (fun x => fluxMagnitude (aT x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (exterior (centeredAxisCube xU Rs) H))).toReal ≤
      4 * CT * Λ * (1 + T0 ^ 3 * (Real.sqrt Lh * R * X)) := by
    rw [hSdef] at hdrift ⊢
    set vp := (volume (exterior (centeredAxisCube xU Rs) H)).toReal ^ (1 / (2 * (d : ℝ)))
    set el := (eLpNorm (fun x => fluxMagnitude (aT x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
      (volume.restrict (exterior (centeredAxisCube xU Rs) H))).toReal
    have hCTΛ : 0 ≤ CT * Λ * Real.sqrt T0 := by positivity
    have h1 : CT * Λ * Real.sqrt T0 * vp * el ≤
        CT * Λ * Real.sqrt T0 * (4 * R * Real.sqrt T0 * (ε / r + T0 * X)) := by
      rw [mul_assoc _ vp el]
      exact mul_le_mul_of_nonneg_left hdrift hCTΛ
    have h2 : CT * Λ * Real.sqrt T0 * (4 * R * Real.sqrt T0 * (ε / r + T0 * X)) =
        4 * CT * Λ * (T0 * (R * (ε / r)) + T0 ^ 2 * (R * X)) := by
      have : CT * Λ * Real.sqrt T0 * (4 * R * Real.sqrt T0 * (ε / r + T0 * X)) =
          4 * CT * Λ * ((Real.sqrt T0 * Real.sqrt T0) * R * (ε / r + T0 * X)) := by ring
      rw [this, hSS]; ring
    have h3 : T0 ^ 2 * (R * X) ≤ T0 ^ 3 * (Real.sqrt Lh * R * X) := by
      have : 0 ≤ T0 ^ 2 * (R * X) := by positivity
      have h4 : T0 ^ 2 * (R * X) * 1 ≤ T0 ^ 2 * (R * X) * (T0 * Real.sqrt Lh) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hT0, hsqLh]) this
      nlinarith only [h4]
    have hCTΛ0 : 0 ≤ 4 * CT * Λ := by positivity
    rw [h2] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hTRE, h3]) hCTΛ0
  -- continuity of `v`
  have hvfun : v.toFun = fun x => ρb x / ρh x := funext hv
  have hvc : Continuous v.toFun := by
    rw [hvfun]; exact hρbc.div hρhc fun x => (hρh x).ne'
  have hvpos : ∀ x, 0 < v.toFun x := fun x => by
    rw [hvfun]; exact div_pos (hρb x) (hρh x)
  have hlogc : Continuous (Real.log ∘ v.toFun) :=
    Real.continuousOn_log.comp_continuous hvc fun x => (hvpos x).ne'
  have hM' : ∀ q, marked q → (momCell r q ∩ IsotropicDrift.cube xU (4 * R)).Nonempty → q ∈ M :=
    fun q hq hne => (hM q).mpr ⟨hq, hne⟩
  -- the outer boundary
  have hfrV : frontier (centeredAxisCube xU Rs) = {z | ‖z - xU‖ = Rs} := by
    rw [hVball, frontier_ball xU hRs0.ne']
    ext z; simp
  have hfrV' : frontier (centeredAxisCube xU Rs) = Metric.sphere xU Rs := by
    rw [hfrV]; ext z; simp
  have hcompV : IsCompact (frontier (centeredAxisCube xU Rs)) := by
    rw [hfrV']; exact isCompact_sphere _ _
  have hout := sparse_outer_osc (by omega) (xU := xU) (r := r) (R := R) (LU := LU) (Lh := Lh)
    (Rs := Rs) (w := w) (CR := CR) (T0 := T0) hr hR hLU1000 hLh hRs1 hRs2 hCR hT0 v.toFun
    (fun x => vecEuclideanNorm (Δ x)) marked M hw hmL hM' hshell hΔm hΔfin hratio
  have hIo : volume (boundaryLogInterval v.toFun (centeredAxisCube xU Rs)) ≤ ENNReal.ofReal
      (3 * (((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) *
        (CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * Real.sqrt d) * X))))) := by
    refine sparse_interval_volume_le hcompV hlogc.continuousOn fun p hp q hq => ?_
    rw [hfrV] at hp hq
    exact hout p q hp hq
  -- the fills
  have hfill : ∀ j, ∃ N : ℕ, (N : ℝ) ≤ (Q j).card * C₁' ∧
      ∀ x ∈ frontier (H j), ∀ y ∈ frontier (H j), |Real.log (v x) - Real.log (v y)| ≤
        N * (CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * Real.sqrt d) * X))) := fun j =>
    sparse_fill_osc hdpos (xU := xU) (r := r) (R := R) (LU := LU) (Lh := Lh) (Rs := Rs)
      (CR := CR) (T0 := T0) hr hR hLU1000 hLh hRsle hCR hT0 v.toFun
      (fun x => vecEuclideanNorm (Δ x)) marked M hM' hΔm hΔfin hratio (hHc j)
      (by rw [← hVball]; exact hHV j) (hconn j) (hsep j) (Q j) (hQcover j)
  choose N hNcard hNosc using hfill
  have hIj : ∀ j, volume (boundaryLogInterval v.toFun (H j)) ≤ ENNReal.ofReal
      (N j * (CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * Real.sqrt d) * X)))) := by
    intro j
    have hfr : IsCompact (frontier (H j)) := by
      have hfrH : frontier (H j) ⊆ H j := by
        simpa [(hHc j).isClosed.closure_eq] using (frontier_subset_closure (s := H j))
      exact (hHc j).of_isClosed_subset isClosed_frontier hfrH
    exact sparse_interval_volume_le hfr hlogc.continuousOn fun p hp q hq => hNosc j p hp q hq
  -- the union of the boundary intervals
  set Ko : ℝ := CR * (1 + T0 ^ 3 * (Real.sqrt (w / 4 * R * Real.sqrt d) * X)) with hKo
  set Kf : ℝ := CR * (1 + T0 ^ 3 * (Real.sqrt (12 / 100 * r * R * Real.sqrt d) * X)) with hKf
  have hKo0 : 0 ≤ Ko := by positivity
  have hKf0 : 0 ≤ Kf := by positivity
  have hN0 : ∀ j, (0 : ℝ) ≤ N j := fun j => Nat.cast_nonneg _
  have hAunion : (volume (boundaryLogInterval v.toFun (centeredAxisCube xU Rs) ∪
      ⋃ j, boundaryLogInterval v.toFun (H j))).toReal ≤
      3 * (((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) * Ko) + ∑ j, N j * Kf := by
    have h1 : volume (boundaryLogInterval v.toFun (centeredAxisCube xU Rs) ∪
        ⋃ j, boundaryLogInterval v.toFun (H j)) ≤
        ENNReal.ofReal (3 * (((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) * Ko)) +
          ∑ j, ENNReal.ofReal (N j * Kf) := by
      refine (measure_union_le _ _).trans (add_le_add hIo ?_)
      exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => hIj j)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hN0 j) hKf0),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hN0 j) hKf0)]
      at h1
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hSig : ∑ j, N j * Kf ≤ (M.card : ℝ) * C₁' * Kf := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hKf0
    calc ∑ j, (N j : ℝ) ≤ ∑ j, ((Q j).card : ℝ) * C₁' := Finset.sum_le_sum fun j _ => hNcard j
      _ = (∑ j, ((Q j).card : ℝ)) * C₁' := by rw [Finset.sum_mul]
      _ ≤ (M.card : ℝ) * C₁' := by
          refine mul_le_mul_of_nonneg_right ?_ hC₁'0
          have hcard : ∑ j, (Q j).card = (Finset.univ.biUnion Q).card :=
            (Finset.card_biUnion fun a _ b _ hab => hQdisj hab).symm
          have hsub : Finset.univ.biUnion Q ⊆ M := by
            intro q hq
            obtain ⟨j, -, hqj⟩ := Finset.mem_biUnion.mp hq
            exact hQM j hqj
          exact_mod_cast hcard ▸ Finset.card_le_card hsub
  have hmL1 : 1 + (M.card : ℝ) ≤ Lh := by linarith only [hmL, hLU1000, hLh]
  have hnum1 := sparse_outer_numeric (u := u) (R := R) (Rs := Rs) (w := w) (m := (M.card : ℝ))
    (Lh := Lh) (CR := CR) (T0 := T0) (X := X) hu1 hR0 hw0 hRs0 hRsle hwR hm0 hw hmL1 hCR
    (by linarith only [hT0]) hX0
  have hnum2 := sparse_fill_numeric (u := u) (r := r) (R := R) (LU := LU) (Lh := Lh)
    (m := (M.card : ℝ)) (C₁ := C₁') (CR := CR) (T0 := T0) (X := X) hu1 hr hR hLU1000 hLh hmL
    hC₁'0 hCR (by linarith only [hT0]) hX0
  intro x hx y hy
  have key := htr' x hx y hy
  rw [hSdef] at key
  rw [hSdef] at hB
  have h3 : 3 * (((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) * Ko) =
      3 * ((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) * Ko := by ring
  rw [h3] at hAunion
  have hP : 0 ≤ T0 ^ 3 * (Real.sqrt Lh * R * X) := by positivity
  have hs1 : 0 ≤ C₁' * CR := by positivity
  have hMc0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have hs2 : 0 ≤ 4 * CT * Λ * (M.card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCT.le) hΛ) hMc0
  have hs3 : 0 ≤ 380 * u * CR * (M.card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hu1])) hCR) hMc0
  have e1 : Real.sqrt Lh * T0 ^ 3 * R * X = T0 ^ 3 * (Real.sqrt Lh * R * X) := by ring
  rw [e1]
  have hKfm : (M.card : ℝ) * C₁' * Kf ≤ C₁' * CR * (M.card : ℝ) +
      C₁' * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := hnum2
  have hKom : 3 * ((⌊Real.sqrt d * (2 * Rs) / (w / 8)⌋₊ : ℝ) + 1) * Ko ≤
      380 * u * CR * (1 + (M.card : ℝ)) +
        95 * u * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X) := hnum1
  have hfin : |Real.log (v x) - Real.log (v y)| ≤
      (380 * u * CR * (1 + (M.card : ℝ)) + 95 * u * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X)) +
        (C₁' * CR * (M.card : ℝ) + C₁' * u * CR * T0 ^ 3 * (Real.sqrt Lh * R * X)) +
        4 * CT * Λ * (1 + T0 ^ 3 * (Real.sqrt Lh * R * X)) := by
    linarith only [key, hB, hAunion, hSig, hKfm, hKom]
  refine hfin.trans ?_
  nlinarith only [hs1, hs2, hs3, hP]

end IsotropicDrift.Construction

end

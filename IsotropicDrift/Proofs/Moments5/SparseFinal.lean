/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.SparseMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The sparse comparison `e.mom.sparse` (Section 14)

Step 4 of the proof of `p.moments`, the analytic comparison for a sparse cube `U`:
`osc_{G_U} f ≤ C_S (1 + m(U)) + C_S L_h^{1/2} T₀³ R ‖β_{m_b} - β_{m_h}‖_{L̲^{2d}(4U)}`
with `f = log ρ_b`, `G_U = (2.6U \ H_U) ∩ Ω_h`, `R = L_U r_h` and `T₀ = r_h^{δ₁}`.

The properties of the topology and of the marks that the printed proof uses are explicit hypotheses
(see the docstring of `sparse_comparison`).
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Truncation

variable {d : ℕ}

/-- **The sparse comparison `e.mom.sparse`** (Section 14).

`CR` is the constant of `e.mom.ratio` (depending only on `d`); `C_S` depends only on `d` and `CR`.
Notation: `r = r_h`, `R = L_U r`, `T0 = r_h^{δ₁}`, `ε = ε_h`, `xU` the center of `U`, `Rs = R_*`,
`V = centeredAxisCube xU Rs`, `M` the set of the marked cells of level `h` meeting `4U`
(`m = M.card`), `Δ = β_{m_b} - β_{m_h}`, `D = e_h + ρ_h Δ` (`e` the residual `ee_h`),
`aT = a_h^t`. The hypotheses are the printed properties that the proof of `e.mom.sparse` uses:

* scales: `10⁴√d ≤ L_U ≤ L_h` (Section 14), sparse `m ≤ L_U/(100√d)` (Section 14), `T₀ ≥ 1`,
  `L_h ε_h ≤ T₀^{-3/2}` (Section 14);
* marks (Section 14): on an unmarked cell `T₀⁻¹ ≤ ρ_h ≤ T₀` and
  `‖e_h‖_{L̲^{2d}(q)} ≤ ε_h/r_h`; `M` is the set of marked cells meeting `4U`;
* `e.mom.veq` (Section 14), in its `H¹₀(V)`-tested form on `V ⊆ 5Q_top`:
  `∇·(aᵀ∇v + vD) = 0` with `v = ρ_b/ρ_h`, `a_hᵗ` bounded on `V` with symmetric part `≥ ρ_h Id`,
  `D ∈ L^{2d}_loc`;
* `e.mom.ratio` (Section 14), for the balls whose doubles lie in `4U` and meet only
  unmarked cells;
* topology (Section 14): the maximal fills `H_j ⊆ V` (compact, pairwise disjoint),
  (a) `∂H_j` connected, `∂H_j ⊆ ⋃_{q ∈ Q_j} 1.5q` with the `Q_j` disjoint subsets of `M`,
  (c) `∂H_j` at sup-distance `≥ r/4` from the marked cells meeting `4U`, a marked cell meeting `V`
  lies in `H_U`; the clean shell `R_* ± w/2 ⊆ [1.55R, 1.90R]` of width `w ≥ .33R/(1+m)` misses the
  cubes `1.5q`.

The conclusion is `osc_{G_U} log ρ_b ≤ …`, stated for every pair of points of `G_U`
(`G_U = (2.6U \ H_U) ∩ Ω_h`, `2.6U = cube xU (2.6 R)`). -/
theorem sparse_comparison (hd : 3 ≤ d) (CR : ℝ) (hCR : 0 ≤ CR) :
    ∃ CS : ℝ, 1 ≤ CS ∧
    ∀ (xU : Vec d) (r R LU Lh Rs w T0 ε : ℝ)
      (marked : (Fin d → ℤ) → Prop) (M : Finset (Fin d → ℤ))
      (ρh ρb : Vec d → ℝ) (Ωh : Set (Vec d)) (aT : Vec d → Mat d) (e Δ D : Vec d → Vec d)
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
      (_ : ∀ x ∈ Ωh, |Real.log (ρh x)| ≤ 1 / 10)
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
      ∀ x ∈ ((IsotropicDrift.cube xU (26 / 10 * R) \ ⋃ j, H j) ∩ Ωh),
      ∀ y ∈ ((IsotropicDrift.cube xU (26 / 10 * R) \ ⋃ j, H j) ∩ Ωh),
        |Real.log (ρb x) - Real.log (ρb y)| ≤ CS * (1 + M.card) +
          CS * (Real.sqrt Lh * T0 ^ 3 * R *
            (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
              (fun x => vecEuclideanNorm (Δ x))).toReal) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hmain⟩ := sparse_logv_osc hd CR hCR
  refine ⟨1 + C₁ + C₂, by linarith only [hC₁, hC₂], ?_⟩
  intro xU r R LU Lh Rs w T0 ε marked M ρh ρb Ωh aT e Δ D v k H Q hr hR hLU hLh hT0 hε0 hε hsparse
    hM hρcell hecell hlogρ hρhc hρbc hρh hρb hv hD hDm hDL hem hΔm hΔfin haT hbd hell heq hratio
    hHc hHV hHdisj hconn hQcover hQdisj hQM hsep hfills hRs1 hRs2 hw hshell x hx y hy
  have hdpos : 0 < d := by omega
  have hu1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hdpos)
  have hLU0 : 0 < LU := by nlinarith only [hLU, hu1]
  have hR0 : 0 < R := by rw [hR]; exact mul_pos hLU0 hr
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hRs0 : 0 < Rs := by linarith only [hRs1, hw0, hR0]
  have hVball : centeredAxisCube xU Rs = Metric.ball xU Rs := sparse_axisCube_eq_ball xU hRs0
  have hcube : IsotropicDrift.cube xU (26 / 10 * R) ⊆ centeredAxisCube xU Rs := by
    rw [sparse_cube_eq_ball xU (by positivity), hVball]
    exact Metric.ball_subset_ball (by linarith only [hRs1, hw0, hR0])
  have hxZ : x ∈ exterior (centeredAxisCube xU Rs) H := ⟨hcube hx.1.1, hx.1.2⟩
  have hyZ : y ∈ exterior (centeredAxisCube xU Rs) H := ⟨hcube hy.1.1, hy.1.2⟩
  have h1 := hmain xU r R LU Lh Rs w T0 ε marked M ρh ρb aT e Δ D v k H Q hr hR hLU hLh hT0 hε0 hε
    hsparse hM hρcell hecell hρhc hρbc hρh hρb hv hD hDm hDL hem hΔm hΔfin haT hbd hell heq hratio
    hHc hHV hHdisj hconn hQcover hQdisj hQM hsep hfills hRs1 hRs2 hw hshell x hxZ y hyZ
  -- `log ρ_b = log v + log ρ_h`
  have hlog : ∀ z, Real.log (ρb z) = Real.log (v z) + Real.log (ρh z) := fun z => by
    rw [hv z, Real.log_div (hρb z).ne' (hρh z).ne']; ring
  have h2 := hlogρ x hx.2
  have h3 := hlogρ y hy.2
  rw [abs_le] at h2 h3
  rw [hlog x, hlog y]
  have h4 : |Real.log (v x) + Real.log (ρh x) - (Real.log (v y) + Real.log (ρh y))| ≤
      |Real.log (v x) - Real.log (v y)| + 1 / 5 := by
    have : Real.log (v x) + Real.log (ρh x) - (Real.log (v y) + Real.log (ρh y)) =
        (Real.log (v x) - Real.log (v y)) + (Real.log (ρh x) - Real.log (ρh y)) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2]
  have hm0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have hX0 : 0 ≤ (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
    (fun x => vecEuclideanNorm (Δ x))).toReal := ENNReal.toReal_nonneg
  have hP : 0 ≤ Real.sqrt Lh * T0 ^ 3 * R *
      (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R))
        (fun x => vecEuclideanNorm (Δ x))).toReal := by
    have : 0 < T0 := by linarith only [hT0]
    positivity
  refine h4.trans ?_
  nlinarith only [h1, hm0, hP, hC₁, hC₂]

end IsotropicDrift.Construction

end

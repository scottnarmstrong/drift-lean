/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Geometry
public import IsotropicDrift.Proofs.Moments9.Env
public import IsotropicDrift.Proofs.Moments2.Root
import IsotropicDrift.Proofs.Moments2.StepTwo
import IsotropicDrift.Proofs.Moments2.StepTwoAnchor
import IsotropicDrift.Proofs.Moments2.TopTiling
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The root of the tree from Step 2 (Section 14)

With `b = k + 5`, `I = k + 1 = b - 4`, on `E_b`:

* `mom9Root`: the root of the tree for a top cube `(c, M)` of the records: `Q_top` has centre
  `r_{I-1} c` and side `(2M+1) r_{I-1}`;
* `mom9_rootOK`: it satisfies `RootOK` as soon as `x_A`, `p_obs` are within `.05 R_top` of the
  centre in every coordinate;
* `mom9_step_two`: Step 2 gives a top cube of `mom7Top p k z` (in particular the distance bound
  `|centre - z|_∞ ≤ 4 r_b`) with `e_b = 0` on `5Q_top`, the anchor `x_A` and the point `p_obs`
  in `.1 Q_top`, with `M_b = e^{|f(p_obs)|}` and `|f(x_A)| ≤ log(2H₀^{N^core})`.

The statements `p.install`(i) (`e_b = 0` on `𝒩_b`), `p.update`(a) (closeness) and `l.unit`(i) are
hypotheses, as in `mom_step_two_root` and `mom_step_two_anchor`.
-/

public section

open MeasureTheory Filter Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The root of the tree for the top cube `(c, M)`. -/
@[expose] def mom9Root (k : ℕ) (top : (Fin d → ℤ) × ℕ) (xA pobs : Vec d) : Root d where
  I := k + 1
  top := ⟨k + 1, top.1, 2 * top.2 + 1⟩
  xA := xA
  pobs := pobs

/-- A point within `.05 R_top` of the centre of `Q_top` in every coordinate. -/
@[expose] def Mom9Central (p : ConstructionParams d) (k : ℕ) (top : (Fin d → ℤ) × ℕ)
    (x : Vec d) : Prop :=
  ∀ i, |x i - p.S.r k * (top.1 i : ℝ)| ≤ (2 * (top.2 : ℝ) + 1) * p.S.r k / 20

/-- `top` is the cube `Q_top` of Step 2 (Section 14) of a core of a group admitted at
`b - 1 = k + 4` which is hit at `z`: centre `momTopCenter r_{b-5} y` and side
`momTopSide r_{b-5} u_b`. -/
@[expose] def Mom9StepCube (p : ConstructionParams d) (kit : Kit d) (run : Run d)
    (ω : Realization d) (k : ℕ) (z : Fin d → ℤ) (top : (Fin d → ℤ) × ℕ) : Prop :=
  ∃ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted (k + 4), ∃ ξ ∈ γ.ancestry,
    ∃ co ∈ ξ.ancestry,
      (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty ∧
        p.S.r k • latticePoint top.1 = momTopCenter (p.S.r k) co.center ∧
        (2 * (top.2 : ℝ) + 1) * p.S.r k = momTopSide (p.S.r k) (momU p (k + 4) co.radius)

/-- `RootOK` for a top cube of the records and two central points. -/
theorem mom9_rootOK (hd : 1 ≤ d) {p : ConstructionParams d}
    (hL : ∀ h, 10 ^ 4 * Real.sqrt d ≤ (mom7L p.S h : ℝ)) (kit : Kit d) (run : Run d)
    (ω : Realization d) (b k : ℕ) {z : Fin d → ℤ} {top : (Fin d → ℤ) × ℕ}
    (htop : top ∈ mom7Top p k z) {xA pobs : Vec d} (hA : Mom9Central p k top xA)
    (hP : Mom9Central p k top pobs) :
    RootOK (mom9Env p kit run (mom9Frame p.S hL) ω b) (mom9Root k top xA pobs) := by
  have hr := hierarchy_radius_pos p.S k
  have hmem := (mom7_mem_topSet (hierarchy_radius_pos p.S k)).1 htop
  have hcent : ∀ x : Vec d, Mom9Central p k top x →
      x ∈ (mom9Frame p.S hL).scaled (12 / 5) (mom9Root k top xA pobs).top := by
    intro x hx i
    have hu : (mom9Frame p.S hL).u (k + 1) = p.S.r k := rfl
    change |x i - (mom9Frame p.S hL).u (k + 1) * (top.1 i : ℝ)| ≤
      12 / 5 * (((2 * top.2 + 1 : ℕ) : ℝ) * (mom9Frame p.S hL).u (k + 1)) / 2
    rw [hu]
    refine (hx i).trans ?_
    have h0 : 0 ≤ (2 * (top.2 : ℝ) + 1) * p.S.r k := by positivity
    push_cast
    linarith only [h0]
  refine ⟨hd, rfl, Nat.le_add_left 1 k, ⟨top.2, rfl⟩, ?_, ?_, hcent _ hA, hcent _ hP⟩
  · change 10 ^ 4 * Real.sqrt d ≤ ((2 * top.2 + 1 : ℕ) : ℝ)
    push_cast
    exact hmem.2.1
  · change 2 * top.2 + 1 ≤ mom7L p.S (k + 1 - 1)
    exact hmem.2.2

/-- The geometry of Step 2: the cube `Q_top` of a hit core, with `x_A, p_obs ∈ B_{4r_core}(y)`. -/
private theorem mom9_top_of_core (hd : 3 ≤ d) (p : ConstructionParams d) (k : ℕ)
    (z : Fin d → ℤ) (y : Vec d) {rc u : ℝ}
    (hs : 20 * Real.sqrt d ≤ rc) (hu : 0 ≤ u)
    (hsmall : 10 ^ 4 * p.S.r k ≤ momTopSide (p.S.r k) u)
    (hlo : 10 ^ 4 * Real.sqrt d ≤ momTopSide (p.S.r k) u / p.S.r k)
    (hhi : momTopSide (p.S.r k) u / p.S.r k ≤ p.S.bigL k)
    (h4 : eBall y (4 * rc) ⊆ cube (momTopCenter (p.S.r k) y) (0.1 * momTopSide (p.S.r k) u))
    (hz : closure (cube (latticePoint z) 1) ⊆ eBall y (3.7 * rc)) :
    ∃ top ∈ mom7Top p k z,
      p.S.r k • latticePoint top.1 = momTopCenter (p.S.r k) y ∧
      (2 * (top.2 : ℝ) + 1) * p.S.r k = momTopSide (p.S.r k) u ∧
      ∀ x ∈ eBall y (4 * rc), Mom9Central p k top x := by
  have hr := hierarchy_radius_pos p.S k
  set R := momTopSide (p.S.r k) u with hR
  set xQ := momTopCenter (p.S.r k) y with hxQ
  have hrc : 0 < rc := by
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
    linarith only [hs, this]
  have hR0 : 0 < R := lt_of_lt_of_le (mul_pos (by norm_num) hr) hsmall
  have hcube : ∀ x ∈ eBall y (4 * rc), ∀ i, |x i - xQ i| ≤ R / 20 := by
    intro x hx i
    have h := h4 hx i (mem_univ i)
    rw [abs_le]
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  -- `y` itself and the points `y ± 3.7 r_core e_i` lie in the cube
  have hshift : ∀ (i : Fin d) (t : ℝ), |t| ≤ 3.7 * rc →
      |y i + t - xQ i| ≤ R / 20 := by
    intro i t ht
    have hmem : y + Pi.single i t ∈ eBall y (4 * rc) := by
      rw [mom9_mem_eBall_iff (by linarith only [hrc])]
      have e : ∑ j, ((y + Pi.single i t : Vec d) j - y j) ^ 2 = t ^ 2 := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
        · intro j _ hj
          rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, sub_self, zero_pow two_ne_zero]
        · exact fun h => absurd (Finset.mem_univ i) h
      rw [e]
      have h' := abs_lt.mp (lt_of_le_of_lt ht (by linarith only [hrc] : 3.7 * rc < 4 * rc))
      exact sq_lt_sq' h'.1 h'.2
    have h := hcube _ hmem i
    rwa [Pi.add_apply, Pi.single_eq_same] at h
  have hdist : ∀ j, |xQ j - (z j : ℝ)| ≤ 4 * p.S.r (k + 5) := by
    intro j
    have h37 : 3.7 * rc ≤ R / 20 := by
      have h1 := abs_le.mp (hshift j (3.7 * rc) (le_of_eq (abs_of_pos (by linarith only [hrc]))))
      have h2 := abs_le.mp (hshift j (-(3.7 * rc))
        (le_of_eq (by rw [abs_neg, abs_of_pos (by linarith only [hrc])])))
      linarith only [h1.2, h2.1]
    have hzy : |(z j : ℝ) - y j| ≤ 3.7 * rc := by
      have hzc : latticePoint z ∈ closure (cube (latticePoint z) 1) := by
        refine subset_closure fun i _ => ?_
        constructor <;> linarith only []
      have h := mom9_abs_sub_lt_of_mem_eBall (by linarith only [hrc]) (hz hzc) j
      exact h.le
    have hcy : |xQ j - y j| ≤ p.S.r k / 2 := momTopCenter_coord hr y j
    have hRr : R ≤ p.S.r (k + 5) := by
      have h1 : R ≤ p.S.bigL k * p.S.r k := (div_le_iff₀ hr).mp hhi
      rw [← mom7_L_eq_bigL, mom7_L_mul] at h1
      exact h1.trans (hierarchy_radius_mono p.S (by omega))
    have htri : |xQ j - (z j : ℝ)| ≤ |xQ j - y j| + |(z j : ℝ) - y j| := by
      rw [abs_sub_comm (z j : ℝ)]
      exact abs_sub_le _ _ _
    linarith only [htri, hcy, hzy, h37, hRr, hsmall, hR0, hr]
  obtain ⟨top, htop, hc, hside⟩ := mom7_step_two_top p k z y hu hlo hhi hdist
  refine ⟨top, htop, hc, hside, fun x hx i => ?_⟩
  have hci : p.S.r k * (top.1 i : ℝ) = xQ i := congrFun hc i
  rw [hci, hside]
  exact hcube x hx i

/-- **Step 2** in the form read by the tree: for `ω ∈ E_b`, `b = k + 5`. -/
theorem mom9_step_two (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0)
    (h_update : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ᵐ x ∂(volume : Measure (Vec d)),
          x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)))
    (h_unit : ∃ cS : ℝ, ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ (u : Vec d → ℝ) (du : Vec d → Vec d),
          c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
          ∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ,
              closedEBall co.center (3.5 * co.radius),
            ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
              u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity and positivity clauses used here
      (∀ ω, InRealizationSpace p.Lam ω →
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      (∀ ω, InRealizationSpace p.Lam ω → ∀ x, 0 < (run.state (n + 1) ω).fields.rho x) →
      ∀ k : ℕ, 4 ≤ k → k + 4 ≤ n → ∀ z : Fin d → ℤ,
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ω ∈ coreHitEvent p kit run (k + 5) z →
        IsAdmissibleHierarchy p.S (k + 5) (run.state (k + 5) ω).labels ∧
        Continuous (run.state (k + 5) ω).fields.rho ∧
        (∀ x, 0 < (run.state (k + 5) ω).fields.rho x) ∧
        ∃ top ∈ mom7Top p k z, ∃ xA pobs : Vec d, ∃ M : ℝ,
          Mom9StepCube p kit run ω k z top ∧
          -- `e_b = 0` on `5Q_top`
          (∀ᵐ x ∂(volume.restrict (cube (p.S.r k • latticePoint top.1)
              (5 * ((2 * (top.2 : ℝ) + 1) * p.S.r k)))),
            (run.state (k + 5) ω).residual ω (p.S.m (k + 5)) x = 0) ∧
          Mom9Central p k top xA ∧ Mom9Central p k top pobs ∧ 0 < M ∧
          Moments1.sup_osc (closure (cube (latticePoint z) 1))
            (fun x => (run.state (k + 5) ω).fields.rho x) = ENNReal.ofReal M ∧
          |Real.log ((run.state (k + 5) ω).fields.rho pobs)| = Real.log M ∧
          |Real.log ((run.state (k + 5) ω).fields.rho xA)| ≤
            Real.log (2 * (2 * p.K.cShell) ^ contactCores p kit run (k + 5) z ω) := by
  intro κ
  have h1 := mom_step_two_root hd h_install κ
  have h2 := mom_step_two_anchor hd h_update h_unit κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and h1 h2)
  obtain ⟨h1, h2⟩ := h
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  unfold EventuallyScales at e1 e2 ⊢
  filter_upwards [e1, e2] with mb a1 a2
  filter_upwards [a1, a2] with η b1 b2
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 h3 hpos
    k hk4 hkn z ω hω hE
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  obtain ⟨m, hm, hm8, γ, hγ, ξ, hξ, co, hco, hit⟩ := mom_hit_exists hE
  obtain rfl : m = k + 4 := by omega
  have hmn : k + 4 ≤ n := hkn
  have hroot := b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    h3 (k + 4) hm8 hmn ω hω _ rfl γ hγ ξ hξ co hco z hit
  have hanc := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    hpos (k + 4) hm8 hmn ω hω _ rfl γ hγ ξ hξ co hco z hit
  have hH : IsAdmissibleHierarchy S (k + 5) (run.state (k + 5) ω).labels := by
    rcases Nat.lt_or_ge (k + 4) n with h | h
    · exact ((hIH (k + 5) (by omega)).h2 ω hω).1
    · obtain rfl : n = k + 4 := by omega
      exact (hH2 ω hω).1
  have hposb : ∀ x, 0 < (run.state (k + 5) ω).fields.rho x := by
    rcases Nat.lt_or_ge (k + 4) n with h | h
    · exact ((hIH (k + 5) (by omega)).h3 ω hω).2.2.1
    · obtain rfl : n = k + 4 := by omega
      exact hpos ω hω
  have hcont : Continuous (run.state (k + 5) ω).fields.rho :=
    (hrun.state_representative (k + 5) (by omega) ω).1
  refine ⟨hH, hcont, hposb, ?_⟩
  have hk4' : k + 4 - 4 = k := by omega
  simp only [hk4'] at hroot
  obtain ⟨⟨hu, ⟨hR1, -⟩, -, hlo, hhi⟩, ⟨h4, -, -, -⟩, ⟨hs, hcov, -, -, hcc⟩, hres, -⟩ := hroot
  obtain ⟨⟨xA, -, hxA4, -, -, -, -, -, -, hlog⟩, pobs, hpobs, hpob4, -, hgr, heq⟩ := hanc
  set u := momU p (k + 4) co.radius with hudef
  have hr := hierarchy_radius_pos S k
  have hsd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    hr.le) hu
  have hsmall : 10 ^ 4 * S.r k ≤ momTopSide (S.r k) u := by
    have h := (le_div_iff₀ hr).mp hlo
    refine le_trans ?_ h
    have h' := mul_le_mul_of_nonneg_right hsd hr.le
    linarith only [h']
  obtain ⟨top, htop, hc, hside, hcent⟩ :=
    mom9_top_of_core hd p k z co.center hs hu0 hsmall hlo hhi h4 hcov
  set ρ := (run.state (k + 5) ω).fields.rho with hρ
  set M : ℝ := max (ρ pobs) (ρ pobs)⁻¹ with hM
  have hM0 : 0 < M := lt_of_lt_of_le (hposb pobs) (le_max_left _ _)
  have hsup : Moments1.sup_osc (closure (cube (latticePoint z) 1)) (fun x => ρ x) =
      ENNReal.ofReal M := by
    refine le_antisymm (iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_) ?_
    · exact hgr.2 ⟨x, hx, rfl⟩
    · exact le_iSup₂ (f := fun x (_ : x ∈ closure (cube (latticePoint z) 1)) =>
        ENNReal.ofReal (max (ρ x) (ρ x)⁻¹)) pobs hpobs
  have hres' : ∀ᵐ x ∂(volume.restrict (cube (S.r k • latticePoint top.1)
      (5 * ((2 * (top.2 : ℝ) + 1) * S.r k)))),
      (run.state (k + 5) ω).residual ω (S.m (k + 5)) x = 0 := by
    rw [hc, hside]
    exact hres
  have hcube : Mom9StepCube p kit run ω k z top :=
    ⟨γ, hγ, ξ, hξ, co, hco, hit, hc, hside⟩
  refine ⟨top, htop, xA, pobs, M, hcube, hres', hcent _ hxA4, hcent _ hpob4, hM0, hsup, heq, ?_⟩
  rw [show contactCores p kit run (k + 5) z ω = (groupCores γ).ncard from hcc]
  exact hlog

end IsotropicDrift.Proofs.Moments9

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateTrialCap.CubeBound
import IsotropicDrift.Proofs.UpdateTrialCap.Pass
import IsotropicDrift.Proofs.UpdateTrialCap.Scales

/-!
# The cap test from the incoming bound

Section 11: under `e.upd.incoming`,
`s ‖f_ν‖_{L̲^{2d}(Q_s(y))} ≤ d_ν` for every cube `Q_s(y) ⊆ Q_{R_{ν-1}}`, `s = s_ν`, every
trial centred within sup-distance `R_ν/2 + 2.7 S` of `z`, `S = s_{ν+1}`, passes the cap test.

The side `R_{ν-1}` enters through `R_ν + 19 S ≤ R_{ν-1}` only (Section 11);
`trialCap_workSide_margin` checks this for `ν ≥ 1`, and for `ν = 0` the side is
`R_{-1} = R_0 + 20 s_1`. The theorem `t.gradient`(i) (Section 8) is an
explicit hypothesis.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem trialCap_substep_multiple (p : ConstructionParams d) (n ν : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ substepScale p n (ν + 1) = m * substepScale p n ν ∧
      substepRatio p n ν = m := by
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have hmono : ν * Δ / nSub d ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have h : substepScale p n (ν + 1) =
      ((3 ^ ((ν + 1) * Δ / nSub d - ν * Δ / nSub d) : ℕ) : ℝ) * substepScale p n ν := by
    unfold substepScale
    rw [← hΔ]
    push_cast
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hmono]
  refine ⟨h, ?_⟩
  have hpos : 0 < substepScale p n ν := by
    unfold substepScale ScaleParameters.r
    positivity
  rw [substepRatio, h, mul_div_cancel_right₀ _ hpos.ne']

/-- `R_{ν+1} + 19 s_{ν+2} ≤ R_ν` for `ν + 1 < n_sub` (Section 11). -/
theorem trialCap_workSide_margin (p : ConstructionParams d) {n ν : ℕ}
    (hm : p.S.m n ≤ p.S.m (n + 1)) (hν : ν + 1 < nSub d) :
    workSide p n (ν + 1) + 19 * substepScale p n (ν + 2) ≤ workSide p n ν := by
  have hS : 0 ≤ substepScale p n (ν + 2) := by
    unfold substepScale ScaleParameters.r
    positivity
  unfold workSide
  rw [ite_eq_right (show ν + 1 ≠ nSub d from hν.ne)]
  by_cases hlast : ν + 1 + 1 = nSub d
  · rw [ite_eq_left hlast, Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero,
      add_zero]
    have hT : substepScale p n (ν + 2) = p.S.r (n + 1) := by
      unfold substepScale ScaleParameters.r
      rw [show ν + 2 = nSub d by omega, Nat.mul_div_cancel_left _ (by omega), ← pow_add,
        Nat.add_sub_cancel' hm]
    rw [hT]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hlast, Finset.sum_eq_sum_Ico_succ_bot
      (show ν + 1 < nSub d - 1 by omega) (fun j => substepScale p n (j + 1))]
    linarith only [hS]

/-- **The trials pass the cap test under the incoming bound** (Section 11).
There are Section-8 constants `κ` and `C₂ > 0` such that at large base scales, for every run
of `d.update` with `C_cap ≥ 18 C₂`: if `s_ν ‖f_ν‖_{L̲^{2d}(Q)} ≤ d_ν` for every cube `Q` of
side `s_ν` in the cube of side `R' ≥ R_ν + 19 s_{ν+1}` centred at `z`, then `ϑ_{z'} = 1` for
every `z' ∈ ℤ^d` within sup-distance `R_ν/2 + 2.7 s_{ν+1}` of `z`. -/
theorem trials_pass_cap_of_incoming_cubes (hd : 3 ≤ d)
    (hGradient :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R),
            PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F)))) :
    ∃ κ : KitConstants d, ∃ C₂ : ℝ, 0 < C₂ ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), 18 * C₂ ≤ E.cCap →
      ∀ (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ (z : Fin d → ℤ) (R' : ℝ),
        workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R' →
        (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
            ENNReal.ofReal (substepD p n ν)) →
        ∀ z' : Fin d → ℤ,
          (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤
            workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1)) →
          capTheta p dat n σ Pm st ω ν z' = 1 := by
  obtain ⟨C₁, hC₁, hcubes⟩ := trialCap_ball_norm_of_cubes d
  obtain ⟨κ, hpass⟩ := trials_pass_cap_of_incoming hd hGradient
  obtain ⟨C₂, hC₂, hpass⟩ := hpass C₁ hC₁
  refine ⟨κ, C₂, hC₂, ?_⟩
  apply ForHierarchyScales.mono hpass
  intro K α T hpass E η Λ hcap kit dat n σ Pm st ω p hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew
    hH3 hdat ν hν z R' hR' hin z' hz'
  refine hpass E η Λ hcap kit dat n σ Pm st ω hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat
    ν hν z' ?_
  obtain ⟨m, hm, hSm, hlm⟩ := trialCap_substep_multiple p n ν
  set s := substepScale p n ν with hsdef
  have hs : 0 < s := by
    unfold s substepScale ScaleParameters.r
    positivity
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsS : s ≤ (m : ℝ) * s := le_mul_of_one_le_left hs.le hmr
  rw [hSm, hlm]
  rw [hSm] at hR' hz'
  -- the load on large and small sets
  have hf : ∀ U : Set (Vec d), Bornology.IsBounded U →
      VecMemLp (2 * d : ℕ) U (dat.f ν) := fun U hU i =>
    (hdat.2.1 ν hν.le _ hU.isCompact_closure i).mono_measure
      (Measure.restrict_mono_set _ subset_closure)
  have hball : ∀ r : ℝ, Bornology.IsBounded (eBall (latticePoint z') r) := fun r =>
    Metric.isBounded_ball.subset (show eBall (latticePoint z') r ⊆
      Metric.ball (latticePoint z') r from fun x hx => by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_le_vecEuclideanNorm (x - latticePoint z')).trans_lt hx)
  have hcube : ∀ y : Vec d, Bornology.IsBounded (cube y s) := fun y =>
    Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  refine hcubes (latticePoint z') s hs m hm ((2 * d : ℕ) : ℝ≥0∞)
    (by exact_mod_cast (show 1 ≤ 2 * d by omega)) (ENNReal.natCast_ne_top _) (dat.f ν)
    (hf _ (hball _)) (substepD p n ν) (trialCap_substepD_pos p n ν).le fun k hk => ?_
  refine ⟨hf _ (hcube _), hin _ fun x hx i hi => ?_⟩
  have h := hx i hi
  change x i ∈ Ioo (latticePoint z' i + s / 2 * (k i : ℝ) - s / 2)
    (latticePoint z' i + s / 2 * (k i : ℝ) + s / 2) at h
  change x i ∈ Ioo ((z i : ℝ) - R' / 2) ((z i : ℝ) + R' / 2)
  change x i ∈ Ioo ((z' i : ℝ) + s / 2 * (k i : ℝ) - s / 2)
    ((z' i : ℝ) + s / 2 * (k i : ℝ) + s / 2) at h
  have hk' : |(k i : ℝ)| ≤ 12 * (m : ℝ) := by exact_mod_cast hk i
  have hshift : |s / 2 * (k i : ℝ)| ≤ 6 * ((m : ℝ) * s) := by
    rw [abs_mul, abs_of_pos (half_pos hs)]
    exact (mul_le_mul_of_nonneg_left hk' (half_pos hs).le).trans_eq (by ring)
  have h1 := abs_le.mp hshift
  have h2 := abs_le.mp (hz' i)
  have hmS : 0 ≤ (m : ℝ) * s := (mul_pos (zero_lt_one.trans_le hmr) hs).le
  exact ⟨by linarith only [h.1, h1.1, h2.1, hR', hsS, hmS],
    by linarith only [h.2, h1.2, h2.2, hR', hsS, hmS]⟩

/-- The condition `C_cap ≥ 18 C₂` holds for all dimensional constants chosen in the order of
`d.parameters`: a statement at large scales for every `C_cap ≥ b` holds eventually in all
constants (Appendix A). -/
theorem trialCap_eventuallyDim_of_cCap {b : ℝ}
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → ExtraConstants d →
      ℝ → Prop}
    (h : ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η : ℝ), b ≤ E.cCap → Ψ K α T E η) :
    EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun T η => Ψ K α T E η := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h, eventually_ge_atTop b] with cCap h hb
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  specialize h K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [h] with m h
  filter_upwards [h] with η h
  intro T hm
  exact h T hm E η (h₇ ▸ hb)

end IsotropicDrift.Construction

end

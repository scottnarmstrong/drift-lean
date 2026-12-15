/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.ShellNorm
public import IsotropicDrift.Proofs.UpdatePBound.TrialBound
public import IsotropicDrift.Proofs.UpdatePBound.LiftSupport
public import IsotropicDrift.Proofs.UpdatePBound.BallNorm
public import IsotropicDrift.Proofs.UpdateLinReg.TrialJQ
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.UpdateBounds.TrialEnergy
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The shell datum off `𝒲_1` (Section 11), without continuity of the stored trial values

Adapted from `UpdatePBound.ShellBound`: the premise `ContinuousOn (dat.phi ν z)` is dropped, the bound for
`𝒥𝐪_z` being taken from `linreg_jQ_scaled_avgLpNorm_le`.

`‖1_{ℝ^d ∖ 𝒲_1}(a_nᵗ ∇v + ξ)‖_{L^{2d}(D)} ≤ C(1+n) 2^{C(n+10)²} S^{1/2} M / S` on a selected hole
`D`: for a retained trial, `t.gradient`(ii) for `(𝒲_0, 𝒲_1)` and the cap on the load bound
`1_{ℝ^d∖𝒲_1} 𝐪_z` on `B_{4S}(z)` (`trialII_bounds`), the cap bounds `𝒥𝐪_z`
(`trial_jQ_scaled_avgLpNorm_le`), and `shell_norm` adds them with the weights `η_z(x_D)`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The facts of `linreg_shell_bound` at one scale triple. -/
@[expose] def LinregShellFacts (κ κ' : KitConstants d) (A : ℝ → ℝ) (K : DimensionalConstants d) (α : ℝ)
    (T : ScaleParameters K α) : Prop :=
  ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
  LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
  InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 → |σ - 1| ≤ 2 * K.cEff →
  MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
  (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
  (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
    vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
      (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
        vecEuclideanNorm ξ) →
  (∀ z : Fin d → ℤ,
    VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z)) →
  IsUpdateData p kit dat n σ Pm st ω → ν < nSub d → D ∈ selectedHoles p n Pm st ω →
  vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
      (fun y => matTVec (st.coeff ω y) (dvLin p dat n σ Pm st ω ν D y) +
        xiLin p kit dat n σ Pm st ω ν D y)) ≤
    ENNReal.ofReal (A E.cCap * (1 + (n : ℝ)) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
      (ballVolConst d ^ (1 / (2 * (d : ℝ))) * (4 * S) ^ (1 / 2 : ℝ) * (M / S)))

/-- **The shell datum off `𝒲_1`** (Section 11), at a large base scale. -/
theorem linreg_shell_bound (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ (κ' : KitConstants d) (A : ℝ → ℝ), (∀ a > 0, 0 ≤ A a) ∧
      ForHierarchyScales d (LinregShellFacts κ κ' A) := by
  obtain ⟨Cj, hCj0, hCj⟩ := linreg_jQ_scaled_avgLpNorm_le hd κ
  obtain ⟨κ', Cq, hCq, hQ⟩ := trialII_bounds hd
  obtain ⟨Cw, hCw, hweights⟩ := etaPart_weight_bounds hd
  refine ⟨κ', fun a => Cq * a + Cj a, fun a ha => add_nonneg (mul_nonneg hCq.le ha.le)
    (hCj0 a ha), ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hQ (ForHierarchyScales.and hCj
    (ForHierarchyScales.and (updRes_geometry hd) (ForHierarchyScales.and hweights
      (liftZI_ae_support hd κ)))))
  intro K α T ⟨hQ, hCj, hgeo, hweights, hlift⟩
  unfold LinregShellFacts
  intro E η Λ kit dat n σ Pm st ω ν D
  dsimp only
  intro hKit hstand hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hq hdat hν hD
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  obtain ⟨hS1, hSr, hcapβ⟩ := hG.scale ν
  set S := substepScale p n (ν + 1) with hSdef
  have hSpos : 0 < S := by linarith only [hS1]
  set M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < T.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < T.bigL n := div_pos (hr _) (hr _)
    have he : 0 < T.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  have hcapeq : capThreshold p n = E.cCap * M := by
    unfold capThreshold
    rw [hMdef]
    ring
  have hcC : 0 < E.cCap := E.cCap_pos
  have hη1 := (hweights n st S hH hSr hcapβ D.rootCenter).2
  have hdl := hdat.2.2.1
  have hsol : ∀ z : Fin d → ℤ, IsDirichletSolution (eBall (latticePoint z) (6 * S))
      (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) := fun z => ((hdat.2.2.2.2.1 ν hν).1 z).1
  have hf := f_ae_zero_on_holeUnion hdat hν
  have hfD : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ D.carrier → dat.f ν y = 0 :=
    hf.mono fun y hy hyD => hy (mem_iUnion₂.mpr ⟨D, hD.1, hyD⟩)
  have hfmem : ∀ z : Fin d → ℤ, VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (6 * S)) (dat.f ν) := by
    intro z
    have hc := Foundations.HarnackCore.eBall_closure_compact (d := d) (latticePoint z)
      (r := 6 * S) (by linarith only [hSpos])
    have hsub : eBall (latticePoint z) (6 * S) ⊆ closure (eBall (latticePoint z) (6 * S)) :=
      subset_closure
    intro i
    exact (hdat.2.1 ν hν.le _ hc i).mono_measure (Measure.restrict_mono hsub le_rfl)
  -- the constants
  set k2 : ℝ := (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) with hk2
  have hk21 : 1 ≤ k2 := Real.one_le_rpow (by norm_num) (by have := κ'.one_le_C; positivity)
  set ω0 : ℝ := ballVolConst d with hω0
  have hω0nn : 0 ≤ ω0 := ballVolConst_nonneg d
  set W : ℝ := ω0 ^ (1 / (2 * (d : ℝ))) * (4 * S) ^ (1 / 2 : ℝ) * (M / S) with hW
  have hWnn : 0 ≤ W := by positivity
  have hd0 : 0 < d := by omega
  -- the bound for the capped current
  have hKm : MeasurableSet (ballsSet (dilatedBalls p n st.labels 1))ᶜ :=
    (isOpen_biUnion fun β _ =>
      isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet.compl
  have hBq : ∀ z : Fin d → ℤ,
      vecLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ (trialQ p dat n σ Pm st ω ν z)) ≤
      ENNReal.ofReal (Cq * k2 * E.cCap * W) := by
    intro z
    have hcase : capTheta p dat n σ Pm st ω ν z = 0 ∨ capTheta p dat n σ Pm st ω ν z = 1 := by
      unfold capTheta
      split_ifs <;> simp
    rcases hcase with h0 | h1
    · have hQ0 : (fun x => vecEuclideanNorm (vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
          (trialQ p dat n σ Pm st ω ν z) x)) = fun _ => 0 := by
        funext x
        have : trialQ p dat n σ Pm st ω ν z x = 0 := by
          unfold trialQ
          rw [h0, zero_smul]
        simp only [vecIndicator, this, ite_self]
        exact vecEuclideanNorm_eq_zero_iff.mpr rfl
      unfold vecLpNorm
      rw [hQ0]
      simp
    · have hcond : ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S))
          (dat.f ν) ≤ ENNReal.ofReal (capThreshold p n) := by
        by_contra hc
        unfold capTheta at h1
        rw [ite_eq_right (fun hh => hc (le_add_self.trans hh))] at h1
        exact zero_ne_one h1
      rw [hcapeq] at hcond
      have hfavg := ennreal_le_div_of_mul_le hSpos hcond
      have hqeq : vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
          (trialQ p dat n σ Pm st ω ν z) = vecIndicator (ballsSet (dilatedBalls p n st.labels 1))ᶜ
          (fun x => dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x)) := by
        funext x
        simp only [vecIndicator, trialQ, h1, one_smul]
      rw [hqeq, vecLpNorm_eBall_eq hd0 (by positivity : (0 : ℝ) < 4 * S)]
      have hb := hQ E η Λ n σ Pm st ω hH ⟨D, hD.1⟩ hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3
        (latticePoint z) S hSpos (dat.f ν) (hfmem z) hf (dat.phi ν z) (dat.dphi ν z) (hsol z)
      refine (mul_le_mul_right (hb.trans (mul_le_mul_right hfavg _)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hW, hk2]
      ring
  have hj := fun z : Fin d → ℤ => hCj E η Λ kit dat n σ Pm st ω ⟨ν, hν⟩ z hKit hstand hH
    hdat (hq z)
  have hCjc : 0 ≤ Cj E.cCap := hCj0 _ hcC
  have hBj : ∀ z : Fin d → ℤ,
      vecLpNorm (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (jQ p kit dat n σ Pm st ω ν z) ≤
      ENNReal.ofReal (Cj E.cCap * (1 + (n : ℝ)) * W) := by
    intro z
    rw [vecLpNorm_eBall_eq hd0 (by positivity : (0 : ℝ) < 2 * S)]
    have h2 := ennreal_le_div_of_mul_le hSpos (hj z).2
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h24 : (2 * S) ^ (1 / 2 : ℝ) ≤ (4 * S) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hSpos]) (by norm_num)
    have hu : 0 ≤ Cj E.cCap * (1 + (n : ℝ)) * M / S := by positivity
    calc ω0 ^ (1 / (2 * (d : ℝ))) * (2 * S) ^ (1 / 2 : ℝ) * (Cj E.cCap * (1 + (n : ℝ)) * M / S)
        ≤ ω0 ^ (1 / (2 * (d : ℝ))) * (4 * S) ^ (1 / 2 : ℝ) * (Cj E.cCap * (1 + (n : ℝ)) * M / S) := by
          gcongr
      _ = Cj E.cCap * (1 + (n : ℝ)) * W := by rw [hW]; ring
  have hmain := shell_norm (kit := kit) (dat := dat) (σ := σ) (ω := ω) (ν := ν) hd0 _ hKm hG hD.1
    hD.2.1 hfD (fun z => hlift E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hdl (hq z) (hsol z))
    hη1 (Cq * k2 * E.cCap * W) (Cj E.cCap * (1 + (n : ℝ)) * W)
    (by positivity) (by positivity) (fun z _ => hq z) (fun z _ => (hj z).1)
    (fun z _ => hBq z) (fun z _ => hBj z)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hu1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e1 : Cq * k2 * E.cCap * W ≤ (Cq * E.cCap) * (1 + (n : ℝ)) * k2 * W := by
    have : 0 ≤ Cq * k2 * E.cCap * W := by positivity
    nlinarith only [this, hu1, mul_nonneg (mul_nonneg hCq.le hcC.le) (mul_nonneg (by linarith only [hk21] : (0 : ℝ) ≤ k2) hWnn)]
  have e2 : Cj E.cCap * (1 + (n : ℝ)) * W ≤ Cj E.cCap * (1 + (n : ℝ)) * k2 * W := by
    have h := mul_nonneg (mul_nonneg hCjc (by linarith only [hu1] : (0 : ℝ) ≤ 1 + (n : ℝ))) hWnn
    nlinarith only [h, hk21]
  calc Cq * k2 * E.cCap * W + Cj E.cCap * (1 + (n : ℝ)) * W
      ≤ (Cq * E.cCap) * (1 + (n : ℝ)) * k2 * W + Cj E.cCap * (1 + (n : ℝ)) * k2 * W :=
        add_le_add e1 e2
    _ = (Cq * E.cCap + Cj E.cCap) * (1 + (n : ℝ)) * k2 * W := by ring

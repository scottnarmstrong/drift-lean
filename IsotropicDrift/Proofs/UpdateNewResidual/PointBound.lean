/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Proofs.UpdateNewResidual.PoleBound
import IsotropicDrift.Proofs.UpdateNewResidual.PoleShift
import IsotropicDrift.Proofs.UpdateNewResidual.TrialL1
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import IsotropicDrift.Foundations.UpdateKernel.Distribution
import IsotropicDrift.Proofs.UpdateWeights.CurrentMollifier
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The smooth current at an arbitrary point of the ball (Section 11)

`newres_pole_bound` at the net point `x_S`, and the change of pole `x_S → x`
(`newres_pole_shift`), which costs `K S^{-d} |x - x_S| ‖𝒥𝐪_{z₀}‖_{L¹(B_{4S}(z₀))}` with
`‖𝒥𝐪_{z₀}‖_{L¹} ≤ (1 + D(1+n)) |B_{4S}| b₀ / S` (`newres_trial_L1`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem newres_point_bound (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z z₀ : Fin d → ℤ)
        (x xS : Vec d) (i : Fin d) (bstar b₀ δ : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      kit.mollifier = κ.mollifier → LiftSpec κ p kit.lift → κ.Standing p →
      IsAdmissibleHierarchy T n st.labels → InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d →
      capTheta p dat n σ Pm st ω ν z₀ = 1 →
      latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
      vecEuclideanNorm (xS - latticePoint z₀) ≤ S / 2 → vecEuclideanNorm (x - latticePoint z₀) ≤ S / 2 →
      vecEuclideanNorm (x - xS) ≤ δ → 0 ≤ δ →
      xS ∈ latticeNet (latticePoint z) S (substepRatio p n ν) →
      xS ∈ cube (latticePoint z) (workSide p n ν + 2 * S) →
      (∀ z'' : Fin d → ℤ, vecEuclideanNorm (xS - latticePoint z₀) ≤
        vecEuclideanNorm (xS - latticePoint z'')) →
      (∀ j ∈ oldRoots p st, j.radius ≤ bstar) → 0 ≤ bstar → 0 ≤ b₀ →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S)) (trialQ p dat n σ Pm st ω ν z₀) →
      ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S))
        (vecIndicator (Vext p st.labels) (trialQ p dat n σ Pm st ω ν z₀)) ≤
        ENNReal.ofReal b₀ →
      -- (H-cmp): `e.upd.compare` (Section 11) for the test pairs `(0, S Φ_S(x - ·) e_i)`
      (∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d) (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d)
          (Y a : (Fin d → ℤ) → Vec d),
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (fun _ => 1)
          (currentTest kit.mollifier S i' x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
          (fun y => matVecMul (trialCoeff σ Pm st ω y)
            (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y))
          (fun _ => 0) (fun _ => 0) (fun _ => 0) Ψ DΨ →
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        (∀ k, (inSelector p n ν (latticePoint z₀') (cellCenter p n z k) →
            a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
              (currentTest kit.mollifier S i' x y + Dw y)) ∧
          (¬ inSelector p n ν (latticePoint z₀') (cellCenter p n z k) → a k = 0)) →
        |(∫ y in eBall (latticePoint z₀') (6 * S), vecDot (dat.f ν y)
              (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y + DΨ y)) -
            ∑ᶠ k, vecDot (a k) (Y k)| ≤
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν) →
      -- (H-sub): the substep test `e.substep.tests` at `z`
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      |S * ∫ y, mollifierScaled kit.mollifier S (x - y) *
          jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
        p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν +
          ovBound p n ν + C * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S := by
  obtain ⟨Cp, hCp, hpole⟩ := newres_pole_bound hd κ
  obtain ⟨D, hD, hL1⟩ := newres_trial_L1 hd κ
  obtain ⟨Ks, hKs, hshift⟩ := newres_pole_shift κ.mollifier_spec hd
  set V1 : ℝ := (volume (eBall (0 : Vec d) 1)).toReal with hV1
  have hV1nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨Cp + Ks * 4 ^ d * V1 * (1 + D), by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hpole
    (ForHierarchyScales.and hL1 (update_partition_scale_margins hd)))
  intro K' α T ⟨hpole', hL1', hmargin⟩ E η Λ kit dat n σ Pm st ω ν z z₀ x xS i bstar b₀ δ
  dsimp only
  intro hMoll hKit hstand hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat hν hcap hz₀ hxS hx hxδ hδ0
    hnet hcube hnear hbstar hbstar0 hb₀0 hq hb₀ hcmp hsub
  set p : ConstructionParams d := ⟨K', E, α, T, η, Λ⟩ with hp
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨hS1, -, -, -⟩ := hmargin E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have h1 := hpole' E η Λ kit dat n σ Pm st ω ν z z₀ xS i bstar b₀ hMoll hKit hstand hH hω hΛ1 hΛ
    hσ hPm hrep hρ hskew hH3 hdat hν hcap hz₀ hxS hnet hcube hnear hbstar hbstar0 hb₀0 hq hb₀
    hcmp hsub
  obtain ⟨hJmem, -, hrest⟩ := hL1' E η Λ kit dat n σ Pm st ω ν z₀ b₀ hKit hstand hH hdat.2.2.1 hq
    ((hdat.2.2.2.2.1 ν hν).1 z₀).1
  obtain ⟨-, hjL1⟩ := hrest hb₀0 hb₀
  rw [hMoll] at h1 ⊢
  set B' := eBall (latticePoint z₀) (2 * S) with hB'
  have hB'm : MeasurableSet B' := (testPair_isOpen_eBall _ _).measurableSet
  have hB'b : Bornology.IsBounded B' := testPair_isBounded_eBall _ _
  have hgint : Integrable (fun y => jQ p kit dat n σ Pm st ω ν z₀ y i) (volume.restrict B') := by
    have := testPair_finite_restrict_eBall (latticePoint z₀) (2 * S)
    have hsub : B' ⊆ eBall (latticePoint z₀) (4 * S) :=
      testPair_eBall_mono _ (by linarith only [hS])
    exact ((hJmem i).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable
      (by exact_mod_cast (show 1 ≤ 2 * d by omega))
  have hk0 : ∀ x' : Vec d, vecEuclideanNorm (x' - latticePoint z₀) ≤ S / 2 →
      ∀ y ∉ B', mollifierScaled κ.mollifier S (x' - y) = 0 := by
    intro x' hx' y hy
    refine Foundations.UpdateKernel.mollifierScaled_eq_zero κ.mollifier_spec hS ?_
    have h1 : 2 * S ≤ vecEuclideanNorm (y - latticePoint z₀) := not_lt.mp hy
    have h2 : vecEuclideanNorm (y - latticePoint z₀) ≤
        vecEuclideanNorm (y - x') + vecEuclideanNorm (x' - latticePoint z₀) := by
      have := vecEuclideanNorm_add_le (y - x') (x' - latticePoint z₀)
      rwa [sub_add_sub_cancel] at this
    rw [vecEuclideanNorm_sub_comm y x'] at h2
    linarith only [h1, h2, hx', hS]
  have hsh := hshift (S := S) hS x xS hB'm hB'b hgint (hk0 x hx) (hk0 xS hxS)
  have hvolB : (volume (eBall (latticePoint z₀) (4 * S))).toReal = (4 * S) ^ d * V1 := by
    have h := volume_eBall_scale (0 : Vec d) (latticePoint z₀) one_pos (by positivity : 0 < 4 * S)
    rw [div_one] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hsub4 : B' ⊆ eBall (latticePoint z₀) (4 * S) := testPair_eBall_mono _ (by linarith only [hS])
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL1real : ∫ y in B', |jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
      (1 + D * (1 + (n : ℝ))) * b₀ / S * ((4 * S) ^ d * V1) := by
    have hfinU : ENNReal.ofReal ((1 + D * (1 + (n : ℝ))) * b₀ / S) *
        volume (eBall (latticePoint z₀) (4 * S)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_eBall_ne_top _ _)
    have hfin1 : (∫⁻ y in eBall (latticePoint z₀) (4 * S),
        ENNReal.ofReal (vecEuclideanNorm (jQ p kit dat n σ Pm st ω ν z₀ y))) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinU hjL1
    calc ∫ y in B', |jQ p kit dat n σ Pm st ω ν z₀ y i|
        = (∫⁻ y in B', ENNReal.ofReal |jQ p kit dat n σ Pm st ω ν z₀ y i|).toReal :=
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (continuous_abs.comp_aestronglyMeasurable hgint.aestronglyMeasurable)
      _ ≤ (∫⁻ y in eBall (latticePoint z₀) (4 * S),
          ENNReal.ofReal (vecEuclideanNorm (jQ p kit dat n σ Pm st ω ν z₀ y))).toReal := by
          refine ENNReal.toReal_mono hfin1 ?_
          refine lintegral_mono' (Measure.restrict_mono hsub4 le_rfl) fun y => ?_
          exact ENNReal.ofReal_le_ofReal (abs_apply_le_vecEuclideanNorm _ i)
      _ ≤ (ENNReal.ofReal ((1 + D * (1 + (n : ℝ))) * b₀ / S) *
          volume (eBall (latticePoint z₀) (4 * S))).toReal := ENNReal.toReal_mono hfinU hjL1
      _ = _ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hvolB]
  have hSd : S ^ (-(d : ℝ)) * (4 * S) ^ d = 4 ^ d := by
    rw [Real.rpow_neg hS.le, Real.rpow_natCast, mul_pow]
    field_simp
  have hshift' : |S * (∫ y, mollifierScaled κ.mollifier S (x - y) *
          jQ p kit dat n σ Pm st ω ν z₀ y i) -
        S * ∫ y, mollifierScaled κ.mollifier S (xS - y) * jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
      Ks * 4 ^ d * V1 * (1 + D * (1 + (n : ℝ))) * δ * b₀ / S := by
    refine hsh.trans ?_
    have hI0 : 0 ≤ ∫ y in B', |jQ p kit dat n σ Pm st ω ν z₀ y i| :=
      setIntegral_nonneg hB'm fun _ _ => abs_nonneg _
    calc Ks * S ^ (-(d : ℝ)) * vecEuclideanNorm (x - xS) * ∫ y in B', |jQ p kit dat n σ Pm st ω ν z₀ y i|
        ≤ Ks * S ^ (-(d : ℝ)) * δ * ((1 + D * (1 + (n : ℝ))) * b₀ / S * ((4 * S) ^ d * V1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hxδ (by positivity)) hL1real hI0
            (by positivity)
      _ = Ks * (S ^ (-(d : ℝ)) * (4 * S) ^ d) * V1 * (1 + D * (1 + (n : ℝ))) * δ * b₀ / S := by
          ring
      _ = _ := by rw [hSd]
  have hDn : 1 + D * (1 + (n : ℝ)) ≤ (1 + D) * (1 + (n : ℝ)) := by nlinarith only [hD, hn0]
  have hb₀S : 0 ≤ b₀ / S := div_nonneg hb₀0 hS.le
  rw [abs_le] at h1 hshift' ⊢
  have e1 : Ks * 4 ^ d * V1 * (1 + D * (1 + (n : ℝ))) * δ * b₀ / S ≤
      Ks * 4 ^ d * V1 * ((1 + D) * (1 + (n : ℝ))) * δ * b₀ / S := by
    have : 0 ≤ Ks * 4 ^ d * V1 * δ * (b₀ / S) := by positivity
    calc Ks * 4 ^ d * V1 * (1 + D * (1 + (n : ℝ))) * δ * b₀ / S =
          (1 + D * (1 + (n : ℝ))) * (Ks * 4 ^ d * V1 * δ * (b₀ / S)) := by ring
      _ ≤ ((1 + D) * (1 + (n : ℝ))) * (Ks * 4 ^ d * V1 * δ * (b₀ / S)) :=
          mul_le_mul_of_nonneg_right hDn this
      _ = _ := by ring
  have e2 : Cp * (1 + (n : ℝ)) * bstar * b₀ / S ≤ Cp * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S := by
    have : 0 ≤ Cp * (1 + (n : ℝ)) * δ * (b₀ / S) := by positivity
    have eq : Cp * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S =
        Cp * (1 + (n : ℝ)) * bstar * b₀ / S + Cp * (1 + (n : ℝ)) * δ * (b₀ / S) := by ring
    rw [eq]; linarith only [this]
  have e3 : Ks * 4 ^ d * V1 * ((1 + D) * (1 + (n : ℝ))) * δ * b₀ / S +
      Cp * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S ≤
      (Cp + Ks * 4 ^ d * V1 * (1 + D)) * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S := by
    have : 0 ≤ Ks * 4 ^ d * V1 * (1 + D) * (1 + (n : ℝ)) * bstar * (b₀ / S) := by positivity
    have eq : (Cp + Ks * 4 ^ d * V1 * (1 + D)) * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S =
        Ks * 4 ^ d * V1 * ((1 + D) * (1 + (n : ℝ))) * δ * b₀ / S +
          Cp * (1 + (n : ℝ)) * (bstar + δ) * b₀ / S +
          Ks * 4 ^ d * V1 * (1 + D) * (1 + (n : ℝ)) * bstar * (b₀ / S) := by ring
    rw [eq]; linarith only [this]
  constructor <;> nlinarith only [h1.1, h1.2, hshift'.1, hshift'.2, e1, e2, e3]

end IsotropicDrift.Construction

end

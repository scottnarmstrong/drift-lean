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
import IsotropicDrift.Proofs.UpdateNewResidual.TestPairCurrent
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdateKernel.Distribution
import IsotropicDrift.Proofs.UpdateWeights.CurrentIdentify
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.UpdateNewResidual.AnnulusTerm
import IsotropicDrift.Proofs.UpdateNewResidual.PoleShift
import IsotropicDrift.Proofs.UpdateNewResidual.TrialL1
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import IsotropicDrift.Proofs.UpdateTestPair.Existence
import IsotropicDrift.Proofs.UpdateTestPair.Identity

/-!
# The smooth current at a net point (Section 11)

For a net point `x_S` (so that the weights of the family *smooth currents* of the substep test
are those of `IsCurrentWeight`) and the integer point `z₀` nearest to it:
`S |Φ_S * 𝒥𝐪_{z₀}(x_S)·e_i| ≤ r^{-0.18τ} l d_ν + e_ov + C (1+n) (b_*/S) b₀`.
This chains the vector identity `e.upd.vector` for the test pair `(0, S Φ_S(x_S - ·) e_i)`, the
comparison `e.upd.compare` (hypothesis `(H-cmp)`), the substep test `e.substep.tests`
(hypothesis `(H-sub)`), and the bound of the annulus term.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- `∫_{B_{6S}} 𝐕·g = S ∫ Φ_S(x - y) g_i(y) dy` for `𝐕 = S Φ_S(x - ·) e_i`, `|x - z| ≤ S/2`. -/
private theorem newres_pairing {Φ : Vec d → ℝ} (hΦ : MollifierSpec Φ) {S : ℝ} (hS : 0 < S)
    (z x : Vec d) (hx : vecEuclideanNorm (x - z) ≤ S / 2) (i : Fin d) (g : Vec d → Vec d) :
    ∫ y in eBall z (6 * S), vecDot (currentTest Φ S i x y) (g y) =
      S * ∫ y, mollifierScaled Φ S (x - y) * g y i := by
  have hdot : ∀ y, vecDot (currentTest Φ S i x y) (g y) =
      S * (mollifierScaled Φ S (x - y) * g y i) := by
    intro y
    simp only [vecDot, currentTest, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hzero : ∀ y ∉ eBall z (6 * S), vecDot (currentTest Φ S i x y) (g y) = 0 := by
    intro y hy
    have h1 : vecEuclideanNorm (y - z) ≥ 6 * S := not_lt.mp hy
    have h2 : vecEuclideanNorm (x - y) ≥ S := by
      have := vecEuclideanNorm_add_le (y - z) (x - y)
      have h3 : vecEuclideanNorm (y - z) ≤ vecEuclideanNorm (y - x) + vecEuclideanNorm (x - z) := by
        have := vecEuclideanNorm_add_le (y - x) (x - z)
        rwa [sub_add_sub_cancel] at this
      rw [vecEuclideanNorm_sub_comm y x] at h3
      linarith only [h1, h3, hx, hS]
    have hk : mollifierScaled Φ S (x - y) = 0 := Foundations.UpdateKernel.mollifierScaled_eq_zero hΦ hS h2
    rw [hdot, hk]; simp
  calc ∫ y in eBall z (6 * S), vecDot (currentTest Φ S i x y) (g y) =
        ∫ y in eBall z (6 * S), S * (mollifierScaled Φ S (x - y) * g y i) := by
        simp only [hdot]
    _ = ∫ y, S * (mollifierScaled Φ S (x - y) * g y i) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [← hdot]; exact hzero y hy
    _ = _ := integral_const_mul _ _

theorem newres_pole_bound (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
        (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (z z₀ : Fin d → ℤ)
        (xS : Vec d) (i : Fin d) (bstar b₀ : ℝ),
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
      vecEuclideanNorm (xS - latticePoint z₀) ≤ S / 2 →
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
      |S * ∫ y, mollifierScaled kit.mollifier S (xS - y) *
          jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
        p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν +
          ovBound p n ν + C * (1 + (n : ℝ)) * bstar * b₀ / S := by
  obtain ⟨D, hD, hL1⟩ := newres_trial_L1 hd κ
  obtain ⟨Ctp, hCtp, htp⟩ := newres_testPair_current κ.mollifier_spec hd
  obtain ⟨K, hK, hKlip⟩ := newres_kernel_lip κ.mollifier_spec hd
  set V1 : ℝ := (volume (eBall (0 : Vec d) 1)).toReal with hV1
  have hV1nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨1.62 * K * D * 4 ^ d * V1, by positivity, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hL1
    (ForHierarchyScales.and (testPair_vector_identity hd κ)
    (ForHierarchyScales.and (testPair_exists_Psi hd)
    (ForHierarchyScales.and (update_partition_scale_margins hd) (annIndex_finite hd)))))
  intro K' α T ⟨hL1', hvec, hPsi, hmargin, hfinite⟩ E η Λ kit dat n σ Pm st ω ν z z₀ xS i bstar b₀
  dsimp only
  intro hMoll hKit hstand hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat hν hcap hz₀ hxz hnet
    hcube hnear hbstar hbstar0 hb₀0 hq hb₀ hcmp hsub
  set p : ConstructionParams d := ⟨K', E, α, T, η, Λ⟩ with hp
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨hS1, -, -, -⟩ := hmargin E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hΦ : MollifierSpec kit.mollifier := hMoll ▸ κ.mollifier_spec
  have hσ0 : 0 < σ := by linarith only [(abs_le.mp hσ).1, K'.cEff_le]
  rw [hMoll] at hcmp ⊢
  -- the Dirichlet solution of the current problem and the test pair
  obtain ⟨w, Dw, hsol⟩ := newres_current_exists κ.mollifier_spec hd hS z₀ i xS
  obtain ⟨tp, hV, ha, hFae⟩ := htp p st hσ0 hS z₀ xS i hxz w Dw hsol
  have hdlam := hdat.2.2.1
  obtain ⟨Ψ, DΨ, hΨ⟩ := hPsi E η Λ n σ Pm st ω S Ctp z₀ dat.dlam hH hω hΛ1 hσ0 hPm hrep hρ hskew
    hdlam tp
  have hqeq : trialQ p dat n σ Pm st ω ν z₀ =
      testQstar σ Pm st ω (dat.f ν) (dat.dphi ν z₀) := by
    funext x; simp [trialQ, testQstar, hcap]
  have hjq : ∀ x, testJq p kit S z₀ σ Pm st ω (dat.f ν) (dat.dphi ν z₀) dat.dlam x =
      jQ p kit dat n σ Pm st ω ν z₀ x := by
    intro x
    simp only [testJq, jQ, testWstar, liftZI, hqeq]
    rfl
  have htrial := ((hdat.2.2.2.2.1 ν hν).1 z₀).1
  obtain ⟨-, -, -, -, hid⟩ := hvec E η Λ kit n σ Pm st ω ν Ctp z₀ dat.dlam (dat.f ν)
    (dat.phi ν z₀) Ψ (dat.dphi ν z₀) DΨ hKit hstand hH (hdat.2.1 ν hν.le) hdlam tp htrial
    (hqeq ▸ hq) hΨ
  rw [hV] at hid hΨ
  rw [ha] at hΨ
  simp only [ha, zero_mul, integral_zero, sub_zero] at hid
  have hjq' := hjq
  rw [hSdef, hp] at hjq'
  simp only [hjq'] at hid
  rw [newres_pairing κ.mollifier_spec hS (latticePoint z₀) xS hxz i] at hid
  -- the annulus term
  have hw_eq : ∀ j : Label d, testWstar p kit σ Pm st ω (dat.f ν) (dat.dphi ν z₀) dat.dlam j =
      liftZI p kit dat n σ Pm st ω ν z₀ j := by
    intro j; simp only [testWstar, liftZI, hqeq]
  have hw_eq' := hw_eq
  rw [hp] at hw_eq'
  simp only [hw_eq'] at hid
  have hP : S * (∫ y, mollifierScaled κ.mollifier S (xS - y) *
        jQ p kit dat n σ Pm st ω ν z₀ y i) =
      (∫ y in eBall (latticePoint z₀) (6 * S), vecDot (dat.f ν y)
        (testVtilde p st S z₀ dat.dlam (currentTest κ.mollifier S i xS) y + DΨ y)) -
      ∑ᶠ j ∈ annIndex p st S z₀, ∫ y in eBall (latticePoint z₀) (6 * S),
        vecDot (currentTest κ.mollifier S i xS y - currentTest κ.mollifier S i xS j.center)
          (liftZI p kit dat n σ Pm st ω ν z₀ j y) := hid
  have hfin := hfinite n st hH p S z₀
  -- the annulus term
  obtain ⟨hJmem, hLsupp, hrest⟩ := hL1' E η Λ kit dat n σ Pm st ω ν z₀ b₀ hKit hstand hH hdlam hq
    htrial
  obtain ⟨hL1sum, -⟩ := hrest hb₀0 hb₀
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hL1sum
  have hvolB : (volume (eBall (latticePoint z₀) (4 * S))).toReal = (4 * S) ^ d * V1 := by
    have h := volume_eBall_scale (0 : Vec d) (latticePoint z₀) one_pos (by positivity : 0 < 4 * S)
    rw [div_one] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hAnn : |∑ᶠ j ∈ annIndex p st S z₀, ∫ y in eBall (latticePoint z₀) (6 * S),
        vecDot (currentTest κ.mollifier S i xS y - currentTest κ.mollifier S i xS j.center)
          (liftZI p kit dat n σ Pm st ω ν z₀ j y)| ≤
      1.62 * K * D * 4 ^ d * V1 * (1 + (n : ℝ)) * bstar * b₀ / S := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hBtop : ENNReal.ofReal (D * (1 + (n : ℝ)) * b₀ / S) * volume (eBall (latticePoint z₀) (4 * S))
        ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_eBall_ne_top _ _)
    have hM : 0 ≤ K * S ^ (-(d : ℝ)) * (1.62 * bstar) := by positivity
    have h := newres_annulus_term (t := hfin.toFinset)
      (currentTest κ.mollifier S i xS) (fun j => liftZI p kit dat n σ Pm st ω ν z₀ j)
      (eBall (latticePoint z₀) (6 * S)) hM hBtop ?_ (fun j hj => (hLsupp j (hfin.mem_toFinset.mp hj)).1)
      (fun j hj => (hLsupp j (hfin.mem_toFinset.mp hj)).2) hL1sum
    · refine h.trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hvolB]
      have hpow : S ^ (-(d : ℝ)) * S ^ d = 1 := by
        rw [Real.rpow_neg hS.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hS.ne')]
      calc K * S ^ (-(d : ℝ)) * (1.62 * bstar) * (D * (1 + (n : ℝ)) * b₀ / S * ((4 * S) ^ d * V1))
          = 1.62 * K * D * 4 ^ d * V1 * (1 + (n : ℝ)) * bstar * b₀ / S *
            (S ^ (-(d : ℝ)) * S ^ d) := by rw [mul_pow]; ring
        _ = _ := by rw [hpow, mul_one]
    · intro j hj y hy
      have hjI : j ∈ annIndex p st S z₀ := hfin.mem_toFinset.mp hj
      have hjr := hbstar j hjI.1
      have h1 := hKlip hS (xS - y) (xS - j.center) 0
      have hdiff : vecEuclideanNorm (currentTest κ.mollifier S i xS y -
          currentTest κ.mollifier S i xS j.center) =
          |S * mollifierScaled κ.mollifier S (xS - y) -
            S * mollifierScaled κ.mollifier S (xS - j.center)| := by
        rw [currentTest_eq_smul, currentTest_eq_smul, ← sub_smul, vecEuclideanNorm_smul]
        have : (Pi.single i (1 : ℝ) : Vec d) = basisVec i := rfl
        rw [this, vecEuclideanNorm_basisVec, mul_one]
      rw [hdiff]
      simp only [sub_zero] at h1
      refine h1.trans ?_
      have hyc : vecEuclideanNorm (y - j.center) < 1.62 * j.radius := hy.2
      have h2 : vecEuclideanNorm ((xS - y) - (xS - j.center)) ≤ 1.62 * bstar := by
        rw [show xS - y - (xS - j.center) = -(y - j.center) by abel, vecEuclideanNorm_neg]
        linarith only [hyc, hjr]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the substep test and the comparison
  classical
  obtain ⟨Y, hY, hYb⟩ := hsub
  set a : (Fin d → ℤ) → Vec d := fun k =>
    if inSelector p n ν (latticePoint z₀) (cellCenter p n z k) then
      ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
        (currentTest κ.mollifier S i xS y + Dw y) else 0 with ha_def
  have hIsCur : IsCurrentWeight p kit n ν z a := by
    refine ⟨xS, i, z₀, w, Dw, hnet, hcube, hnear, ?_, fun k => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · have : (fun y => (S * mollifierScaled kit.mollifier S (xS - y)) •
          (Pi.single i (1 : ℝ) : Vec d)) = currentTest κ.mollifier S i xS := by
        rw [hMoll]; funext y; exact (currentTest_eq_smul S i xS y).symm
      rw [this]; exact hsol
    · simp only [ha_def, hs, ite_true, hMoll, currentTest_eq_smul]
      rfl
    · simp only [ha_def, hs, ite_false]
  have hsumb := hYb a (Or.inr hIsCur)
  have hcmp' := hcmp z₀ hz₀ xS i hxz w Dw Ψ DΨ Y a hsol hΨ hY
    (fun k => ⟨fun hs => by simp only [ha_def, hs, ite_true], fun hs => by
      simp only [ha_def, hs, ite_false]⟩)
  rw [hP]
  have h1 := abs_le.mp hcmp'
  have h2 := abs_le.mp hsumb
  have h3 := abs_le.mp hAnn
  rw [abs_le]
  have hov : ovBound p n ν = p.S.r n ^ (0.99 * p.K.delta1 p.α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) *
      substepD p n ν := rfl
  rw [hov]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end IsotropicDrift.Construction

end

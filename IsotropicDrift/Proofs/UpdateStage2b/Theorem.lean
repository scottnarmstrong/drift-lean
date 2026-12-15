/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Proofs.UpdateStage2b.Assembly
import IsotropicDrift.Proofs.UpdateStage2b.Bound
import IsotropicDrift.Proofs.UpdateStage2b.Coefficient
import IsotropicDrift.Proofs.UpdateCompetitor.Expand
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Stage 2 of the comparison: `e.upd.local` (Section 11)

For a test pair `(a, V)` with `F = V + ∇Ψ̄`, and cells carrying `e.upd.energy` and `e.upd.H`,
there are the initial competitor `Ψ⁰` of Stage 1 (with `e.upd.expand`) and the function
`Ψ_# = s2Psi …` (with the solutions `m_i = mf (D̂_i)` and the root points `x_i = s2bRoot U D̂_i`)
such that

* `Ψ_# ∈ H¹₀(U)`, `Ψ_# = Ψ⁰` off `⋃ D_i`, `Ψ_# - Ψ⁰ ∈ H¹₀(⋃ D_i)`;
* `∇·A(Ṽ + ∇Ψ_#) = 0` in `⋃ D_i`, `A = a_n^Z`, and `A(Ṽ + ∇Ψ_#)·∇ψ` is integrable on `U`
  for `ψ ∈ H¹₀(U)`;
* on each `D_i`, `m_i` solves `-∇·A∇m_i = ∇·A(k_i + ∇d̃_i)` in `H¹₀(D_i)`, and `∇d̃_i = 0` on
  `H(3.20)` and on `𝒦_n`;
* `‖1_{ℝ^d ∖ ⋃ 𝒟_n} ∇(Ψ_# - Ψ⁰)‖_{L²(U)} ≤ Λ_n² r^{-0.2τ} S^{1-d/2}` with
  `Λ_n = C_d^{n+1}`, `C_d = E.cDepth` large after the constants of the data (`s2b_e_upd_local`).

The inputs of the cells are: `H¹` regularity on `2W`, `∇·A∇u_W = 0` on `2W`, `e.upd.energy` on
`3W/2` with constant `C_E` and `e.upd.H` on `7W/4` with `κ = r^{-0.22τ}` (cells with
`2W ⊆ 𝒫_n^-` carry `u_W = p_W · y`). The volume of the strip is the conclusion of
`cmp_strip_volume`, with constant `C_v`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

/-- The prefix `ForParamsK` joined with a statement under `ForHierarchyScales`, with a lower
bound `T κ ≤ C_d` on the depth constant. -/
private theorem s2b_forParamsK
    {Ψ₁ Ψ : KitConstants d → ℝ → ConstructionParams d → Kit d → Prop}
    {Φ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h₁ : ForParamsK Ψ₁) (h₂ : ForHierarchyScales d Φ) (T : KitConstants d → ℝ)
    (h₃ : ∀ (κ : KitConstants d) (C : ℝ) (p : ConstructionParams d) (kit : Kit d),
      T κ ≤ p.E.cDepth → Ψ₁ κ C p kit → Φ p.K p.α p.S → Ψ κ C p kit) :
    ForParamsK Ψ :=
  forParamsK_of_and_threshold_depth (Γ := Unit) (P := fun _ => True) (Ψ₂ := fun _ _ => Φ)
    (fun κ _ _ => T κ) h₁ (fun _ => ⟨(), trivial, h₂⟩)
    fun κ _ C K E α _ _ hT _ _ => ⟨0, fun S _ η Lam _ _ _ kit _ hP1 hP2 =>
      h₃ κ C ⟨K, E, α, S, η, Lam⟩ kit hT hP1 hP2⟩

/-- `(5 C^{n+1} + 5)(1+n) Q ≤ C_d^{2(n+1)}` when `20 C (Q+1) ≤ C_d`. -/
private theorem s2b_absorb {C Q cD : ℝ} (hC : 1 ≤ C) (hQ : 0 ≤ Q) (hcD : 20 * C * (Q + 1) ≤ cD)
    (n : ℕ) : (5 * C ^ (n + 1) + 5) * (1 + n) * Q ≤ (cD ^ (n + 1)) ^ 2 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h1 : 5 * C ^ (n + 1) + 5 ≤ 10 * C ^ (n + 1) := by
    have := one_le_pow₀ hC (n := n + 1)
    linarith only [this]
  have h2 : (1 + (n : ℝ)) ≤ 2 ^ (n + 1) := by
    have h : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
    have h' : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one, add_comm] at h'
    exact h'
  have h3 : Q ≤ (Q + 1) ^ (n + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left hQ) (Nat.succ_ne_zero n))
  have h4 : (10 : ℝ) ≤ 10 ^ (n + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have h5 : (5 * C ^ (n + 1) + 5) * (1 + n) * Q ≤
      (10 ^ (n + 1) * C ^ (n + 1)) * 2 ^ (n + 1) * (Q + 1) ^ (n + 1) := by
    have a : 5 * C ^ (n + 1) + 5 ≤ 10 ^ (n + 1) * C ^ (n + 1) :=
      h1.trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hC0 _))
    exact mul_le_mul (mul_le_mul a h2 (by positivity) (by positivity)) h3 hQ (by positivity)
  have h6 : (10 ^ (n + 1) * C ^ (n + 1)) * 2 ^ (n + 1) * (Q + 1) ^ (n + 1) =
      (20 * C * (Q + 1)) ^ (n + 1) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have h20 : 1 ≤ 20 * C * (Q + 1) := by
    have := mul_le_mul hC (le_add_of_nonneg_left hQ : (1 : ℝ) ≤ Q + 1) zero_le_one hC0
    linarith only [this]
  have hcD1 : 1 ≤ cD := h20.trans hcD
  refine (h5.trans_eq h6).trans ((pow_le_pow_left₀ (zero_le_one.trans h20) hcD _).trans ?_)
  exact le_self_pow₀ (one_le_pow₀ hcD1) two_ne_zero

/-- **`p.update`, Step 5, Stage 2: `e.upd.local`** (Section 11). The constant `C` of the prefix
is the constant of `e.upd.expand`; `C_F` is the constant of the test pair, `C_E` of
`e.upd.energy` and `C_v` of the strip volume. -/
theorem s2b_e_upd_local (hd : 3 ≤ d) {π : Vec d → ℝ} (hπ : PartitionSpec π)
    (CF CE Cv : ℝ) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE) (hCv : 0 ≤ Cv) :
    ForParamsK fun _ C p kit =>
      ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (σ : ℝ) (Pm : Set (Vec d))
        (z z0 : Fin d → ℤ),
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      let U := eBall (latticePoint z0) (6 * S)
      -- the stage: the state `𝒮(n)`, the coefficient `A = a_n^Z` and the strip
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 st.labels),
        OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)) →
      volume (cmpSigmaHPlus U Pm H ∩ U) ≤
        ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1)) →
      ∀ dlam : Label d → Vec d → Vec d,
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      -- the test pair
      ∀ (V F : Vec d → Vec d) (Ψbar : H10Function U),
      ContDiff ℝ 1 V → tsupport V ⊆ eBall (latticePoint z0) (2 * S) →
      (∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ CF * S ^ (-(d : ℝ))) →
      (∀ᵐ y ∂volume.restrict U, F y = V y + Ψbar.toH1Function.grad y) →
      (∀ y ∈ U, vecEuclideanNorm (F y) ≤ CF * S ^ (1 - (d : ℝ))) →
      (∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (F y - F y') ≤
        CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (y - y'))) →
      -- the cells
      ∀ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
        VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
        HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * H)),
          ∫ y in cube (cellCenter p n z k) (2 * H),
            vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y)) (ψ.toH1Function.grad y) = 0) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * H))
            (vecIndicator (Vext p st.labels) (Du k)) ≤
          ENNReal.ofReal (CE * vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)) *
            Real.sqrt (H ^ d))) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * H))
            (fun x => |u k x - vecDot (cmpSlope H F (cellCenter p n z k)) x|) ≤
          ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
            vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)))) →
      ∃ (g : Vec d → ℝ) (Ψ0 : H10Function U) (mf : Set (Vec d) → Vec d → ℝ)
          (DΨs : Vec d → Vec d),
        let Ψs := s2Psi p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
          (s2bRoot U) mf
        -- Stage 1: `Ψ⁰` and `e.upd.expand`
        g =ᵐ[volume.restrict U] Ψbar.toH1Function.toFun ∧
        Ψ0.toH1Function.toFun = competitorPsi p st π n ν z z0 Pm g F u ∧
        (∀ᵐ y ∂volume.restrict U,
          let R := cmpVtilde p st dlam S z0 V y + Ψ0.toH1Function.grad y - F y -
            cmpCellSum p st π n ν z z0 Pm F u Du y
          vecEuclideanNorm R ≤ C * CF * (1 + n) * S ^ (1 - (d : ℝ)) ∧
          (y ∉ cmpSigmaH U Pm H → vecEuclideanNorm R ≤
            C * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) * S ^ (1 - (d : ℝ)))) ∧
        -- Stage 2: `Ψ_#`
        IsW10pIn 2 U Ψs DΨs ∧
        IsW10pIn 2 (testHoleSet st U) (fun y => Ψs y - Ψ0.toH1Function.toFun y)
          (fun y => DΨs y - Ψ0.toH1Function.grad y) ∧
        (∀ y, y ∉ testHoleSet st U →
          Ψs y = Ψ0.toH1Function.toFun y ∧ DΨs y = Ψ0.toH1Function.grad y) ∧
        (∀ ψ : H10Function (testHoleSet st U),
          IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y))
              (testHoleSet st U) ∧
          ∫ y in testHoleSet st U, vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) = 0) ∧
        (∀ ψ : H10Function U,
          IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y)) U) ∧
        -- `m_i` and the fill `d̃_i` on every `D_i`
        (∀ C ∈ s2bComps st U, ∃ Dm DF : Vec d → Vec d,
          IsDirichletSolution (U ∩ C) (trialCoeff σ Pm st ω)
            (fun y => matVecMul (trialCoeff σ Pm st ω y)
              (s2Ki p st π n ν z z0 Pm U dlam S V (s2bRoot U C) y + DF y))
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (mf C) Dm ∧
          IsW10pIn 2 (U ∩ C)
            (fun y => s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
                (s2bRoot U C) y -
              s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (s2bRoot U C) y)
            (fun y => DF y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
              (s2bRoot U C) y) ∧
          (∀ᵐ y ∂volume.restrict (U ∩ C),
            (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧
              (y ∈ closure (oldObstacle p st.labels) → DF y = 0))) ∧
        -- `e.upd.local`
        vecLpNorm 2 U (vecIndicator (holeUnion p st)ᶜ
            (fun y => DΨs y - Ψ0.toH1Function.grad y)) ≤
          ENNReal.ofReal ((p.E.cDepth ^ (n + 1)) ^ 2 *
            p.S.r n ^ (-(0.2 * p.K.tau p.α)) * S ^ (1 - (d : ℝ) / 2)) := by
  obtain ⟨Cx, hCx, hexp⟩ := competitor_expand hd hπ
  obtain ⟨Cπ, hCπ0, hCπ, -, -⟩ := exists_cmpProfile_bound hπ
  obtain ⟨Cb, hCb0, hCb⟩ := exists_cmpCellWeight_bounds hπ
  obtain ⟨Cl, hCl0, hCl⟩ := exists_cmpCellWeight_eucLip hπ
  set Cπ1 := max Cb Cl with hCπ1def
  set C' := max Cx 1 with hC'def
  set Qc := s2bCtot d Cπ Cπ1 C' Cv * CF * (1 + CE) with hQcdef
  have hQc : 0 ≤ Qc := by
    rw [hQcdef]
    have := s2bCtot_nonneg d hCπ0 Cπ1 C' Cv
    positivity
  have h1 : ForParamsK fun κ _ p kit => κ.Standing p ∧ FillIISpec κ p kit.fillComp ∧
      p.K.cEff ≤ 1 / 8 ∧ 1 ≤ p.Lam :=
    UpdateCells.forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl)
      fun _ _ _ hstand hfill hc hL _ _ _ _ _ _ => ⟨hstand, hfill, hc, hL⟩
  -- the prefix, with the constant `C'` of `e.upd.expand`
  have h1' : ForParamsK fun κ C p kit => κ.Standing p ∧ FillIISpec κ p kit.fillComp ∧
      p.K.cEff ≤ 1 / 8 ∧ 1 ≤ p.Lam := h1
  have hmain : ForParamsK fun _ _ p kit =>
      ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (σ : ℝ) (Pm : Set (Vec d))
        (z z0 : Fin d → ℤ),
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      let U := eBall (latticePoint z0) (6 * S)
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 st.labels),
        OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)) →
      volume (cmpSigmaHPlus U Pm H ∩ U) ≤
        ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1)) →
      ∀ dlam : Label d → Vec d → Vec d,
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      ∀ (V F : Vec d → Vec d) (Ψbar : H10Function U),
      ContDiff ℝ 1 V → tsupport V ⊆ eBall (latticePoint z0) (2 * S) →
      (∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ CF * S ^ (-(d : ℝ))) →
      (∀ᵐ y ∂volume.restrict U, F y = V y + Ψbar.toH1Function.grad y) →
      (∀ y ∈ U, vecEuclideanNorm (F y) ≤ CF * S ^ (1 - (d : ℝ))) →
      (∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (F y - F y') ≤
        CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (y - y'))) →
      ∀ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
        VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
        HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * H)),
          ∫ y in cube (cellCenter p n z k) (2 * H),
            vecDot (matVecMul (trialCoeff σ Pm st ω y) (Du k y)) (ψ.toH1Function.grad y) = 0) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * H))
            (vecIndicator (Vext p st.labels) (Du k)) ≤
          ENNReal.ofReal (CE * vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)) *
            Real.sqrt (H ^ d))) →
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * H))
            (fun x => |u k x - vecDot (cmpSlope H F (cellCenter p n z k)) x|) ≤
          ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * H *
            vecEuclideanNorm (cmpSlope H F (cellCenter p n z k)))) →
      ∃ (g : Vec d → ℝ) (Ψ0 : H10Function U) (mf : Set (Vec d) → Vec d → ℝ)
          (DΨs : Vec d → Vec d),
        let Ψs := s2Psi p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
          (s2bRoot U) mf
        g =ᵐ[volume.restrict U] Ψbar.toH1Function.toFun ∧
        Ψ0.toH1Function.toFun = competitorPsi p st π n ν z z0 Pm g F u ∧
        (∀ᵐ y ∂volume.restrict U,
          let R := cmpVtilde p st dlam S z0 V y + Ψ0.toH1Function.grad y - F y -
            cmpCellSum p st π n ν z z0 Pm F u Du y
          vecEuclideanNorm R ≤ C' * CF * (1 + n) * S ^ (1 - (d : ℝ)) ∧
          (y ∉ cmpSigmaH U Pm H → vecEuclideanNorm R ≤
            C' * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) * S ^ (1 - (d : ℝ)))) ∧
        IsW10pIn 2 U Ψs DΨs ∧
        IsW10pIn 2 (testHoleSet st U) (fun y => Ψs y - Ψ0.toH1Function.toFun y)
          (fun y => DΨs y - Ψ0.toH1Function.grad y) ∧
        (∀ y, y ∉ testHoleSet st U →
          Ψs y = Ψ0.toH1Function.toFun y ∧ DΨs y = Ψ0.toH1Function.grad y) ∧
        (∀ ψ : H10Function (testHoleSet st U),
          IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y))
              (testHoleSet st U) ∧
          ∫ y in testHoleSet st U, vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y) = 0) ∧
        (∀ ψ : H10Function U,
          IntegrableOn (fun y => vecDot (matVecMul (trialCoeff σ Pm st ω y)
            (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y)) U) ∧
        (∀ C ∈ s2bComps st U, ∃ Dm DF : Vec d → Vec d,
          IsDirichletSolution (U ∩ C) (trialCoeff σ Pm st ω)
            (fun y => matVecMul (trialCoeff σ Pm st ω y)
              (s2Ki p st π n ν z z0 Pm U dlam S V (s2bRoot U C) y + DF y))
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (mf C) Dm ∧
          IsW10pIn 2 (U ∩ C)
            (fun y => s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
                (s2bRoot U C) y -
              s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (s2bRoot U C) y)
            (fun y => DF y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
              (s2bRoot U C) y) ∧
          (∀ᵐ y ∂volume.restrict (U ∩ C),
            (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧
              (y ∈ closure (oldObstacle p st.labels) → DF y = 0))) ∧
        vecLpNorm 2 U (vecIndicator (holeUnion p st)ᶜ
            (fun y => DΨs y - Ψ0.toH1Function.grad y)) ≤
          ENNReal.ofReal ((p.E.cDepth ^ (n + 1)) ^ 2 *
            p.S.r n ^ (-(0.2 * p.K.tau p.α)) * S ^ (1 - (d : ℝ) / 2)) := by
    refine s2b_forParamsK h1' (ForHierarchyScales.and hexp (s2b_geometry hd hπ))
      (fun κ => 20 * κ.C * (Qc + 1)) ?_
    rintro κ _ p kit hdepth ⟨hstand, hfill, hcEff, hLam⟩ ⟨hexpK, hgeoK⟩
    intro n ν st ω σ Pm z z0 H S U hadm hω hrep hρ hskew hσ hPm hclose hvol dlam hdlam V F Ψbar
      hV hVs hVd hFV hFb hFh u Du hu hsol hen haff
    have G : S2bGeom π p n ν st := hgeoK p.E p.η p.Lam n ν st hadm
    have hH : 0 < H := G.side_pos
    have hS : 0 < S := by
      have h : 1000 * H ≤ S := G.side_le
      linarith only [h, hH]
    have hr0 : 0 < p.S.r n := zero_lt_one.trans_le G.one_le_r
    -- Stage 1
    obtain ⟨g, Ψ0, -, hgae, -, hΨ0, -, -, hR⟩ := hexpK p.E p.η p.Lam n ν st hadm z z0 Pm dlam
      hdlam CF hCF V F Ψbar hV hVs hVd hFV hFb hFh u Du hu
    have hCxC : Cx ≤ C' := le_max_left _ _
    have hexpand : ∀ᵐ y ∂volume.restrict U,
        let R := cmpVtilde p st dlam S z0 V y + Ψ0.toH1Function.grad y - F y -
          cmpCellSum p st π n ν z z0 Pm F u Du y
        vecEuclideanNorm R ≤ C' * CF * (1 + n) * S ^ (1 - (d : ℝ)) ∧
        (y ∉ cmpSigmaH U Pm H → vecEuclideanNorm R ≤
          C' * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) * S ^ (1 - (d : ℝ))) := by
      refine hR.mono fun y hy => ⟨?_, fun hSig => ?_⟩
      · refine hy.2.1.trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCxC hCF) (by positivity)) (Real.rpow_nonneg hS.le _)
      · refine (hy.2.2 hSig).2.trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCxC hCF) (Real.rpow_nonneg hr0.le _))
          (Real.rpow_nonneg hS.le _)
    -- the data of Stage 2
    have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
    have hUm : MeasurableSet U := (s2b_isOpen_window _ _).measurableSet
    have hσ0 : 0 < σ := by
      have h := (abs_le.mp hσ).1
      linarith only [h, hcEff]
    have hD : S2bData p κ kit st n ν z z0 Pm dlam V π u Du (trialCoeff σ Pm st ω)
        (closure (oldObstacle p st.labels)) :=
      { dim := hd
        standing := hstand
        fill := hfill
        adm := hadm
        field := ⟨G.roots, hH, G.side_le, hdlam, hVs, hV.continuous, G.index _ _⟩
        bounded := fun x hx => by
          refine Metric.isBounded_closedBall.subset (t := Metric.closedBall x
            (24 * p.S.r n ^ (1 - 2 * p.K.tau p.α))) fun y hy => ?_
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (norm_le_vecEuclideanNorm _).trans
            (G.diam x hx y hy x (s2b_mem_comp_self hx))
        whole := fun x hx hne hw => (G.components z z0 Pm x hx).1 hne hw
        cells := hu
        solenoidal := hsol
        coercive := fun B hBo hB =>
          s2b_trial_coercive hω hLam hσ0 hPm hrep hρ hskew hBo hB
        obstacle_meas := isClosed_closure.measurableSet
        obstacle_plateau := G.obstacle.1.mono fun y hy hyZ => (hy hyZ).2
        obstacle_pi := ae_restrict_of_ae (G.vanish U hUb dlam hdlam)
        near := by
          have hEm : MeasurableSet (ballUnion 1.60 st.labels) :=
            (isOpen_biUnion fun β _ => (s2b_isOpen_window β.center _)).measurableSet
          exact s2b_trial_near (c := p.K.cEff) hUm hEm G.obstacle.2
            (by linarith only [hcEff]) hσ hclose }
    have hQ : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1
        (CF * S ^ (1 - (d : ℝ))) (CF * S ^ (1 / 2 - (d : ℝ))) CE
        (p.S.r n ^ (-(0.22 * p.K.tau p.α)))
        (15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α)) :=
      { partition := hπ
        profile := hCπ
        weight_lip := fun H' hH' xW y w => by
          refine ((hCl H' hH' xW).1 y w).trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right _ _) hH'.le) (vecEuclideanNorm_nonneg _))
        weight_grad := fun H' hH' xW y => (hCb H' hH' xW y).2.1.trans
          (div_le_div_of_nonneg_right (le_max_left _ _) hH'.le)
        const_nonneg := ⟨hCπ0, hCb0.trans (le_max_left _ _),
          mul_nonneg hCF (Real.rpow_nonneg hS.le _), mul_nonneg hCF (Real.rpow_nonneg hS.le _),
          hCE, Real.rpow_nonneg hr0.le _,
          mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _)⟩
        field_bound := hFb
        field_holder := hFh
        radius := G.root_radius
        energy := hen
        affine := haff }
    obtain ⟨mf, DΨs, h1, h2, h3, h4, hfl, hm, h5⟩ := s2b_local_error (Cx := C') (CF := CF)
      (CE := CE) (Cv := Cv) hD G hQ hCF hCv hV hVd hvol Ψ0
      (hexpand.mono fun y hy => hy.1) (hexpand.mono fun y hy => hy.2)
    refine ⟨g, Ψ0, mf, DΨs, hgae, hΨ0, hexpand, h1, h2, h3, h4, hfl, hm, h5.trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have habs := s2b_absorb (C := κ.C) (Q := Qc) (cD := p.E.cDepth) κ.one_le_C hQc hdepth n
    set t := p.S.r n ^ (-(0.2 * p.K.tau p.α)) with ht
    set N := S ^ (1 - (d : ℝ) / 2) with hN
    have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
    have hN0 : 0 ≤ N := Real.rpow_nonneg hS.le _
    have e : (5 * κ.C ^ (n + 1) + 5) * (s2bCtot d Cπ Cπ1 C' Cv *
          (CF * (1 + CE) * (1 + n) * t * N)) =
        ((5 * κ.C ^ (n + 1) + 5) * (1 + n) * Qc) * (t * N) := by
      rw [hQcdef]
      ring
    change (5 * κ.C ^ (n + 1) + 5) * (s2bCtot d Cπ Cπ1 C' Cv *
          (CF * (1 + CE) * (1 + n) * t * N)) ≤ (p.E.cDepth ^ (n + 1)) ^ 2 * t * N
    rw [e, mul_assoc ((p.E.cDepth ^ (n + 1)) ^ 2)]
    exact mul_le_mul_of_nonneg_right habs (mul_nonneg ht0 hN0)
  -- the constant of the prefix is taken to be `C'`
  intro κ
  obtain ⟨_, _, hm⟩ := hmain κ
  exact ⟨C', le_max_right _ _, hm⟩

end IsotropicDrift.UpdateStage2b

end

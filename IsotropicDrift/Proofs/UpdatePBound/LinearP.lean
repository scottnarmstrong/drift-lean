/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdatePBound.LinearPCore
public import IsotropicDrift.Proofs.UpdatePBound.ScalesFacts
public import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdatePBound.ExpAbsorb
import IsotropicDrift.Proofs.UpdatePBound.PArith
import IsotropicDrift.Proofs.UpdatePBound.LinearJJCore
import IsotropicDrift.Proofs.ContractionStep2.StripScales
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `p.update`, Step 2: `|P_{ν,D}| ≤ r^{-0.9τ} M` off `D ∩ 𝒲_2` (Section 11)

For a selected hole `D`, on `B_{1.65 R}(x_D) ∖ (D ∩ 𝒲_2)`: `l.patch`(a) (the library `patch_a`)
bounds `P_{ν,D}` by `2^{C(n+10)²} R^{1/2}` times `r^{2δ₁}‖𝐠_ν‖_{L^{2d}(D)}` plus the norm of the shell
datum off `𝒲_1`; the first is bounded by K3 (`S|𝐠_ν| ≤ C(1+n)M`), the second by `shell_bound`
(`t.gradient`(ii) for `(𝒲_0, 𝒲_1)` and the cap). With `R ≤ r^{1-1.95τ}` (`d.hierarchy`) and
`S ≥ 1000 r`, `(R/S)^{1/2} ≤ r^{-0.975τ}`, and `2^{C(n+10)²}`, the constants and `(1+n)` are
absorbed by `r^{0.065τ}` at a large base scale.
-/

public section

open MeasureTheory Set PDE Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `n + 1 ≤ 2^{(n+10)²}`. -/
theorem cast_succ_le_two_rpow_sq (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (((n : ℝ) + 10) ^ 2) := by
  have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)
      linarith only [ih, h]
  refine h1.trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `n + 1 ≤ 4 · 16^n`. -/
theorem succ_le_four_mul_sixteen_pow (n : ℕ) : (n : ℝ) + 1 ≤ 4 * 16 ^ n := by
  have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)
      linarith only [ih, h]
  refine h1.trans ?_
  have h2 : (2 : ℝ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h3 : (0 : ℝ) ≤ 16 ^ n := by positivity
  rw [pow_succ]
  linarith only [h2, h3]

/-- **`p.update`, Step 2, `Linear corrections`: the bounds (3) and (4)** (Section 11), for the
selected holes of one run of `d.update`.

(3) `|P_{ν,D}| ≤ r^{-0.9τ} M` off `D ∩ 𝒲_2`, with `M = L^{1/n_sub} ε_n L^{-5/4}`;
(4) `|𝕛_lin| ≤ ¼ Λ_n M` off `⋃_D (D ∩ 𝒲_2)`, `Λ_n = C_d^{n+1}`, `𝕛_lin = Σ_ν (𝕛_ν + Σ_D P_{ν,D})`.

The standing hypotheses are those of `linear_w_bound` together with the measurability of the mask
`𝒫_n^-` (needed to apply `t.gradient`(ii) to the trials, whose coefficient `a_n^{Z,t}` is
`σ_n Id` on `𝒫_n^-`). `l.patch`(a) is the library `patch_a`; the constant `C_d` is large after
`C_cap` and the K3 constant. -/
theorem linear_P_jj_bounds (hd : 3 ≤ d) :
    ForParamsK fun κ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      κ.Standing p → IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν' z)
        (eBall (latticePoint z) (6 * substepScale p n (ν' + 1)))) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      IsUpdateData p kit dat n σ Pm st ω →
      (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤
            p.S.r n ^ (-(0.9 * p.K.tau p.α)) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
              p.S.bigL n ^ (-(5 / 4 : ℝ)))) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ ⋃ D ∈ selectedHoles p n Pm st ω,
          (D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2)) →
        matOpNorm (∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).P x)) ≤
          (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
            p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine forParamsK_of_and_threshold_depth (Γ := KitConstants d × (ℝ → ℝ) × (ℝ → ℝ))
    (P := fun γ => (∀ a > 0, 0 ≤ γ.2.1 a) ∧ (∀ a > 0, 0 ≤ γ.2.2 a))
    (Ψ₂ := fun κ γ K α S => PScalesFacts κ γ.1 γ.2.1 γ.2.2 K α S)
    (fun _ γ cCap => max 16 (16 * (nSub d : ℝ) * (γ.2.1 cCap + 1))) (patch_a hd)
    (fun κ => ?_) ?_
  · obtain ⟨κ', C₃, A, h1, h2, h3⟩ := pscales_exists hd κ
    exact ⟨(κ', C₃, A), ⟨h1, h2⟩, h3⟩
  · intro κ γ C K E α hγ hC hdepth hα hαd
    obtain ⟨κ', C₃, A⟩ := γ
    obtain ⟨hC₃, hAA⟩ := hγ
    have hτ : 0 < K.tau α := hierarchy_tau_pos hα
    obtain ⟨mbar, hmbar⟩ := eventually_hierarchy_strip_width K hα
    have hω0 := unitBallVolume_nonneg d
    have hb0 := ballVolConst_nonneg d
    have hc3 : 0 ≤ C₃ E.cCap := hC₃ _ E.cCap_pos
    have hA0 : 0 ≤ A E.cCap := hAA _ E.cCap_pos
    set Q0 : ℝ := (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * Real.sqrt 1.01 * C₃ E.cCap +
      2 * A E.cCap * ballVolConst d ^ (1 / (2 * (d : ℝ))) with hQ0
    have hQ0nn : 0 ≤ Q0 := by positivity
    have hκC := κ'.one_le_C
    obtain ⟨M₁, hM₁⟩ := exists_exp_absorb (K := K) hα (c := 0.065 * K.tau α) (by positivity) Q0
      (C + κ'.C + 1) (by linarith only [hκC, hC])
    refine ⟨max mbar M₁, fun S hS η Lam hηc0 hLam1 hLamη kit hkit hΨ₁ hΨ₂ => ?_⟩
    have hmb : mbar ≤ S.mBase := (le_max_left _ _).trans hS
    have hM1 : M₁ ≤ S.mBase := (le_max_right _ _).trans hS
    intro dat n σ Pm st ω hStanding hH hω hσ hPm hrep hρ hskew hH3 hcont hq hdat
    let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
    have hη : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hηc0])
    obtain ⟨hK3, hgeo, hshell, hroot, hdis165, hgenle⟩ := hΨ₂
    have hG : UpdResGeom p n st := hgeo E η Lam n st hH
    have hpatchP : ∀ D' ∈ holes p st.labels,
        PatchHyp p C n st.labels 0 D' ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh →
        ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
          PatchData D' (st.coeff ω) F v Dv ξ →
          ∀ out : PatchOut d, IsPatchOut p kit n st.labels 0 D' (st.coeff ω) F v Dv ξ out →
          ∀ᵐ x ∂volume, x ∈ eBall D'.rootCenter (1.65 * D'.rootRadius) \
              (D'.carrier ∩ ballsSet (dilatedBalls p n st.labels 2)) →
            ENNReal.ofReal (matNorm (out.P x)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * D'.rootRadius ^ (1 / 2 : ℝ)) *
                (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) *
                    vecLpNorm (2 * d : ℕ) D'.carrier F +
                  vecLpNorm (2 * d : ℕ) D'.carrier (vecIndicator
                    (ballsSet (dilatedBalls p n st.labels 1))ᶜ
                    (fun y => matTVec (st.coeff ω y) (Dv y) + ξ y))) := by
      intro D' hD' hPH F v Dv ξ hPD out hout
      obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
        st.fields.drho st.fields.h st.fields.dh hPH
      obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPP⟩ :=
        hmain out hout
      exact hPP
    have hpatchZ : ∀ D' ∈ holes p st.labels,
        PatchHyp p C n st.labels 0 D' ω.a st.fields.rho st.fields.drho st.fields.h
          st.fields.dh →
        ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
          PatchData D' (st.coeff ω) F v Dv ξ →
          ∀ out : PatchOut d, IsPatchOut p kit n st.labels 0 D' (st.coeff ω) F v Dv ξ out →
          ∀ᵐ x ∂volume, x ∉ eBall D'.rootCenter (1.65 * D'.rootRadius) → out.P x = 0 := by
      intro D' hD' hPH F v Dv ξ hPD out hout
      obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
        st.fields.drho st.fields.h st.fields.dh hPH
      obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
      obtain ⟨-, dF, DdF, Dw, P₀, DP, -, -, -, -, -, hPeq, hW10, -, -, -, -, -, -, -, -, -⟩ :=
        hmain out hout
      filter_upwards [hPeq] with x hx hxb
      rw [hx]
      ext i j
      simpa using (hW10 i j).2.1 x hxb
    have hPpart : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤
            S.r n ^ (-(0.9 * K.tau α)) * (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n *
              S.bigL n ^ (-(5 / 4 : ℝ))) := by
      intro ν hν D hD
      have hgb := (hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1 hStanding
        hH hLam1 hη hω hσ hρ hH3 hdat.2.2.1 (fun z => hdat.2.2.2.1 ν hν z)
        (fun z => ⟨hcont ν hν z, hq ν hν z, ((hdat.2.2.2.2.1 ν hν).1 z).1⟩)
        (hdat.2.2.2.2.1 ν hν).2.1).2
      have hsh := hshell E η Lam kit dat n σ Pm st ω ν D hkit.1 hStanding hH hω hLam1 hη hσ hPm
        hrep hρ hskew hH3 (fun z => hcont ν hν z) (fun z => hq ν hν z) hdat hν hD
      have hMnn : 0 ≤ S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) := by
        have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
        have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
        have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
        exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
      have hcore := linear_P_core hd (p := p) (kit := kit) (C := C) hC (dat := dat) (n := n)
        (σ := σ) (Pm := Pm) (st := st) (ω := ω) (ν := ν) (D := D) hMnn hc3 hA0 hω hLam1 hη hrep hρ
        hskew hH3 hdat hν hD hG hpatchP hpatchZ hgb hsh
      -- the geometry of the hierarchy
      have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
      have hr0 : 0 < S.r n := by linarith only [hr1]
      obtain ⟨β, hβ, hRβ⟩ := hroot n st.labels hH D hD.1
      have hstrip := (hmbar S hmb n st.labels hH).1 β hβ
      have hβpos : 0 < β.radius := (hH.1.1 β hβ).1
      have hcR := cRad_pos d
      obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hD.1
      have hRb : D.rootRadius ≤ S.r n ^ (1 - 1.95 * K.tau α) := by
        have h0 : 0 ≤ K.rSep * β.radius :=
          mul_nonneg (le_trans (by positivity) K.rSep_ge) hβpos.le
        have h1 : 0 ≤ cRad d * β.radius := by positivity
        rw [hRβ]
        linarith only [hstrip, h0, h1]
      obtain ⟨hS1, hSr, -⟩ := hG.scale ν
      have hSpos : 0 < substepScale p n (ν + 1) := by linarith only [hS1]
      set ρ : ℝ := S.r n ^ (-(0.975 * K.tau α)) with hρdef
      have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
      have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ])
      have hρ2 : ρ ^ 2 = S.r n ^ (-(1.95 * K.tau α)) := by
        rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        push_cast
        ring
      have hRS : D.rootRadius ≤ ρ ^ 2 * substepScale p n (ν + 1) := by
        have h1 : S.r n ^ (1 - 1.95 * K.tau α) = S.r n * ρ ^ 2 := by
          rw [hρ2, sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
        have h2 : S.r n ≤ substepScale p n (ν + 1) := by linarith only [hSr, hS1]
        calc D.rootRadius ≤ S.r n ^ (1 - 1.95 * K.tau α) := hRb
          _ = S.r n * ρ ^ 2 := h1
          _ ≤ substepScale p n (ν + 1) * ρ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ρ)
          _ = ρ ^ 2 * substepScale p n (ν + 1) := mul_comm _ _
      -- the exponents
      have hnS : (1 : ℝ) ≤ nSub d := by
        unfold nSub
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        push_cast
        linarith only [this]
      have hδ : 2 * K.delta1 α ≤ 0.01 * K.tau α := by
        unfold DimensionalConstants.delta1
        rw [show 2 * (K.tau α / (200 * (nSub d : ℝ))) = K.tau α / (100 * (nSub d : ℝ)) by ring,
          div_le_iff₀ (by positivity)]
        nlinarith only [hnS, hτ]
      have hδ0 : 0 ≤ 2 * K.delta1 α := by
        unfold DimensionalConstants.delta1
        positivity
      have hx1 : 1 ≤ S.r n ^ (2 * K.delta1 α) := Real.one_le_rpow hr1 hδ0
      have hx2 : S.r n ^ (2 * K.delta1 α) ≤ S.r n ^ (0.01 * K.tau α) :=
        Real.rpow_le_rpow_of_exponent_le hr1 hδ
      have hq : (0 : ℝ) ≤ ((n : ℝ) + 10) ^ 2 := by positivity
      have he1 : 1 ≤ (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) :=
        Real.one_le_rpow (by norm_num) (by nlinarith only [hC, hq])
      have hk2 : 1 ≤ (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) :=
        Real.one_le_rpow (by norm_num) (by nlinarith only [hκC, hq])
      have hu : 1 ≤ 1 + (n : ℝ) := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hkey : (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
          (1 + (n : ℝ)) * Q0 ≤ S.r n ^ (0.065 * K.tau α) := by
        have h1 := hM₁ S hM1 n
        have h2 : (1 + (n : ℝ)) ≤ (2 : ℝ) ^ (((n : ℝ) + 10) ^ 2) := by
          rw [add_comm]; exact cast_succ_le_two_rpow_sq n
        have h3 : (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
            (2 : ℝ) ^ (((n : ℝ) + 10) ^ 2) = (2 : ℝ) ^ ((C + κ'.C + 1) * ((n : ℝ) + 10) ^ 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
        calc (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
              (1 + (n : ℝ)) * Q0
            ≤ (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
              (2 : ℝ) ^ (((n : ℝ) + 10) ^ 2) * Q0 := by gcongr
          _ = Q0 * (2 : ℝ) ^ ((C + κ'.C + 1) * ((n : ℝ) + 10) ^ 2) := by rw [h3]; ring
          _ ≤ S.r n ^ (0.065 * K.tau α) := h1
      filter_upwards [hcore] with x hx hxm
      refine (hx hxm).trans ?_
      refine (P_arith (R := D.rootRadius) (S := substepScale p n (ν + 1)) (ρ := ρ) hRpos hSpos hMnn
        hρ0.le hρ1 hRS he1 hx1 (by positivity) (by positivity) hc3 hA0 hk2 hu).trans ?_
      have hxnn : 0 ≤ S.r n ^ (2 * K.delta1 α) := Real.rpow_nonneg hr0.le _
      calc (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * S.r n ^ (2 * K.delta1 α) *
            (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) * (1 + (n : ℝ)) * Q0 * ρ *
              (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)))
          = ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) *
            (1 + (n : ℝ)) * Q0) * S.r n ^ (2 * K.delta1 α) * ρ *
              (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ))) := by ring
        _ ≤ S.r n ^ (0.065 * K.tau α) * S.r n ^ (0.01 * K.tau α) * ρ *
              (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ))) := by
            gcongr
        _ = S.r n ^ (-(0.9 * K.tau α)) *
              (S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ))) := by
            rw [hρdef, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
            congr 2
            ring
    refine ⟨hPpart, ?_⟩
    have hMnn' : 0 ≤ S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) := by
      have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
      have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
      have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
    set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
    have hcount : (selectedHoles p n Pm st ω).Countable :=
      (holes_countable hG).mono fun D hD => hD.1
    have hPz : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.lin ν D).P x = 0 := by
      intro ν hν D hD
      obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hD.1
      have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
      have hPH := patchHyp_of_state hd hC hω hLam1 hη hrep hρ hskew hH3 hDo hRpos
        (fun x hx => (hD.2.2.2 x hx).1)
      exact hpatchZ D hD.1 hPH _ _ _ _ hlin.1 _ hlin
    have hjjν : ∀ ν < nSub d, ∀ x,
        matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ C₃ E.cCap * (1 + (n : ℝ)) * M := by
      intro ν hν x
      exact ((hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1 hStanding
        hH hLam1 hη hω hσ hρ hH3 hdat.2.2.1 (fun z => hdat.2.2.2.1 ν hν z)
        (fun z => ⟨hcont ν hν z, hq ν hν z, ((hdat.2.2.2.2.1 ν hν).1 z).1⟩)
        (hdat.2.2.2.2.1 ν hν).2.1).1 x)
    have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
    have hr0 : 0 < S.r n := by linarith only [hr1]
    have hτ' : (0 : ℝ) ≤ 0.9 * K.tau α := by positivity
    have hrle : S.r n ^ (-(0.9 * K.tau α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ'])
    have hPM : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ D.carrier ∩ ballsSet (dilatedBalls p n st.labels 2) →
          matNorm ((dat.lin ν D).P x) ≤ M := by
      intro ν hν D hD
      filter_upwards [hPpart ν hν D hD] with x hx hxn
      exact (hx hxn).trans (mul_le_of_le_one_left hMnn' hrle)
    have hjjfin := linear_jj_core (p := p) (kit := kit) (dat := dat) (n := n) (σ := σ) (Pm := Pm)
      (st := st) (ω := ω) (b := C₃ E.cCap * (1 + (n : ℝ)) * M) (β := M)
      (by positivity) hMnn' hcount
      (fun D hD D' hD' hne hg => hdis165 n st.labels hH D hD.1 D' hD'.1 hne hg)
      (fun D hD => hgenle n st.labels hH D hD.1) hjjν hPM hPz
    filter_upwards [hjjfin] with x hx hxn
    refine (hx hxn).trans ?_
    have hc16 : (16 : ℝ) ≤ E.cDepth := (le_max_left _ _).trans hdepth
    have hcT : 16 * (nSub d : ℝ) * (C₃ E.cCap + 1) ≤ E.cDepth := (le_max_right _ _).trans hdepth
    have hpow : (16 : ℝ) ^ n ≤ E.cDepth ^ n := pow_le_pow_left₀ (by norm_num) hc16 n
    have hn4 := succ_le_four_mul_sixteen_pow n
    have hTnn : 0 ≤ (nSub d : ℝ) * (C₃ E.cCap + 1) := by positivity
    have hkey : (nSub d : ℝ) * (C₃ E.cCap + 1) * ((n : ℝ) + 1) ≤
        (1 / 4) * E.cDepth ^ (n + 1) := by
      have h1 : 16 * ((nSub d : ℝ) * (C₃ E.cCap + 1)) ≤ E.cDepth := by linarith only [hcT]
      calc (nSub d : ℝ) * (C₃ E.cCap + 1) * ((n : ℝ) + 1)
          ≤ (nSub d : ℝ) * (C₃ E.cCap + 1) * (4 * 16 ^ n) :=
            mul_le_mul_of_nonneg_left hn4 hTnn
        _ = (1 / 4) * ((16 * ((nSub d : ℝ) * (C₃ E.cCap + 1))) * 16 ^ n) := by ring
        _ ≤ (1 / 4) * (E.cDepth * E.cDepth ^ n) := by gcongr
        _ = (1 / 4) * E.cDepth ^ (n + 1) := by rw [pow_succ]; ring
    calc (nSub d : ℝ) * (C₃ E.cCap * (1 + (n : ℝ)) * M + ((n : ℝ) + 1) * M)
        = ((nSub d : ℝ) * (C₃ E.cCap + 1) * ((n : ℝ) + 1)) * M := by ring
      _ ≤ ((1 / 4) * E.cDepth ^ (n + 1)) * M := mul_le_mul_of_nonneg_right hkey hMnn'
      _ = _ := by ring

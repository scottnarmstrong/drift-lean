/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
import IsotropicDrift.Proofs.UpdateCompetitor.Membership
import IsotropicDrift.Proofs.UpdateCompetitor.Representative
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateCompetitor.BoundsOff
import IsotropicDrift.Proofs.UpdateCompetitor.Cutoff
import IsotropicDrift.Proofs.UpdateCompetitor.Scales
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Geometry.ConvexDomain

/-!
# `e.upd.expand` (Section 11): the initial competitor of Stage 1

`competitor_expand`: for a test pair `(a, V)` with `F = V + ∇Ψ̄` Hölder, the initial competitor
`Ψ⁰` lies in `H¹₀(U)` and

`Ṽ + ∇Ψ⁰ = F + Σ_{W ∈ 𝒮'} [π_W (∇u_W - p_W) + t_W ∇π_W] + ℛ₀`,

with `|ℛ₀| ≤ C C_F S^{1-d}` (hence `≤ C C_F (1+n) S^{1-d}`), and off `Σ_H`
`|ℛ₀| ≤ C C_F ((H/S)^{1/2} + (b/S)^{1/2}) S^{1-d} ≤ C C_F r^{-0.2τ} S^{1-d}`.
The constant `C` depends only on `d` and the profile `π`.

Of the test pair (Section 11) only the following is used: `V ∈ C¹_c(B_{2S}(z₀))`,
`Ψ̄ ∈ H¹₀(U)`, `F = V + ∇Ψ̄` a.e. on `U`, and the bounds on `|F|`, `[F]_{C^{0,1/2}(U)}`
and `|∇V|` with the constant `C_F`.  The function `a` and the equation of `Ψ̄` are not used.
The functions `u_W = u_{W,p_W}` are arbitrary elements of `H¹(2W)`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

private theorem cmp_ball_exterior (c : Vec d) {R : ℝ} (hR : 0 < R) :
    (eBall c R)ᶜ ⊆ closure (closure (eBall c R))ᶜ := by
  intro y hy
  have hy' : R ≤ vecEuclideanNorm (y - c) := not_lt.mp hy
  have hcl : closure (eBall c R) ⊆ closedEBall c R :=
    closure_minimal (fun w hw => le_of_lt (show vecEuclideanNorm (w - c) < R from hw))
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const)
  -- the points `c + (1 + t)(y - c)`, `t > 0`, are outside the closed ball
  have htend : Tendsto (fun t : ℝ => c + (1 + t) • (y - c)) (nhdsWithin 0 (Ioi 0))
      (nhds y) := by
    have h : Continuous fun t : ℝ => c + (1 + t) • (y - c) := by fun_prop
    have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [add_zero, one_smul, add_sub_cancel] at h'
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  intro hmem
  have h : vecEuclideanNorm (c + (1 + t) • (y - c) - c) ≤ R := hcl hmem
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos (by linarith only [ht])] at h
  have h2 := mul_pos ht (hR.trans_le hy')
  rw [add_mul, one_mul] at h
  linarith only [h, h2, hy']

/-- **`e.upd.expand`** (Section 11). Stage `n`, substep `ν`: `H = r_{n-1}`, `S = s_{ν+1}`,
`U = B_{6S}(z₀)`, `𝒮' = cmpCells`, `Ψ⁰ = competitorPsi`, `Ṽ = cmpVtilde`; `Pm` is the mask
and `dlam i` the weak gradient of `λ_i`. `g` is the `C¹` representative of `Ψ̄`. -/
theorem competitor_expand (hd : 3 ≤ d) {π : Vec d → ℝ} (hπ : PartitionSpec π) :
    ∃ C : ℝ, 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ) (st : State d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let H := p.rShifted (n + 1)
      let S := substepScale p n (ν + 1)
      IsAdmissibleHierarchy T n st.labels →
      ∀ (z z0 : Fin d → ℤ) (Pm : Set (Vec d)),
      let U := eBall (latticePoint z0) (6 * S)
      ∀ dlam : Label d → Vec d → Vec d,
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      ∀ (CF : ℝ), 0 ≤ CF → ∀ (V F : Vec d → Vec d) (Ψ : H10Function U),
      ContDiff ℝ 1 V → tsupport V ⊆ eBall (latticePoint z0) (2 * S) →
      (∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤ CF * S ^ (-(d : ℝ))) →
      (∀ᵐ y ∂volume.restrict U, F y = V y + Ψ.toH1Function.grad y) →
      (∀ y ∈ U, vecEuclideanNorm (F y) ≤ CF * S ^ (1 - (d : ℝ))) →
      (∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (F y - F y') ≤
        CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (y - y'))) →
      ∀ (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d),
      (∀ k ∈ cmpCells p n ν z z0 Pm,
        MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
        VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
        HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) →
      ∃ (g : Vec d → ℝ) (Ψ0 : H10Function U),
        -- `g` is the continuous representative of `Ψ̄`, extended by zero
        (∀ y ∉ U, g y = 0) ∧ g =ᵐ[volume.restrict U] Ψ.toH1Function.toFun ∧
        (∀ y ∈ U, DifferentiableAt ℝ g y ∧ ∀ v, fderiv ℝ g y v = vecDot (F y - V y) v) ∧
        -- `Ψ⁰ ∈ H¹₀(U)`, for either representative of `Ψ̄`
        Ψ0.toH1Function.toFun = competitorPsi p st π n ν z z0 Pm g F u ∧
        competitorPsi p st π n ν z z0 Pm Ψ.toH1Function.toFun F u =ᵐ[volume]
          competitorPsi p st π n ν z z0 Pm g F u ∧
        -- `|Ψ̄| ≤ C H S^{1-d}` where `∇η_∂ ≠ 0`
        (∀ y, fderiv ℝ (cmpEta H S (latticePoint z0)) y ≠ 0 →
          |g y| ≤ C * CF * H * S ^ (1 - (d : ℝ))) ∧
        -- `e.upd.expand`
        ∀ᵐ y ∂volume.restrict U,
          let R := cmpVtilde p st dlam S z0 V y + Ψ0.toH1Function.grad y - F y -
            cmpCellSum p st π n ν z z0 Pm F u Du y
          vecEuclideanNorm R ≤ C * CF * S ^ (1 - (d : ℝ)) ∧
          vecEuclideanNorm R ≤ C * CF * (1 + n) * S ^ (1 - (d : ℝ)) ∧
          (y ∉ cmpSigmaH U Pm H →
            (∀ b : ℝ, (∀ i ∈ oldRoots p st, i.radius ≤ b) →
              vecEuclideanNorm R ≤
                C * CF * (Real.sqrt (H / S) + Real.sqrt (b / S)) * S ^ (1 - (d : ℝ))) ∧
            vecEuclideanNorm R ≤
              C * CF * T.r n ^ (-(0.2 * K.tau α)) * S ^ (1 - (d : ℝ))) := by
  obtain ⟨Cπ, hCπ, hπb, -, -⟩ := exists_cmpProfile_bound hπ
  set A : ℝ := 2 ^ d * Cπ with hA
  have hA0 : 0 ≤ A := by positivity
  set c : ℝ := Real.sqrt (2 * Real.sqrt d) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set C₁ : ℝ := (1 + A) + 5 * (1 + 4 * d) + 16 * (5 * (1 + 4 * d) + 4 * d + A) with hC₁
  set C₂ : ℝ := A * c + 16 * (2 + 2 * d + A * c) with hC₂
  set C₃ : ℝ := 4 * (1 + 4 * d) with hC₃
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + 2 * C₂ + C₃, by positivity, ?_⟩
  have hscale : ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
        let H := p.rShifted (n + 1)
        let s := substepScale p n (ν + 1)
        0 < H ∧ 0 < s ∧ T.r n ≤ s ∧ 1000 * H ≤ s ∧
          H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          (T.capN (n + 8) : ℝ) * H / s ≤ T.r n ^ (-(0.4 * K.tau α)) ∧
          T.r n ^ (1 - K.tau α) ≤ H ∧
          ∀ H' : Set (Label d), IsAdmissibleHierarchy T n H' → ∀ β ∈ H',
            cRad d * β.radius ≤ H / 10 ^ 6 ∧
              cRad d * β.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α) := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    exact exists_cmpScale_threshold hd hα
  apply ForHierarchyScales.mono (ForHierarchyScales.and hscale
    (ForHierarchyScales.and (cmpRootGeometry_of_threshold hd) (annIndex_finite hd)))
  rintro K α T ⟨hsc, hgeo, hann⟩ E η Λ n ν st
  intro p H S hadm z z0 Pm U dlam hdlam CF hCF V F Ψ hV hVsupp hVd hFV hFb hFh u Du hu
  obtain ⟨hH, hS, -, hHS, hHSr, -, -, hlab⟩ := hsc E η Λ n ν
  change 0 < H at hH
  change 0 < S at hS
  change 1000 * H ≤ S at hHS
  change H / S ≤ T.r n ^ (-(0.4 * K.tau α)) at hHSr
  have G : CmpRootGeometry p st H :=
    hgeo E η Λ n st hadm H fun β hβ => (hlab st.labels hadm β hβ).1
  have hd' : 0 < d := by omega
  set M : ℝ := CF * S ^ (1 - (d : ℝ)) with hM
  have hM0 : 0 ≤ M := mul_nonneg hCF (Real.rpow_nonneg hS.le _)
  have hUo : IsOpen U := Foundations.ConstitutiveCore.isOpen_eBall _ _
  have hUb : Bornology.IsBounded U := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (latticePoint z0) (6 * S))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (le_of_lt hy)
  have hBS : (CF * S ^ (-(d : ℝ))) * S = M := by
    rw [hM, show 1 - (d : ℝ) = -d + 1 by ring, Real.rpow_add hS, Real.rpow_one, mul_assoc]
  have hB0 : 0 ≤ CF * S ^ (-(d : ℝ)) := mul_nonneg hCF (Real.rpow_nonneg hS.le _)
  -- the test field
  have hVl := cmp_testField_lip hV hB0 hVd
  have hVb : ∀ x, vecEuclideanNorm (V x) ≤ 4 * d * M := by
    intro x
    refine (cmp_testField_bound hd' hV hB0 hS hVd hVsupp x).trans_eq ?_
    rw [← hBS]
    ring
  -- the representative of `Ψ̄`
  have hFc : ContinuousOn F U := cmp_continuousOn_of_sqrt hFh
  set K_G : ℝ := (1 + 4 * d) * M with hKG
  have hKG0 : 0 ≤ K_G := mul_nonneg (by positivity) hM0
  have hGb : ∀ y ∈ U, vecEuclideanNorm (F y - V y) ≤ K_G := by
    intro y hy
    have h := vecEuclideanNorm_add_le (F y) (-V y)
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
    have : K_G = M + 4 * d * M := by
      rw [hKG]
      ring
    linarith only [h, hFb y hy, hVb y, this]
  obtain ⟨g, hglip, hg0, hgae, hgd⟩ := exists_cmpC1Representative hUo
    (cmp_ball_exterior _ (by linarith only [hS])) Ψ (G := fun y => F y - V y)
    (hFc.sub hV.continuous.continuousOn)
    (by
      filter_upwards [hFV] with y hy
      rw [hy, add_sub_cancel_left])
    hKG0 hGb
  set Φ : Vec d → ℝ := fun x => cmpEta H S (latticePoint z0) x * g x with hΦdef
  have hΦlip : EucLip (5 * K_G) Φ := cmpEta_mul_eucLip hd' hglip hKG0 hg0 hH hS.le
  have hgbd : ∀ x, |g x| ≤ K_G * (6 * S) := by
    intro x
    by_cases hx : x ∈ U
    · refine (cmp_abs_le_dist_boundary hd' hglip hg0 (by linarith only [hS])
        (le_of_lt hx)).trans (mul_le_mul_of_nonneg_left ?_ hKG0)
      exact sub_le_self _ (vecEuclideanNorm_nonneg _)
    · rw [hg0 x hx, abs_zero]
      exact mul_nonneg hKG0 (by linarith only [hS])
  have hΦB : CmpBLip univ Φ := by
    refine cmpBLip_of_eucLip hΦlip (mul_nonneg (by norm_num) hKG0) (M := K_G * (6 * S))
      (fun x => ?_) univ
    have hη := cmpEta_mem_Icc H S (latticePoint z0) x
    rw [hΦdef]
    dsimp only
    rw [abs_mul, abs_of_nonneg hη.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hη.2).trans (hgbd x)
  -- the finite index sets
  have hIfin : (cmpRootsIn p st U).Finite := G.finite U hUb
  set I := hIfin.toFinset with hIdef
  have hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U := fun i => hIfin.mem_toFinset
  have hIr : ∀ i ∈ I, i ∈ oldRoots p st := fun i hi => ((hI i).mp hi).1
  have hJfin := finite_cmpCells p n ν z z0 Pm
  set J := hJfin.toFinset with hJdef
  have hJ : ∀ k, k ∈ J ↔ k ∈ cmpCells p n ν z z0 Pm := fun k => hJfin.mem_toFinset
  have hAfin : (annIndex p st S z0).Finite := hann n st hadm p S z0
  obtain ⟨Ψ0, hΨf, hΨg⟩ := exists_competitor_h10 G hπ n ν z z0 Pm rfl rfl hH hI hJ (g := g)
    F hΦB u Du hu
  have hΦ0 : ∀ y, 6 * S - 3 * H < vecEuclideanNorm (y - latticePoint z0) → Φ y = 0 := by
    intro y hy
    simp only [hΦdef, cmpEta_eq_zero hH hy.le, zero_mul]
  obtain ⟨hformula, -, -⟩ := cmpW_facts G hH hI hΦB hΦ0
  -- the two representatives give the same competitor
  have hΦae : (fun x => cmpEta H S (latticePoint z0) x * Ψ.toH1Function.toFun x)
      =ᵐ[volume] Φ := by
    have h := (ae_restrict_iff' hUo.measurableSet).mp hgae
    filter_upwards [h] with x hx
    by_cases hxU : x ∈ U
    · simp only [hΦdef, hx hxU]
    · have h6 : 6 * S ≤ vecEuclideanNorm (x - latticePoint z0) := not_lt.mp hxU
      simp only [hΦdef, cmpEta_eq_zero (S := S) hH
        (show 6 * S - 3 * H ≤ vecEuclideanNorm (x - latticePoint z0) by
          linarith only [h6, hH]), zero_mul]
  have hrepr : competitorPsi p st π n ν z z0 Pm Ψ.toH1Function.toFun F u =ᵐ[volume]
      competitorPsi p st π n ν z z0 Pm g F u := by
    have hmean (i : Label d) : cmpAnnMean p st i
        (fun x => cmpEta H S (latticePoint z0) x * Ψ.toH1Function.toFun x) =
          cmpAnnMean p st i Φ := by
      unfold cmpAnnMean
      exact average_congr (ae_restrict_of_ae hΦae)
    filter_upwards [hΦae] with y hy
    unfold competitorPsi cmpW
    change piAnn p st y * (cmpEta H S (latticePoint z0) y * Ψ.toH1Function.toFun y) +
        (∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * cmpAnnMean p st i
          (fun x => cmpEta H S (latticePoint z0) x * Ψ.toH1Function.toFun x)) + _ =
      piAnn p st y * Φ y +
        (∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * cmpAnnMean p st i Φ) + _
    rw [hy]
    simp only [hmean]
  refine ⟨g, Ψ0, hg0, hgae, hgd, hΨf, hrepr, fun y hy => ?_, ?_⟩
  · have h := cmp_abs_le_near_boundary hd' hglip hKG0 hg0 hH hS.le
      (cmpEta_transition hH hy).1.le
    refine h.trans ?_
    have he : 4 * K_G * H = C₃ * CF * H * S ^ (1 - (d : ℝ)) := by
      rw [hKG, hM, hC₃]
      ring
    rw [he]
    have hS0 : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
    have hle : C₃ ≤ C₁ + 2 * C₂ + C₃ := by linarith only [hC₁0, hC₂0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hCF) hH.le) hS0
  -- the almost-everywhere facts
  have hηd : ∀ᵐ y ∂volume, DifferentiableAt ℝ (cmpEta H S (latticePoint z0)) y :=
    (cmpEta_eucLip hH S (latticePoint z0)).ae_differentiableAt (inv_nonneg.mpr hH.le)
  have hlamd : ∀ᵐ y ∂volume, ∀ i ∈ I, DifferentiableAt ℝ (lamAnn p st i) y :=
    (eventually_all_finset I).mpr fun i hi =>
      (G.lam_lip (hIr i hi)).ae_differentiableAt
        (div_nonneg (by norm_num) (G.radius i (hIr i hi)).1.le)
  have hfI : ∀ᵐ y ∂volume, ∀ i ∈ I, dlam i y = classicalGradient (lamAnn p st i) y ∧
      vecEuclideanNorm (dlam i y) ≤ 5 / i.radius ∧
      (dlam i y ≠ 0 → y ∈ clearA i.center i.radius) :=
    (eventually_all_finset I).mpr fun i hi =>
      G.dlam_facts (hIr i hi) (hdlam i (hIr i hi)).1 (hdlam i (hIr i hi)).2
  have hfA : ∀ᵐ y ∂volume, ∀ i ∈ hAfin.toFinset,
      (dlam i y ≠ 0 → y ∈ clearA i.center i.radius) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' := (hAfin.mem_toFinset.mp hi).1
    filter_upwards [G.dlam_facts hi' (hdlam i hi').1 (hdlam i hi').2] with y h
    exact h.2.2
  have huniq := G.dlam_unique hIr hdlam
  filter_upwards [ae_restrict_mem hUo.measurableSet, hΨg, ae_restrict_of_ae hηd,
    ae_restrict_of_ae hlamd, ae_restrict_of_ae hfI, ae_restrict_of_ae hfA,
    ae_restrict_of_ae huniq] with y hyU hgrad hηy hlamy hIy hAy huy
  intro R
  set D : Label d → Vec d := fun i => classicalGradient (lamAnn p st i) y with hD
  set a : (Fin d → ℤ) → ℝ := fun k => cmpCellWeight π H (cellCenter p n z k) y with ha
  set q : (Fin d → ℤ) → Vec d := fun k => cmpSlope H F (cellCenter p n z k) with hq
  set P : Vec d := ∑ k ∈ J, a k • q k with hP
  set gΦ : Vec d := classicalGradient Φ y with hgΦdef
  have hgdy := hgd y hyU
  have hgΦ : gΦ = cmpEta H S (latticePoint z0) y • (F y - V y) +
      g y • classicalGradient (cmpEta H S (latticePoint z0)) y := by
    have hgg : classicalGradient g y = F y - V y := by
      funext j
      change fderiv ℝ g y (basisVec j) = _
      rw [hgdy.2, vecDot_basisVec_right]
    rw [hgΦdef, hΦdef, cmp_cgrad_mul hηy hgdy.1, hgg]
  have hΦdiff : DifferentiableAt ℝ Φ y := hηy.mul hgdy.1
  -- `Ṽ` as a sum over the roots meeting `U`
  have hvt : cmpVtilde p st dlam S z0 V y = piAnn p st y • V y -
      ∑ i ∈ I, vecDot (V i.center) (y - cmpAnnBar p st i) • D i := by
    unfold cmpVtilde
    congr 1
    have h1 : ∑ᶠ i ∈ annIndex p st S z0,
          vecDot (V i.center) (y - cmpAnnBar p st i) • dlam i y =
        ∑ i ∈ I, vecDot (V i.center) (y - cmpAnnBar p st i) • dlam i y := by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext i
      constructor
      · rintro ⟨hi, hne⟩
        have hdl : dlam i y ≠ 0 := fun h => hne (by simp only [h, smul_zero])
        have hyA := hAy i (hAfin.mem_toFinset.mpr hi) hdl
        refine ⟨(hI i).mpr ⟨hi.1, y, ?_, hyU⟩, hne⟩
        exact (show vecEuclideanNorm (y - i.center) < 1.60 * i.radius from hyA.2).trans
          (mul_lt_mul_of_pos_right (by norm_num) (G.radius i hi.1).1)
      · rintro ⟨hi, hne⟩
        have hir := hIr i hi
        refine ⟨⟨hir, ?_⟩, hne⟩
        have hVne : V i.center ≠ 0 := fun h => hne (by
          have h0 : vecDot (0 : Vec d) (y - cmpAnnBar p st i) = 0 := by simp [vecDot]
          simp only [h, h0, zero_smul])
        have hp : vecEuclideanNorm (i.center - latticePoint z0) < 2 * S :=
          hVsupp (subset_tsupport _ hVne)
        have hr := G.radius i hir
        have hcl : closure (eBall i.center (1.62 * i.radius)) ⊆
            closedEBall i.center (1.62 * i.radius) :=
          closure_minimal
            (fun w hw => le_of_lt (show vecEuclideanNorm (w - i.center) < _ from hw))
            (isClosed_le (continuous_vecEuclideanNorm.comp
              (continuous_id.sub continuous_const)) continuous_const)
        refine hcl.trans fun w hw => ?_
        have hw' : vecEuclideanNorm (w - i.center) ≤ 1.62 * i.radius := hw
        have h := vecEuclideanNorm_add_le (w - i.center) (i.center - latticePoint z0)
        rw [sub_add_sub_cancel] at h
        change vecEuclideanNorm (w - latticePoint z0) < 4 * S
        linarith only [h, hw', hp, hr.2, hHS, hH]
    rw [h1]
    exact Finset.sum_congr rfl fun i hi => by rw [(hIy i hi).1]
  have hcs : cmpCellSum p st π n ν z z0 Pm F u Du y =
      ∑ k ∈ J, (a k • (Du k y - q k) + cmpT p st (u k) (q k) y •
        classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y) := by
    unfold cmpCellSum
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext k
    exact ⟨fun h => ⟨(hJ k).mpr h.1, h.2⟩, fun h => ⟨(hJ k).mp h.1, h.2⟩⟩
  have hR : R = cmpR I (piAnn p st y) (Φ y) (F y) (V y) P gΦ
      (fun i => cmpAnnMean p st i Φ) (fun i => V i.center)
      (fun i => y - cmpAnnBar p st i) D := by
    have hid := cmp_expand_identity I J (piAnn p st y) (Φ y) (F y) (V y) gΦ
      (fun i => cmpAnnMean p st i Φ) (fun i => lamAnn p st i y) (fun i => V i.center)
      (fun i => y - cmpAnnBar p st i) D a (fun k => cmpT p st (u k) (q k) y) q
      (fun k => Du k y)
      (fun k => classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y)
      (cmp_piAnn_eq G hI hyU)
    rw [← hP] at hid
    rw [← hid]
    change cmpVtilde p st dlam S z0 V y + Ψ0.toH1Function.grad y - F y -
      cmpCellSum p st π n ν z z0 Pm F u Du y = _
    rw [hvt, hcs, hgrad, cmpW_gradient G hI hformula hyU hΦdiff hlamy]
  have hDn : ∀ i ∈ I, vecEuclideanNorm (D i) ≤ 5 / i.radius := fun i hi => by
    change vecEuclideanNorm (classicalGradient (lamAnn p st i) y) ≤ _
    rw [← (hIy i hi).1]
    exact (hIy i hi).2.1
  have hDs : ∀ i ∈ I, D i ≠ 0 → y ∈ clearA i.center i.radius := fun i hi h =>
    (hIy i hi).2.2 (by rwa [(hIy i hi).1])
  have hDu : ∀ i ∈ I, ∀ j ∈ I, D i ≠ 0 → D j ≠ 0 → i = j := fun i hi j hj h1 h2 =>
    huy i hi j hj (by rwa [(hIy i hi).1]) (by rwa [(hIy j hj).1])
  -- the cell slopes
  have hQU : ∀ k ∈ J, cube (cellCenter p n z k) (1.5 * H) ⊆ U := by
    intro k hk w hw
    have h2 : w ∈ cube (cellCenter p n z k) (2 * H) :=
      cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH])
    have h3 : vecEuclideanNorm (w - latticePoint z0) < 6 * S - 4 * H :=
      ((hJ k).mp hk).1 h2
    change vecEuclideanNorm (w - latticePoint z0) < 6 * S
    linarith only [h3, hH]
  have hqb : ∀ k ∈ J, vecEuclideanNorm (q k) ≤ M := by
    intro k hk
    have h := cmp_slope_near (a := 0) hFc hFb hH (hQU k hk) fun x hx => by
      rw [sub_zero]
      exact hFb x (hQU k hk hx)
    rwa [sub_zero] at h
  have hsum : ∑ k ∈ J, |a k| ≤ A := sum_abs_cmpCellWeight_le hπ hH hπb (latticePoint z) y J
  have hPb : vecEuclideanNorm P ≤ A * M :=
    cmp_norm_weighted_sum_le J a q hM0 hsum fun k hk _ => hqb k hk
  have hmain := cmp_remainder_bound G hIr hd' hH hS (F := F) (V := V) (g := g) (Φ := Φ) hM0
    hglip hg0 hΦlip hΦB (hFb y hyU) hVb hA0 hPb hgΦ (hGb y hyU) hDn hDs hDu
  rw [← hR, ← hC₁] at hmain
  have hS0 : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hfirst : vecEuclideanNorm R ≤ (C₁ + 2 * C₂ + C₃) * CF * S ^ (1 - (d : ℝ)) := by
    refine hmain.trans ?_
    rw [hM, ← mul_assoc]
    have hle : C₁ ≤ C₁ + 2 * C₂ + C₃ := by linarith only [hC₂0, hC₃0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hCF) hS0
  refine ⟨hfirst, ?_, fun hySig => ?_⟩
  · refine hfirst.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) hCF)
      (le_add_of_nonneg_right (Nat.cast_nonneg n))
  -- off the strip
  have hs1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd'
  have hρ : 0 < 6 * Real.sqrt d * H := by
    have : 0 < Real.sqrt d := zero_lt_one.trans_le hs1
    positivity
  have hyz : vecEuclideanNorm (y - latticePoint z0) ≤ 6 * S - 6 * H := by
    have hball := (cmp_ball_of_notMem_strip (U := U) (P := Pm) hρ hyU hySig).1
    have h := cmp_norm_add_le_of_eBall_subset hd' hρ hball
    have h' : H ≤ Real.sqrt d * H := le_mul_of_one_le_left hH.le hs1
    linarith only [h, h']
  have hone : ∑ k ∈ J, a k = 1 := by
    have h := finsum_cmpCells_eq_one hd' hπ p n ν z z0 Pm hyU hySig
    rw [← h]
    symm
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext k
    exact ⟨fun h => ⟨(hJ k).mpr h.1, h.2⟩, fun h => ⟨(hJ k).mp h.1, h.2⟩⟩
  have hosc : vecEuclideanNorm (F y - P) ≤ A * c * M * Real.sqrt (H / S) := by
    have he : F y - P = ∑ k ∈ J, a k • (F y - q k) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hone, one_smul]
    set Mo : ℝ := c * M * Real.sqrt (H / S) with hMo
    have hMo0 : 0 ≤ Mo := mul_nonneg (mul_nonneg hc0 hM0) (Real.sqrt_nonneg _)
    have hAe : A * c * M * Real.sqrt (H / S) = A * Mo := by
      rw [hMo]
      ring
    rw [he, hAe]
    refine cmp_norm_weighted_sum_le J a _ hMo0 hsum fun k hk hak => ?_
    have hya := mem_cube_of_cmpCellWeight_ne_zero hπ hH hak
    rw [vecEuclideanNorm_sub_comm]
    refine cmp_slope_near hFc hFb hH (hQU k hk) fun x hx => ?_
    refine (hFh x (hQU k hk hx) y hyU).trans ?_
    have hxy : vecEuclideanNorm (x - y) ≤ 2 * Real.sqrt d * H := by
      refine (cmp_norm_sub_le_of_mem_cube hya hx (by linarith only [hH])).trans ?_
      have h0 : 0 ≤ Real.sqrt d * H := mul_nonneg (Real.sqrt_nonneg _) hH.le
      have h1 : Real.sqrt d * (1.4 * H / 2 + 1.5 * H / 2) = 1.45 * (Real.sqrt d * H) := by
        ring
      have h2 : 2 * Real.sqrt d * H = 2 * (Real.sqrt d * H) := by ring
      linarith only [h0, h1, h2]
    have hsq : Real.sqrt (vecEuclideanNorm (x - y)) ≤ c * Real.sqrt H := by
      refine (Real.sqrt_le_sqrt hxy).trans_eq ?_
      rw [hc, Real.sqrt_mul (by positivity)]
    have hpow : S ^ (1 / 2 - (d : ℝ)) * Real.sqrt H =
        S ^ (1 - (d : ℝ)) * Real.sqrt (H / S) := by
      rw [Real.sqrt_div hH.le, Real.sqrt_eq_rpow S,
        show 1 / 2 - (d : ℝ) = (1 - d) - 1 / 2 by ring, Real.rpow_sub hS]
      ring
    calc CF * S ^ (1 / 2 - (d : ℝ)) * Real.sqrt (vecEuclideanNorm (x - y))
        ≤ CF * S ^ (1 / 2 - (d : ℝ)) * (c * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hCF (Real.rpow_nonneg hS.le _))
      _ = c * CF * (S ^ (1 / 2 - (d : ℝ)) * Real.sqrt H) := by ring
      _ = Mo := by
          rw [hpow, hMo, hM]
          ring
  have hoff : ∀ b : ℝ, (∀ i ∈ oldRoots p st, i.radius ≤ b) →
      vecEuclideanNorm R ≤ C₂ * M * (Real.sqrt (H / S) + Real.sqrt (b / S)) := by
    intro b hb
    have h := cmp_remainder_bound_off G hIr hH hHS (F := F) (V := V) (g := g) (Φ := Φ)
      hCF hM hΦdef hΦB (hΦlip.continuous (mul_nonneg (by norm_num) hKG0)) hgd hFh hVl hyz
      hA0 hc0 hosc hgΦ hDn hDs hDu hb
    rwa [← hR, ← hC₂] at h
  refine ⟨fun b hb => (hoff b hb).trans ?_, ?_⟩
  · have hle : C₂ ≤ C₁ + 2 * C₂ + C₃ := by linarith only [hC₁0, hC₂0, hC₃0]
    have h0 : 0 ≤ Real.sqrt (H / S) + Real.sqrt (b / S) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM0) h0).trans_eq ?_
    rw [hM]
    ring
  · have h := hoff H fun i hi => (G.radius i hi).2.trans (by linarith only [hH])
    have hr0 : 0 ≤ T.r n := by
      unfold ScaleParameters.r
      positivity
    have hsq : Real.sqrt (H / S) ≤ T.r n ^ (-(0.2 * K.tau α)) := by
      refine (Real.sqrt_le_sqrt hHSr).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0]
      congr 1
      ring
    have hr1 : 0 ≤ T.r n ^ (-(0.2 * K.tau α)) := Real.rpow_nonneg hr0 _
    have h2 : C₂ * M * (Real.sqrt (H / S) + Real.sqrt (H / S)) ≤
        (2 * C₂) * M * T.r n ^ (-(0.2 * K.tau α)) := by
      have h3 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC₂0 hM0)
      have e1 : C₂ * M * (Real.sqrt (H / S) + Real.sqrt (H / S)) =
          2 * (C₂ * M * Real.sqrt (H / S)) := by ring
      have e2 : (2 * C₂) * M * T.r n ^ (-(0.2 * K.tau α)) =
          2 * (C₂ * M * T.r n ^ (-(0.2 * K.tau α))) := by ring
      linarith only [h3, e1, e2]
    refine (h.trans h2).trans ?_
    have hle : 2 * C₂ ≤ C₁ + 2 * C₂ + C₃ := by linarith only [hC₁0, hC₃0]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hM0) hr1).trans_eq ?_
    rw [hM]
    ring

end IsotropicDrift.UpdateCompetitor

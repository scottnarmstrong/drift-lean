/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.Moments2.Cells
public import IsotropicDrift.Proofs.Moments2.Marks
public import IsotropicDrift.Proofs.Moments2.Root
public import IsotropicDrift.Proofs.Moments2.Omega
public import IsotropicDrift.Proofs.MomentsGlue.Core
import IsotropicDrift.Proofs.Moments2.StepTwo
import IsotropicDrift.Proofs.Moments2.StepThree
import IsotropicDrift.Proofs.Moments3.RunRatio
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Moments3.RatioBounds
import IsotropicDrift.Proofs.Moments3.Leaf
import IsotropicDrift.Proofs.Moments3.WeakEquation
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage
import PDEFoundation.Ambient.CoefficientField

/-!
# The sparse comparison for the run (Section 14)

`mom_sparse_estimate`: for the run of the construction through `t = n + 1` (with `𝒮(i)`, `i ≤ n`),
a date `b = m + 1`, `9 ≤ b`, `m ≤ n`, a hit core with root cube `Q_top`, a level `h` with
`h + 4 ≤ m` (that is `h < I = b - 4`) and a cube `U` of side `R = L_U r_h` with
`10⁴√d ≤ L_U ≤ L_h` and `4U ⊆ 4Q_top` whose marked cells of level `h` meeting `4U` are `M`
(`m(U) = |M| ≤ L_U/(100√d)`, i.e. `U` sparse), and any set `H_U` containing the fills of the
components of the union of the cubes `1.5q`, `q ∈ M`:

`|log ρ_b x - log ρ_b y| ≤ C_S (1 + |M|) + C_S L_h^{1/2} T₀³ R ‖b_{m_b} - b_{m_h}‖_{L̲^{2d}(4U)}`

for all `x, y ∈ (2.6U ∖ H_U) ∩ Ω_h`, `T₀ = r_h^{δ₁}`. Conditional on the clause `e_b = 0` of the
statement `p.install`(i) and on the second clause of the statement `p.records`(i), written out as
hypotheses (as in `mom_ratio_estimate`).
-/

public section

open MeasureTheory Filter Set PDE IsotropicDrift.Foundations
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (A2) for a realization with contrast at most `3/2`: `|ξ|² ≤ ξ·aξ` and `|aξ| ≤ (3/2)|ξ|`. -/
theorem momGlue_ellipticity {ω : Realization d} {Lam : ℝ}
    (hω : InRealizationSpace Lam ω) (h1 : 1 ≤ Lam) (h2 : Lam ≤ 3 / 2) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (ω.a x) ξ) ∧
        vecEuclideanNorm (matVecMul (ω.a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ := by
  filter_upwards [hω.2.1] with x hx ξ
  have hA : IsEllipticMatrix 1 Lam (ω.a x) :=
    ⟨one_pos, h1, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
  refine ⟨(hx ξ).1, ?_⟩
  have henergy := vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix hA ξ
  set η := matVecMul (ω.a x) ξ with hη
  have hcs : vecDot ξ η ≤ vecEuclideanNorm ξ * vecEuclideanNorm η :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have h3 : vecEuclideanNorm η * vecEuclideanNorm η ≤
      Lam * vecEuclideanNorm ξ * vecEuclideanNorm η := by
    rw [← pow_two, vecEuclideanNorm_sq, mul_assoc]
    exact henergy.trans (mul_le_mul_of_nonneg_left hcs (zero_le_one.trans h1))
  have h4 : vecEuclideanNorm η ≤ Lam * vecEuclideanNorm ξ := by
    rcases (vecEuclideanNorm_nonneg η).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (zero_le_one.trans h1) (vecEuclideanNorm_nonneg ξ)
    · exact le_of_mul_le_mul_right h3 h
  exact h4.trans (mul_le_mul_of_nonneg_right h2 (vecEuclideanNorm_nonneg ξ))

/-- **`e.mom.sparse` for the run** (Section 14). -/
theorem mom_sparse_estimate (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0)
    (h_records : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ e ∈ (run.state (n + 1) ω).pending,
            ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
              ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) :
    ∃ CS : ℝ, 1 ≤ CS ∧ ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity clauses
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
        (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
        let R := momTopSide (p.S.r (m - 4)) (momU p m co.radius)
        let xQ := momTopCenter (p.S.r (m - 4)) co.center
        ∀ h : ℕ, h + 4 ≤ m → ∀ (xU : Vec d) (LU : ℝ), 10 ^ 4 * Real.sqrt d ≤ LU →
          LU ≤ p.S.bigL h → cube xU (4 * (LU * p.S.r h)) ⊆ cube xQ (4 * R) →
          ∀ M : Finset (Fin d → ℤ), (M.card : ℝ) ≤ LU / (100 * Real.sqrt d) →
          (∀ q, q ∈ M ↔ momMarked p kit run h q ω ∧
            (momCell (p.S.r h) q ∩ cube xU (4 * (LU * p.S.r h))).Nonempty) →
          ∀ HU : Set (Vec d),
            (∀ x ∈ cubeUnion (fun q : Fin d → ℤ => p.S.r h • latticePoint q)
                (3 * p.S.r h / 4) M,
              compFill (fun q : Fin d → ℤ => p.S.r h • latticePoint q) (3 * p.S.r h / 4) M x ⊆
                HU) →
          ∀ x ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
          ∀ y ∈ (cube xU (26 / 10 * (LU * p.S.r h)) \ HU) ∩ momOmega (run.state n ω).labels h,
            |Real.log ((run.state (m + 1) ω).fields.rho x) -
                Real.log ((run.state (m + 1) ω).fields.rho y)| ≤
              CS * (1 + (M.card : ℝ)) +
                CS * (Real.sqrt (p.S.bigL h) * (p.S.r h ^ p.K.delta1 p.α) ^ 3 *
                  (LU * p.S.r h) *
                  (avgLpNorm (2 * d : ℕ) (cube xU (4 * (LU * p.S.r h)))
                    (fun w => vecEuclideanNorm
                      (ω.b (p.S.m (m + 1)) w - ω.b (p.S.m h) w))).toReal) := by
  obtain ⟨CS, hCS1, hcore⟩ := momGlue_sparse_core hd
  refine ⟨CS, hCS1, fun κ => ?_⟩
  have h2 := mom_step_two_root hd h_install κ
  have h3 := mom_step_three_unmarked hd h_records κ
  have h4 := mom_step_three_meshes hd κ
  have h5 := mom_obstacle_inclusions hd
  unfold ForHierarchyScales at hcore h5
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_)
    (eventuallyDim_and (eventuallyDim_and h2 h3) (eventuallyDim_and (eventuallyDim_and hcore h4) h5))
  obtain ⟨⟨h2, h3⟩, ⟨hC, h4⟩, h5⟩ := h
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  have eC := hC α hα hαd
  have e4 := h4 α hα hαd
  have e5 := h5 α hα hαd
  unfold EventuallyScales at e2 e3 eC e4 e5 ⊢
  filter_upwards [e2, e3, eC, e4, e5] with mb a2 a3 aC a4 a5
  have hη : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [a2, a3, aC, a4, a5, hη] with η b2 b3 bC b4 b5 hη
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3
    m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit R xQ h hh xU LU hLU1 hLU2 hsub M hcard hMiff HU hHU
    x hx y hy
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hroot := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    (fun ω hω => ⟨(hH3 ω hω).2.1, (hH3 ω hω).2.2.2⟩) m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit
  have hR0 : 0 ≤ R := by
    have h1 := hroot.1.1
    have h2 := hroot.1.2.1.1
    have h3 : 0 ≤ momU p m co.radius :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (hierarchy_radius_pos S _).le) h1
    exact le_trans (mul_nonneg (by norm_num) h3) h2
  have hres := hroot.2.2.2.1
  have hQo : IsOpen (cube xQ (5 * R)) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub5 : cube xU (4 * (LU * S.r h)) ⊆ cube xQ (5 * R) :=
    hsub.trans (Set.pi_mono fun i _ => Ioo_subset_Ioo (by linarith only [hR0])
      (by linarith only [hR0]))
  have hhn : h ≤ n := by omega
  have hH := ((hIH h hhn).h2 ω hω).1
  have h3h := (hIH h hhn).h3 ω hω
  have hreph := hrun.state_representative h (by omega) ω
  have hrepb := hrun.state_representative (m + 1) (by omega) ω
  have h3b : IsW1pLocWithGrad (2 * d : ℕ) (run.state (m + 1) ω).fields.rho
        (run.state (m + 1) ω).fields.drho ∧
      (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
        (fun x => (run.state (m + 1) ω).fields.h x i j)
        ((run.state (m + 1) ω).fields.dh i j)) ∧
      (∀ x, 0 < (run.state (m + 1) ω).fields.rho x) ∧
      ∀ x, ((run.state (m + 1) ω).fields.h x).transpose =
        -(run.state (m + 1) ω).fields.h x := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · have h := (hIH (m + 1) (by omega)).h3 ω hω
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · obtain rfl : m = n := by omega
      exact hH3 ω hω
  have hLam : Lam ≤ 3 / 2 := by linarith only [hLam2, hη]
  -- the contrast of (H3) off `closure(B_{1.60}[ℋ_h])`
  have hremoved : removedSet p h (run.state h ω).labels ⊆
      closure (ballUnion 1.60 (run.state h ω).labels) := by
    refine ((b5 S hS h _ hH).2.1).trans (Set.Subset.trans ?_ subset_closure)
    refine iUnion₂_mono fun β hβ w hw => ?_
    have hrad := (hH.1.1 β hβ).1
    exact lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right (by norm_num) hrad.le)
  have hcon : ∀ᵐ w ∂(volume : Measure (Vec d)),
      w ∉ closure (ballUnion 1.60 (run.state h ω).labels) → ∀ ζ : Vec d,
        vecEuclideanNorm (matVecMul ((run.state h ω).fields.h w) ζ) ≤
          (K.cEff / 2 - |(run.state h ω).fields.rho w - 1|) * vecEuclideanNorm ζ := by
    refine h3h.2.2.2.2.mono fun w hw hmem ζ => ?_
    refine (hw (fun hc => hmem (hremoved hc)) ζ).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (vecEuclideanNorm_nonneg _))
    have h1 : (0 : ℝ) ≤ 2 ^ (-((h : ℝ) + 1)) := Real.rpow_nonneg zero_le_two _
    have h2 : 0 ≤ K.cEff / 2 * 2 ^ (-((h : ℝ) + 1)) :=
      mul_nonneg (half_pos K.cEff_pos).le h1
    change K.cEff / 2 * (1 - 2 ^ (-((h : ℝ) + 1))) ≤ K.cEff / 2
    linarith only [h2]
  -- the unmarked cells
  have hunm : ∀ j : Fin d → ℤ, ¬ momMarked p kit run h j ω →
      (∀ w ∈ momCell (S.r h) j,
        (S.r h ^ K.delta1 α)⁻¹ ≤ (run.state h ω).fields.rho w ∧
          (run.state h ω).fields.rho w ≤ S.r h ^ K.delta1 α) ∧
      avgLpNorm (2 * d : ℕ) (cube (S.r h • latticePoint j) (S.r h))
          (fun w => vecEuclideanNorm (gaugedDrift ω.a (ω.b (S.m h)) (run.state h ω).fields.rho
            (run.state h ω).fields.drho (run.state h ω).fields.dh w)) ≤
        ENNReal.ofReal (S.eps h / S.r h) := by
    intro j hj
    have h := b3 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH ω hω
      h hhn j hj
    exact ⟨h.2.1, h.2.2.2.2⟩
  obtain ⟨-, -, -, -, hΩ, -⟩ := b4 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n
    hrun hIH ω hω h hhn
  exact bC S hS h _ hH xU LU (LU * S.r h) (cube xQ (5 * R)) (momOmega (run.state n ω).labels h)
    HU ω.a (ω.b (S.m (m + 1))) (ω.b (S.m h)) (run.state (m + 1) ω).fields
    (run.state h ω).fields (fun q => momMarked p kit run h q ω) M rfl hLU1 hLU2 hQo hsub5 hcard
    hMiff hHU hω.1 (momGlue_ellipticity hω hLam1 hLam)
    (fun T hT i => hω.2.2 (S.m (m + 1)) T hT i) (fun T hT i => hω.2.2 (S.m h) T hT i)
    h3b.1 h3b.2.1 h3b.2.2.2 hrepb.1 h3b.2.2.1 h3h.1 h3h.2.1 h3h.2.2.2.1 hreph.1 h3h.2.2.1
    hreph.2.1 hcon hΩ hres hunm x hx y hy

end IsotropicDrift.Construction

end

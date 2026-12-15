/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.LinearW
public import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine
public import IsotropicDrift.Proofs.UpdateBounds.ChiCore
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.UpdatePartition.CurrentK3
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.UpdateBounds.PsiCap

/-!
# `p.update`, Step 2: `‖χ_lin - 1‖_∞ ≤ ¼ Λ_n M` (Section 11, first clause of `e.upd.linbd`)

`χ_lin - 1 = Σ_ν (ψ_ν + Σ_D w_{ν,D})` with `|ψ_ν| ≤ C_cap M` (`psiNu_bound`), `|w_{ν,D}| ≤ 3 C_cap M`
(`linear_w_bound`) and, at each point, at most `n + 1` holes acting (one per root generation, the
balls `B_{1.41 r_D}(x_D)` of one generation being disjoint). The depth constant `C_d` is large
after `C_cap` and absorbs `n_sub (1 + 3(n + 1)) C_cap` into `C_d^{n+1}/4`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem three_n_add_four_le (n : ℕ) : (3 * (n : ℝ) + 4) ≤ 4 * 16 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith only [ih, this]

/-- **`p.update`, Step 2, `e.upd.linbd`, first clause** (Section 11): `‖χ_lin - 1‖_{L^∞} ≤
¼ Λ_n M` with `Λ_n = C_d^{n+1}`. The hypothesis `hpatch` is the statement `patch_a` (Patch.lean),
written out; the other hypotheses are those of `linear_w_bound`. -/
theorem linear_chi_bound (hd : 3 ≤ d)
    (hpatch :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      -- linear in `(F, v, ξ)`
      (∀ (F F' : PDE.Vec d → PDE.Vec d) (v v' : PDE.Vec d → ℝ) (Dv Dv' ξ ξ' : PDE.Vec d → PDE.Vec d)
        (out out' : PatchOut d) (t : ℝ),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        IsPatchOut p kit n H tr D c F v Dv ξ out → IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
        IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
          (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
          ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
            fun x => out.E x + t • out'.E x⟩) ∧
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
        (∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out) ∧
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          (∀ (v' : PDE.Vec d → ℝ) (Dv' ξ' : PDE.Vec d → PDE.Vec d) (out' : PatchOut d),
            PatchData D c F v' Dv' ξ' → IsPatchOut p kit n H tr D c F v' Dv' ξ' out' →
              out'.E =ᵐ[volume] out.E) ∧
          ∃ (dF : PDE.Vec d → ℝ) (DdF Dw : PDE.Vec d → PDE.Vec d)
            (P₀ : PDE.Vec d → PDE.Mat d) (DP : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
            IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
            (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
            (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ, out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
            (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * R) → out.w x = 0) ∧
            out.P =ᵐ[volume] P₀ ∧
            IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * R)) P₀ DP ∧
            (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
            IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
            MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
            PDE.HasWeakGradientOn Set.univ out.w Dw ∧
            (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
              -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
            (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * R) \ ⋃ D' ∈ holes p H, D'.carrier) ∨
              out.E x = 0) ∧
            ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
                (vecIndicator (Vext p H) DdF) +
              ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y)))
    ) :
    ForParamsK fun κ C p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      κ.Standing p → IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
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
      ∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤
        (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine forParamsK_of_and_threshold_depth (Γ := ℝ → ℝ) (P := fun γ => ∀ a > 0, 0 ≤ γ a)
    (fun _ _ cCap => max 16 (16 * (nSub d : ℝ) * cCap)) hpatch
    (fun κ => (update_current_skew_gradient_bounds hd κ).imp fun C₃ h => ⟨h.1,
      ForHierarchyScales.and h.2 (ForHierarchyScales.and (updRes_geometry hd)
        (ForHierarchyScales.and (update_partition_scale_margins hd)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd)
        (ForHierarchyScales.and (vLin_bound hd) (ForHierarchyScales.and (psiNu_bound hd)
        (ForHierarchyScales.and (same_generation_balls_disjoint hd) (holeRootGen_le hd)))))))⟩) ?_
  intro κ γ C K E α hγ hC hdepth hα hαd
  obtain ⟨M₀, hM₀⟩ := substep_absorb hd K hα
    (Real.sqrt 1.01 * E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * γ E.cCap / E.cCap)
  refine ⟨M₀, fun S hS η Lam hηc0 hLam hLamη kit hkit hΨ₁ hΨ₂ => ?_⟩
  obtain ⟨hK3, hgeo, hmarg, hwsup, hvlin, hpsi, hdis, hgenle⟩ := hΨ₂
  intro dat n σ Pm st ω hStanding hH hω hσ hrep hρ hskew hH3 hcont hq hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hG : UpdResGeom p n st := hgeo E η Lam n st hH
  have hη : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hηc0])
  set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  have hcap0 : 0 ≤ E.cCap * M := mul_nonneg E.cCap_pos.le hMnn
  -- the bound for `w_{ν,D}`
  have hwcore : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤ 3 * (E.cCap * M) := by
    intro ν hν D hD
    have hgb := (hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1 hStanding
      hH hLam hη hω hσ hρ hH3 hdat.2.2.1 (fun z => hdat.2.2.2.1 ν hν z)
      (fun z => ⟨hcont ν hν z, hq ν hν z, ((hdat.2.2.2.2.1 ν hν).1 z).1⟩)
      (hdat.2.2.2.2.1 ν hν).2.1).2.2
    refine linear_w_core hd hC hMnn (hγ _ E.cCap_pos) hω hLam hη hrep hρ hskew hH3 hdat hν hD
      hG ?_ ?_ (hvlin E η Lam dat n σ Pm st ω ν hH D hD.1) ?_ ?_
    · intro D' hD' hPH F v Dv ξ hPD out hout
      obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
        st.fields.drho st.fields.h st.fields.dh hPH
      obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
      obtain ⟨-, dF, DdF, Dw, P₀, DP, hsol, -, -, -, -, -, -, -, -, -, -, -, -, -, hbound, -⟩ :=
        hmain out hout
      exact ⟨dF, DdF, hsol, (le_self_add.trans le_self_add).trans hbound⟩
    · intro tr c F v Dv ξ out hout
      obtain ⟨dF, DdF, h1, h2, -⟩ :=
        hwsup E η Lam n st.labels hH D hD.1 kit tr c F v Dv ξ out hout
      exact ⟨dF, DdF, h1, h2⟩
    · filter_upwards [hgb] with x hx
      exact hx
    · exact hM₀ S hS E η Lam n ν
  -- the support of `w_{ν,D}`
  have hsupp : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ eBall D.rootCenter (1.41 * D.rootRadius) → (dat.lin ν D).w x = 0 := by
    intro ν hν D hD
    have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
    obtain ⟨-, -, -, -, hs⟩ := hwsup E η Lam n st.labels hH D hD.1 kit 0 _ _ _ _ _ _ hlin
    exact hs
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hbound := chiLin_sub_one_le (Aψ := E.cCap * M) (Aw := 3 * (E.cCap * M))
    (by linarith only [hcap0]) hcount
    (fun D hD D' hD' hne hg => hdis n st.labels hH D hD.1 D' hD'.1 hne hg)
    (fun D hD => hgenle n st.labels hH D hD.1)
    (fun ν hν => hpsi E η Lam dat n σ Pm st ω ν hH) hwcore hsupp
  filter_upwards [hbound] with x hx
  refine hx.trans ?_
  have hdepth' := hdepth
  have hc16 : (16 : ℝ) ≤ E.cDepth := (le_max_left _ _).trans hdepth'
  have hc2 : 16 * (nSub d : ℝ) * E.cCap ≤ E.cDepth := (le_max_right _ _).trans hdepth'
  have hpow : (16 : ℝ) ^ n ≤ E.cDepth ^ n := pow_le_pow_left₀ (by norm_num) hc16 n
  have h3 := three_n_add_four_le n
  have hnS : (0 : ℝ) ≤ nSub d := Nat.cast_nonneg _
  have hcc : 0 < E.cCap := E.cCap_pos
  have e1 : (nSub d : ℝ) * (E.cCap * M + ((n : ℝ) + 1) * (3 * (E.cCap * M))) =
      ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M := by ring
  rw [e1]
  have e2 : ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) ≤
      (1 / 4) * E.cDepth ^ (n + 1) := by
    calc (nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)
        ≤ (nSub d : ℝ) * E.cCap * (4 * 16 ^ n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 4) * ((16 * (nSub d : ℝ) * E.cCap) * 16 ^ n) := by ring
      _ ≤ (1 / 4) * (E.cDepth * E.cDepth ^ n) := by
          gcongr
      _ = (1 / 4) * E.cDepth ^ (n + 1) := by rw [pow_succ]; ring
  calc ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M
      ≤ ((1 / 4) * E.cDepth ^ (n + 1)) * M := mul_le_mul_of_nonneg_right e2 hMnn
    _ = _ := by ring


end IsotropicDrift.Construction

end

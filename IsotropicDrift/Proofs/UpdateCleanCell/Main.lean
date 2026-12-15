/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.UpdateCells.CellSolution
import IsotropicDrift.Proofs.Constitutive.Theorem
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UpdateCleanCell.Prefix
import IsotropicDrift.Proofs.UpdateCleanCell.Hypotheses
import IsotropicDrift.Proofs.UpdateCleanCell.Excess
import IsotropicDrift.Proofs.UpdateCleanCell.Kappa
import IsotropicDrift.Proofs.UpdateCleanCell.UStar
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `p.update`, Step 4: the clean-cell estimate (Section 11, `e.upd.H`)

On `𝒢_{n+1}(z)`, every clean cell `W` (`2W ∩ 𝒫_n^- = ∅`) with `2W ⊆ z + 56 T □₀` satisfies, with
`W' = x_W + (7/4) H □₀` and `κ = r^{-0.22 τ}`, for `p ∈ ℝ^d` and `t ∈ H¹₀(W'; ℝ^d)`,
`‖u_{W,p} - p·x‖_{L̲²(W')} ≤ κ H |p|` and `|⨍_{W'} (q̂_{W,p} - σ_n p)·t| ≤ κ H |p| ‖∇t‖_{L̲²(W')}`.
This is `t.constitutive`(b) with `U = 2W`, `l = h`, `H' = H`, `σ = σ_n`, `N = n`, `ℋ_n`, `𝐜 = a_n`,
`λ_* = r^{-δ₁}`, `e_* = 14 ε_{n-2}` and `Z = ∅`; `constitutiveHyp_cleanCell` checks its hypotheses.

The items of Step 4 used are explicit hypotheses:
* `(R1)` `⋃𝒫_n ⊆ 𝒫_n^-`;
* `(R6)` an integer point `w ∈ z + 57 T □₀` with `B_{b_n}(w) ⊄ 𝒫_n^-` is good at date `n`;
* the floor: `ρ_n ≥ r^{-δ₁}` on the holes meeting `2W` (from `(R6)`, `(R7)` and the fact that a hole
  meeting `2W` misses `𝒫_n^-`).

The data `(u_{W,p}, q̂_{W,p})` are the cell solution `IsCellSolutionFor` and the current
representative `constitutiveQhat` of `t.constitutive`, before its part (a).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The `eBall` centre lemma, restated for the cell centre. -/
private theorem mem_eBall_centre {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rw [sub_self]
  have : vecEuclideanNorm (0 : Vec d) = 0 := by
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  rw [this]
  exact hr

/-- **The clean-cell estimate `e.upd.H`** (Section 11). -/
theorem clean_cell_estimate (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ (run : Run d) (n : ℕ), IsRunUpTo p kit P X run (n + 1) →
        InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
        -- (R1) `⋃𝒫_n ⊆ 𝒫_n^-`
        pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆
          (RepairCtx.ofRun p (good p kit run) run ω).mask n →
        -- (R6) an integer point with `B_{b_n}(w) ⊄ 𝒫_n^-` is good at date `n`
        (∀ w : Fin d → ℤ, latticePoint w ∈ cube (latticePoint z) (57 * p.S.r (n + 1)) →
          ¬ eBall (latticePoint w) ((RepairCtx.ofRun p (good p kit run) run ω).bRad n) ⊆
            (RepairCtx.ofRun p (good p kit run) run ω).mask n → good p kit run n w ω) →
        -- the cell `W = x_W + H □₀`, `x_W = z + H k`: `2W ⊆ z + 56 T □₀`, clean
        ∀ k : Fin d → ℤ,
          cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
            cube (latticePoint z) (56 * p.S.r (n + 1)) →
          Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) →
          -- the floor: `ρ_n ≥ r^{-δ₁}` on the holes meeting `2W`
          (∀ D ∈ holes p (run.state n ω).labels,
            (D.carrier ∩ cube (cellCenter p n z k) (2 * p.rShifted (n + 1))).Nonempty →
              ∀ x ∈ D.carrier, p.S.r n ^ (-p.K.delta1 p.α) ≤ (run.state n ω).fields.rho x) →
          ∀ (pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
            UpdateCells.IsCellSolutionFor p kit n (run.state n ω) ω (cellCenter p n z k) pp u Du →
            avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
                (fun x => |u x - vecDot pp x|) ≤
              ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
                vecEuclideanNorm pp) ∧
            ∀ t : Fin d → H10Function (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1))),
              |∫ x in cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)),
                  vecDot (constitutiveQhat kit (run.state n ω).labels
                      (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
                      (fun x => matVecMul ((run.state n ω).coeff ω x) (Du x)) (fun _ => 0) x -
                    run.sigma n • pp) (fun i => (t i).toFun x) /
                  volume.real (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))| ≤
                p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) * vecEuclideanNorm pp *
                  Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)),
                    ∑ i, vecNormSq ((t i).grad x)) := by
  refine (forConstructionsK_of_forParameters_forParamsK (forParameters_cleanCellParams hd)
    (Ψ₁ := fun p kit => ∀ (N : ℕ) (H : Set (Label d)) (xU : PDE.Vec d) (LU l σ lamS eS : ℝ)
      (c : PDE.Vec d → PDE.Mat d) (Z : Set (PDE.Vec d)),
      ConstitutiveHyp p N H xU LU l σ lamS eS c Z →
        ConstitutiveConcl kit p N H xU LU l σ lamS eS c Z ∧
        ConstitutiveConcl kit p N H xU LU l σ lamS eS (fun x => (c x).transpose) Z)
    (t_constitutive hd)).mono ?_
  intro p kit Ω _ P X hpp run n hrun hind ω hω z _ hR1 hR6 k hbox hclean hfloor pp u Du hsol
  obtain ⟨hcc, ht⟩ := hpp
  obtain ⟨hΛ1, hΛ, hm, hsc, hgeom⟩ := hcc
  have hd0 : 0 < d := by omega
  obtain ⟨hdata, hδ, hD⟩ := hsc n
  have hτ : 0 < p.K.tau p.α := hdata.t_pos
  obtain ⟨hδ0, hδt⟩ := delta1_pos_le (K := p.K) (α := p.α) hd hτ
  obtain ⟨hlam_pos, hlam_le⟩ := lamS_facts hdata hδ hδ0
  have hrep := hrun.state_representative n (Nat.le_succ n) ω
  obtain ⟨hadm, -⟩ := hind.h2 ω hω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hind.h3 ω hω
  obtain ⟨hrem, hhol⟩ := hgeom n _ hadm
  have hσ := hind.h3_sigma
  set st := run.state n ω with hst
  set H := p.rShifted (n + 1) with hH
  set xW := cellCenter p n z k with hxW
  have hHpos : 0 < H := by rw [hH]; unfold ConstructionParams.rShifted; positivity
  -- the cell centre is an integer point
  obtain ⟨xi, hxi⟩ : ∃ xi : Fin d → ℤ, latticePoint xi = xW := by
    refine ⟨fun i => z i + ((3 : ℤ) ^ p.S.mShifted (n + 1)) * k i, ?_⟩
    funext i
    simp [latticePoint, hxW, cellCenter, ConstructionParams.rShifted]
  have hUo : IsOpen (cube xW (2 * H)) := Foundations.PoincareForms.isOpen_cube _ _
  have hUb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * H)).isBoundedDomain.isBounded
  have hxU : xW ∈ cube xW (2 * H) := fun i _ => ⟨by linarith only [hHpos], by linarith only [hHpos]⟩
  -- the exponent comparisons
  have hHr : H ≤ p.S.r n := by
    have h1 := hdata.b_le_c
    rw [hH, rShifted_eq_rpow, radius_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hbox2 : cube xW (2 * H) ⊆ cube (latticePoint xi) (4 * p.S.r n) := by
    rw [hxi]
    exact cube_mono_side (by linarith only [hHr, hHpos])
  have h40 : 40 * p.rShifted n ≤ H := by
    have := forty_mul_le hdata
    rw [hH, rShifted_eq_rpow, rShifted_eq_rpow]
    exact this
  -- the good point and (H4)
  have hmem57 : latticePoint xi ∈ cube (latticePoint z) (57 * p.S.r (n + 1)) := by
    have hr : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
    rw [hxi]
    exact cube_mono_side (by linarith only [hr]) (hbox hxU)
  have hbpos : 0 < (RepairCtx.ofRun p (good p kit run) run ω).bRad n := by
    unfold RepairCtx.bRad
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd0)
    have hr : 0 < ((RepairCtx.ofRun p (good p kit run) run ω).p.S.r n) := by
      change 0 < p.S.r n
      unfold ScaleParameters.r; positivity
    positivity
  have hgood : good p kit run n xi ω := by
    refine hR6 xi hmem57 fun hsub => ?_
    rw [hxi] at hsub
    exact (Set.disjoint_left.mp hclean) hxU (hsub (mem_eBall_centre hbpos))
  have h4 := hind.h4 ω hω xi hgood
  have hexc : ∀ y : Fin d → ℤ, cube (latticePoint y) (p.rShifted n) ⊆ cube xW (2 * H) →
      ExcessAtMost (cube (latticePoint y) (p.rShifted n))
        (faceModified p.K st.labels (cube (latticePoint y) (p.rShifted n)) (run.sigma n)
          (st.coeff ω)) (run.sigma n) (p.epsLadder n 2) := fun y hQ =>
    excess_of_goodEventBounds h4 hR1 (hQ.trans hbox2) (hclean.mono_left hQ)
  have hHyp := constitutiveHyp_cleanCell (xW := xW) hd hm hdata hδ hω hΛ1 hrep hρ hskew hH3 hΛ
    hσ hadm hrem hhol hfloor hexc
  have hcoerc := cell_coeff_floor (xW := xW) (lamS := p.S.r n ^ (-p.K.delta1 p.α)) hd0 hω hΛ1
    hskew hH3 hrem hhol hfloor hlam_pos hlam_le
  obtain ⟨hC, -⟩ := ht n st.labels xW (2 * H) (p.rShifted n) (run.sigma n)
    (p.S.r n ^ (-p.K.delta1 p.α)) (p.epsLadder n 2) (st.coeff ω) ∅ hHyp
  obtain ⟨DG, hDG⟩ := hsol
  obtain ⟨g, hg, -⟩ := Foundations.ConstitutiveCore.exists_h1_linear_datum hUo hUb pp
  have hmem : MemLp (fun _ : Vec d => (0 : ℝ)) 2 (volume.restrict (cube xW (2 * H))) :=
    MemLp.zero
  have hDir : IsDirichletSolution (cube xW (2 * H)) (st.coeff ω) (fun _ => 0) (fun _ => 0)
      (freeFill kit st.labels xW (2 * H) g.toFun) DG u Du := by
    rw [hg]
    exact hDG
  obtain ⟨-, hb⟩ := hC g (fun _ => 0) DG u Du hmem hDir
  obtain ⟨hb1, hb2⟩ := hb rfl (fun _ => rfl) hcoerc xi H pp hxi.symm rfl h40 hg
  have hκ := kappa_le_of_scales p n hdata hδ0 hδt hD
    (uStar_le_scale hm hadm (cube xW (2 * H))).1 (uStar_le_scale hm hadm (cube xW (2 * H))).2
  refine ⟨hb1.trans ?_, fun t => (hb2 t).trans ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ hHpos.le) (vecEuclideanNorm_nonneg pp))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ hHpos.le) (vecEuclideanNorm_nonneg pp)) (Real.sqrt_nonneg _)

end IsotropicDrift.UpdateCleanCell

end

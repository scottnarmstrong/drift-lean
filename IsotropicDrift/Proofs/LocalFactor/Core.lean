/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.LocalFactor.Representative
import IsotropicDrift.Proofs.LocalFactor.Boundary
import IsotropicDrift.Proofs.LocalFactor.DriftTail
import IsotropicDrift.Proofs.LocalFactor.Measurable
import IsotropicDrift.Proofs.Cover.Environment
import IsotropicDrift.Foundations.DriftLimit.Convergence

/-!
# Proposition `p.factor`, given the equation of `ρ` (Section 15)

All four steps of the proof of Proposition `p.factor`. The only property of the invariant density
used in the print is that it is a continuous positive weak solution of
`∇·(aᵗ∇ρ + ρ b) = 0` on `B_z` (Theorem `t.structure`(iv), Section 15); it is a
hypothesis here, and is derived from the run in `IsotropicDrift.Proofs.LocalFactor.Main`.
-/

public section

open PDE MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Construction Foundations Foundations.RoughDrift

/-- **Proposition `p.factor` for the environment alone**: all four steps, for a random
environment of small contrast and any continuous positive field `ρ` which almost surely solves
`∇·(aᵗ∇ρ + ρ b) = 0` weakly on `B_z`. No construction enters. -/
theorem localFactor_environment (d : ℕ) (hd : 3 ≤ d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ α η Lam : ℝ, 1 < α → 0 < η → η ≤ c → 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Ellipticity P 1 Lam a → ScaleDecomposition P 1 η α a bs →
      ∀ b : Ω → Vec d → Vec d, IsDriftLimit P bs b →
      ∀ ρ : Ω → Vec d → ℝ, (∀ᵐ ω ∂P, Continuous (ρ ω) ∧ (∀ x, 0 < ρ ω x)) →
      ∀ z : Fin d → ℤ,
        (∀ᵐ ω ∂P, ∃ ρH : H1Function (eBall (latticePoint z) (Real.sqrt d)), ρH.toFun = ρ ω ∧
          IsWeakAdjointSol (a ω) (b ω) (eBall (latticePoint z) (Real.sqrt d)) ρH) →
        (∀ᵐ ω ∂P, UniquelySolvable (IsUnitAdjointSolution
            (eBall (latticePoint z) (Real.sqrt d)) (a ω) (b ω))) ∧
        ∃ Hz : Ω → Vec d → ℝ, (∀ x, Measurable fun ω => Hz ω x) ∧
          (∀ᵐ ω ∂P, ContinuousOn (Hz ω) (eBall (latticePoint z) (Real.sqrt d)) ∧
            (∀ x ∈ eBall (latticePoint z) (Real.sqrt d), 0 < Hz ω x) ∧
            ∀ u, IsUnitAdjointSolution (eBall (latticePoint z) (Real.sqrt d)) (a ω) (b ω) u →
              u.toFun =ᵐ[volume.restrict (eBall (latticePoint z) (Real.sqrt d))] Hz ω) ∧
          IsBigOGammaOne P (fun ω => ⨆ x ∈ eBall (latticePoint z) (Real.sqrt d),
            ENNReal.ofReal |Real.log (Hz ω x)|) (C * η) ∧
          ∀ᵐ ω ∂P, ∀ x ∈ eBall (latticePoint z) (Real.sqrt d),
            (∃ y, vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω y ≤ ρ ω x / Hz ω x) ∧
              ∃ y, vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω x / Hz ω x ≤ ρ ω y := by
  obtain ⟨c, K, hc0, hc, hK, hrep⟩ := localFactor_representative d hd
  obtain ⟨Kt, -, htail⟩ := localFactor_drift_tail d hd
  refine ⟨K * Kt, c ^ 2 / 16, by positivity, ?_⟩
  intro α η Lam hα hη0 hηc h1 h2 Ω _ P _ a bs henv hell hscale b hb ρ hρ z heq
  obtain ⟨B, hB⟩ : ∃ B, B = eBall (latticePoint z) (Real.sqrt d) := ⟨_, rfl⟩
  rw [← hB]
  have heq : ∀ᵐ ω ∂P, ∃ ρH : H1Function B, ρH.toFun = ρ ω ∧
      IsWeakAdjointSol (a ω) (b ω) B ρH := by
    subst hB
    exact heq
  have hd₀ : 0 < d := by omega
  have hr := localFactor_radius_pos hd
  have hBo : IsOpen B := hB ▸ localFactor_isOpen_eBall _ hr
  have hBb : Bornology.IsBounded B := hB ▸ localFactor_isBounded_eBall _ hr
  have hLam : Lam ≤ 1 + c ^ 2 / 16 := h2.trans (add_le_add le_rfl hηc)
  have hgood : ∀ᵐ ω ∂P, AEStronglyMeasurable (a ω) (volume.restrict B) ∧
      (∀ᵐ x ∂volume.restrict B, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a ω x - 1) ξ) ≤ c * vecEuclideanNorm ξ) ∧
      (∀ i : Fin d, MemLp (fun x => b ω x i) (2 * d : ℕ) (volume.restrict B)) := by
    filter_upwards [IsotropicDrift.Cover.ae_inRealizationSpace hd hα hη0 henv hell hscale,
      localFactor_ae_memLp_drift hd hα hη0 henv hell hscale hb] with ω hω hbω
    have hc1 : c ≤ 1 := by linarith only [hc]
    have hn := localFactor_near_identity (ω := realize a bs ω) hω h1 hc0.le hc1 hLam
    have hm : AEStronglyMeasurable (a ω) volume := hω.1
    have hn' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a ω x - 1) ξ) ≤ c * vecEuclideanNorm ξ := hn
    exact ⟨hm.restrict, ae_restrict_of_ae hn', hbω.2 B hBb⟩
  -- (1) existence and uniqueness
  have huniq : ∀ᵐ ω ∂P, UniquelySolvable (IsUnitAdjointSolution B (a ω) (b ω)) :=
    hgood.mono fun ω h => localFactor_uniquelySolvable hd hBo hBb hc h.1 h.2.1 h.2.2
  refine ⟨huniq, ?_⟩
  -- (4) a measurable representative, through a measurable version of the drift
  let e : Ω → Vec d → Vec d := fun ω x => ∑' l, increment bs l ω x
  have he : Measurable (Function.uncurry e) :=
    Measurable.tsum fun l => DriftLimit.measurable_increment henv.2 l
  have hbe : ∀ᵐ ω ∂P, b ω =ᵐ[volume] e ω :=
    DriftLimit.ae_eq_of_isDriftLimit hd₀ henv hb
      (DriftLimit.isDriftLimit_tsum hd₀ henv hscale (mul_nonneg hη0.le zero_le_one) hα)
  obtain ⟨Hz, hHm, hHz⟩ := localFactor_measurable_representative P hd hBo hBb (a := a) (b := b)
    (e := e) hc0.le hc henv.1 he (by
      filter_upwards [hgood, hbe] with ω h h'
      exact ⟨h.2.1, h.2.2, ae_restrict_of_ae h'⟩)
  -- (2), (3) the continuous representative is `Hz`
  have hmain : ∀ᵐ ω ∂P, ∃ v : H1Function B, IsUnitAdjointSolution B (a ω) (b ω) v ∧
      ContinuousOn v.toFun B ∧ (∀ x ∈ B, Hz ω x = v x) ∧ ∀ x ∈ B, 0 < v x ∧
        |Real.log (v x)| ≤ K * (eLpNorm (fun w => vecEuclideanNorm (b ω w))
          (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B)).toReal := by
    filter_upwards [hgood, hHz] with ω h hH
    subst hB
    obtain ⟨v, hv, hvc, hvb⟩ := hrep (latticePoint z) (a ω) (b ω) h.1 h.2.1 h.2.2
    exact ⟨v, hv, hvc, hH v hv hvc, hvb⟩
  refine ⟨Hz, hHm, ?_, ?_, ?_⟩
  · filter_upwards [hmain, huniq] with ω ⟨v, hv, hvc, hHv, hvb⟩ hu
    have haeq : v.toFun =ᵐ[volume.restrict B] Hz ω := by
      filter_upwards [ae_restrict_mem hBo.measurableSet] with x hx
      exact (hHv x hx).symm
    refine ⟨hvc.congr fun x hx => hHv x hx, fun x hx => ?_, fun u hsol => ?_⟩
    · rw [hHv x hx]
      exact (hvb x hx).1
    · exact (hu.2 u v hsol hv).trans haeq
  · intro t ht
    have h : P {ω | ENNReal.ofReal (t * (Kt * η)) < eLpNorm (fun w => vecEuclideanNorm (b ω w))
        (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
      subst hB
      exact htail α hα η hη0 Ω P a bs b henv hscale hb z t ht
    refine le_trans (measure_mono_ae ?_) h
    filter_upwards [hmain] with ω ⟨v, _, _, hHv, hvb⟩ hlt
    change ENNReal.ofReal (t * (K * Kt * η)) <
      ⨆ x ∈ B, ENNReal.ofReal |Real.log (Hz ω x)| at hlt
    have hsup : (⨆ x ∈ B, ENNReal.ofReal |Real.log (Hz ω x)|) ≤
        ENNReal.ofReal K * eLpNorm (fun w => vecEuclideanNorm (b ω w))
          (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B) := by
      refine iSup₂_le fun x hx => ?_
      rw [hHv x hx]
      refine (ENNReal.ofReal_le_ofReal (hvb x hx).2).trans ?_
      rw [ENNReal.ofReal_mul hK]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _
    have heq : t * (K * Kt * η) = K * (t * (Kt * η)) := by ring
    rw [heq, ENNReal.ofReal_mul hK] at hlt
    exact lt_of_mul_lt_mul_left' (hlt.trans_le hsup)
  -- the boundary bound
  · filter_upwards [hgood, hmain, hρ, heq] with ω h ⟨v, hv, hvc, hHv, hvb⟩ hρω
      ⟨ρH, hρH, hsol⟩ x hx
    subst hB
    have hbd := localFactor_boundary hd (latticePoint z) hc h.1 h.2.1 h.2.2 v hv hvc
      (fun y hy => (hvb y hy).1) ρH (hρH.symm ▸ hρω.1) (fun y => hρH.symm ▸ hρω.2 y) hsol x hx
    rw [hρH, ← hHv x hx] at hbd
    exact hbd

/-- **Proposition `p.factor` from the equation of the invariant density**, in the form of the
construction: all clauses of Section 15, with the weak equation of `ρ` on `B_z` as a
hypothesis. The constant precedes the dimensional parameters. -/
theorem local_factor_of_density_equation {d : ℕ} (hd : 3 ≤ d) :
    ForConstructionsKC fun C p _ _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ ρ : _ → PDE.Vec d → ℝ,
        (∀ᵐ ω ∂P, Continuous (ρ ω) ∧ (∀ x, 0 < ρ ω x)) →
      ∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (Real.sqrt d)
        (∀ᵐ ω ∂P, ∃ ρH : PDE.H1Function B, ρH.toFun = ρ ω ∧
          Foundations.RoughDrift.IsWeakAdjointSol (X ω).a (b ω) B ρH) →
        (∀ᵐ ω ∂P, UniquelySolvable (IsUnitAdjointSolution B (X ω).a (b ω))) ∧
        ∃ Hz : _ → PDE.Vec d → ℝ, (∀ x, Measurable fun ω => Hz ω x) ∧
          (∀ᵐ ω ∂P, ContinuousOn (Hz ω) B ∧ (∀ x ∈ B, 0 < Hz ω x) ∧
            ∀ u, IsUnitAdjointSolution B (X ω).a (b ω) u →
              u.toFun =ᵐ[volume.restrict B] Hz ω) ∧
          IsBigOGammaOne P (fun ω => ⨆ x ∈ B, ENNReal.ofReal |Real.log (Hz ω x)|)
            (C * p.η) ∧
          ∀ᵐ ω ∂P, ∀ x ∈ B,
            (∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω y ≤ ρ ω x / Hz ω x) ∧
              ∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω x / Hz ω x ≤ ρ ω y := by
  intro _
  obtain ⟨C, c, hc, h⟩ := localFactor_environment d hd
  refine ⟨C, ?_⟩
  unfold EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall
    fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall
    fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα _
  refine Eventually.of_forall fun m => ?_
  filter_upwards [Ioc_mem_nhdsGT hc] with η hη
  intro S _ Lam h1 h2 Ω _ P _ a bs henv _ hell hscale _ kit _ b hb ρ hρ z
  exact h α η Lam hα hη.1 hη.2 h1 h2 Ω P a bs henv hell hscale b hb ρ hρ z

end IsotropicDrift.LocalFactor

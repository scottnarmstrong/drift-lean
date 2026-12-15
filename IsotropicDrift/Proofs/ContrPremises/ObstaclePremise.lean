/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Proofs.ContrPremises.PrefixTools
import IsotropicDrift.Proofs.ContrPremises.ObstacleGeom
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.Contrast
import IsotropicDrift.Proofs.ContractionStep2.Endpoint
import IsotropicDrift.Proofs.ContractionStep2.FacePairs
import IsotropicDrift.Proofs.ContractionStep2.Pasting
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Premise (b) of the contraction claim for the glued coefficient (`p.cstep#step3-b-obstacle`, Section 10)

`K` is the closure of `K^{(2.05)}` on the labels interior to some child `Q_i`, with retained balls
`Bs = retainedLabels 2.05 (nominalList I)`. The glued coefficient `c' = Σ 1_{Q_i} a_n^{∂Q_i}` is
admissible on the parent `W`, `IsFixedObstacleBalls p n Bs`, `|c' - Id| ≤ 2 c_eff` off `K`, the
retained balls have radius at most `η_ext ℓ/16` and the coverage by `K` and by the `1.5`-dilates of the
retained balls is at most `f_* = Σ_j r_j^{-dτ/8}`, by `ObstacleGeom`.
-/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.cstep#step3-b-obstacle`** (Section 10), without the harmonic approximation (which is
`p.harmonic`, applied in `HarmonicPremise`). -/
theorem obstacle_premise (hd : 3 ≤ d) {Λ₀ : ℝ} (hΛ₀ : 10 ≤ Λ₀) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω →
      ∀ (w : Vec d) (R ℓ : ℝ), 0 < R → p.S.r n ≤ R → Λ₀ * R ≤ ℓ →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → Vec d),
        (∀ i, cube (z i) R ⊆ cube w ℓ) →
        Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
        volume (cube w ℓ \ ⋃ i, cube (z i) R) = 0 →
        let st := run.state n ω
        let c := fun x => ∑ i, (cube (z i) R).indicator
          (cubeCoeff p.K (holes p st.labels) st ω (run.sigma n) (cube (z i) R)) x
        ∃ Bs : Set (Label d), IsFixedObstacleBalls p n Bs ∧
          IsCGData (cube w ℓ) c ∧
          IsNearIdentityOff p.K.cEff (cube w ℓ) (obstacleSet Bs) c ∧
          (∀ β ∈ Bs, β.radius ≤ etaExt d * (ℓ / 16)) ∧
          volume.real (eBall w (ℓ / 10) ∩ ⋃ β ∈ Bs, eBall β.center (1.5 * β.radius)) ≤
            (∑' j, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) * volume.real (eBall w (ℓ / 10)) ∧
          volume.real (eBall w (ℓ / 16) ∩ obstacleSet Bs) ≤
            (∑' j, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) * volume.real (eBall w (ℓ / 10)) := by
  classical
  refine ForConstructionsK.of_env (trivialForConstructionsK (d := d)) _
    (((obstacle_geometry hd (Λ₀ := Λ₀) hΛ₀).and (nominal_face_pair hd)).and
      (removed_subset_holes hd)) ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 _ _ _ _ _ _ ⟨⟨hGeom, hPair⟩, hRem⟩ _
    run n hRun hInd ω hω w R ℓ hR hrn hℓ ι _ _ z hsub hdisj hfull st c
  have hLam' : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  have hH := (hInd.h2 ω hω).1
  let Q : ι → Set (Vec d) := fun i => cube (z i) R
  let cQ := fun i => cubeCoeff p.K (holes p st.labels) st ω (run.sigma n) (Q i)
  let I := {β ∈ st.labels | ∃ i, eBall β.center (p.K.rSep * β.radius) ⊆ Q i}
  have hI : I ⊆ st.labels := fun _ h => h.1
  have hdet : ∀ β ∈ I, eBall β.center (p.K.rSep * β.radius) ⊆ cube w ℓ :=
    fun β h => let ⟨i, hi⟩ := h.2; hi.trans (hsub i)
  have hRpos : 0 < ℓ := by
    have : 0 < Λ₀ * R := mul_pos (by linarith only [hΛ₀]) hR
    linarith only [hℓ, this]
  have hW := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube w ℓ
  have hopen (i : ι) : IsOpen (Q i) := Foundations.PoincareForms.isOpen_cube _ _
  obtain ⟨hFixedBall, hrad, hcov1, hcov2⟩ := hGeom n st.labels hH I hI w R ℓ hR hrn hℓ hdet
  obtain ⟨_, hK₁, _, _, _⟩ := hPair n st.labels hH w ℓ I hI hdet
  let Bs := retainedLabels 2.05 (nominalList I)
  have hDataQ (i : ι) : IsCGData (Q i) (cQ i) :=
    isCGData_cubeCoeff_of_induction hRun hInd hL1 hω (z i) R
  have hData : IsCGData (cube w ℓ) c :=
    isCGData_sum_indicator_of_tiling hW.isOpen hW.isBoundedDomain.isBounded hsub hdisj hfull cQ
      hDataQ
  have hNearQ (i : ι) : IsNearIdentityOff p.K.cEff (Q i) (closure (fixedObstacle 2.05 (nominalList I))) (cQ i) :=
    cubeCoeff_nearIdentityOff_of_induction hRun hInd hL1 hLam' hω (z i) R _ isClosed_closure
      (hRem n st.labels hH).1 fun β hβ hd' x hx =>
        hK₁ (mem_iUnion₂.mpr ⟨β, ⟨hβ, i, hd'⟩, hx⟩)
  have hNear := isNearIdentityOff_sum_indicator_of_tiling isClosed_closure hopen hsub hdisj hfull
    cQ hNearQ hData
  refine ⟨Bs, ?_, hData, by rw [hFixedBall]; exact hNear, hrad, hcov1, hcov2⟩
  -- the fixed obstacle `K^{(2.05)}` of the nominal list of the interior labels
  refine ⟨st.labels, hH, 1, 2.05, nominalList I, ?_, le_rfl, ?_, by norm_num, by norm_num, rfl⟩
  · linarith only [one_le_cAttach d]
  · have hIH : IsHierarchy n I :=
        ⟨fun β hb => hH.1.1 β (hI hb), fun U hU => (hH.1.2 U hU).subset fun β hb => ⟨hI hb.1, hb.2⟩⟩
    obtain ⟨hi, ha⟩ := nominalList_isRescaledList hIH
    exact ⟨hi, fun b hb => ⟨hI (ha b hb).1, (ha b hb).2⟩⟩

end IsotropicDrift.Construction

end

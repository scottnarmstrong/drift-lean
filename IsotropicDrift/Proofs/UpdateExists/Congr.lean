/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Agree

/-!
# Almost-everywhere congruence of the substep objects

If the trials of two data agree a.e. on the balls `B_{6S}(z)`, the fluxes agree a.e. and the cutoff
gradients agree a.e., the thresholds `ϑ_z`, the capped trials and the means agree.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The trials of two data agree almost everywhere on the balls `B_{6 s_{ν+1}}(z)`. -/
structure TrialAE (p : ConstructionParams d) (dat dat' : UpdateData d) (n ν : ℕ) : Prop where
  f : dat.f ν =ᵐ[volume] dat'.f ν
  phi : ∀ z : Fin d → ℤ,
    dat.phi ν z =ᵐ[volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))]
      dat'.phi ν z
  dphi : ∀ z : Fin d → ℤ,
    dat.dphi ν z =ᵐ[volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))]
      dat'.dphi ν z

variable {p : ConstructionParams d} {dat dat' : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {ν : ℕ}

theorem avgLpNorm_congr_ae' {q : ℝ≥0∞} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : avgLpNorm q U f = avgLpNorm q U g := by
  unfold avgLpNorm
  exact eLpNorm_congr_ae (Measure.ae_smul_measure h _)

theorem vecAvgLpNorm_congr_ae {q : ℝ≥0∞} {U : Set (Vec d)} {F G : Vec d → Vec d}
    (h : F =ᵐ[volume.restrict U] G) : vecAvgLpNorm q U F = vecAvgLpNorm q U G :=
  avgLpNorm_congr_ae' (h.mono fun _ hx => congrArg vecEuclideanNorm hx)

theorem ball_ae_of_ball {β : Type*} {z : Fin d → ℤ} {r R : ℝ} (hr : r ≤ R) {f g : Vec d → β}
    (h : f =ᵐ[volume.restrict (eBall (latticePoint z) R)] g) :
    f =ᵐ[volume.restrict (eBall (latticePoint z) r)] g :=
  ae_restrict_of_ae_restrict_of_subset (fun x (hx : vecEuclideanNorm (x - latticePoint z) < r) =>
    show vecEuclideanNorm (x - latticePoint z) < R from lt_of_lt_of_le hx hr) h

theorem TrialAE.capTheta (h : TrialAE p dat dat' n ν) (z : Fin d → ℤ) :
    capTheta p dat n σ Pm st ω ν z = capTheta p dat' n σ Pm st ω ν z := by
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r
    positivity
  have e1 : eLpNorm (dat.phi ν z) ⊤
      (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) =
      eLpNorm (dat'.phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) :=
    eLpNorm_congr_ae (ball_ae_of_ball (r := 2 * substepScale p n (ν + 1))
      (R := 6 * substepScale p n (ν + 1)) (by linarith only [hS]) (h.phi z))
  have e2 : vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
      (vecIndicator (Vext p st.labels) (fun x =>
        dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))) =
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
      (vecIndicator (Vext p st.labels) (fun x =>
        dat'.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat'.dphi ν z x))) := by
    refine vecAvgLpNorm_congr_ae ?_
    have h1 : ∀ᵐ x ∂(volume.restrict (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))),
        dat.f ν x = dat'.f ν x := ae_restrict_of_ae h.f
    have h2 := ball_ae_of_ball (r := 4 * substepScale p n (ν + 1))
      (R := 6 * substepScale p n (ν + 1)) (by linarith only [hS]) (h.dphi z)
    filter_upwards [h1, h2] with x hx1 hx2
    unfold vecIndicator
    simp only [hx1, hx2]
  have e3 : vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
      (dat.f ν) = vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
      (dat'.f ν) := vecAvgLpNorm_congr_ae (ae_restrict_of_ae h.f)
  unfold IsotropicDrift.Construction.capTheta
  rw [e1, e2, e3]

theorem TrialAE.trialPhi (h : TrialAE p dat dat' n ν) (z : Fin d → ℤ) :
    trialPhi p dat n σ Pm st ω ν z =ᵐ[volume.restrict
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] trialPhi p dat' n σ Pm st ω ν z := by
  filter_upwards [h.phi z] with x hx
  unfold IsotropicDrift.Construction.trialPhi
  rw [h.capTheta (σ := σ) (Pm := Pm) (st := st) (ω := ω) z, hx]

theorem TrialAE.trialDPhi (h : TrialAE p dat dat' n ν) (z : Fin d → ℤ) :
    trialDPhi p dat n σ Pm st ω ν z =ᵐ[volume.restrict
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] trialDPhi p dat' n σ Pm st ω ν z := by
  filter_upwards [h.dphi z] with x hx
  unfold IsotropicDrift.Construction.trialDPhi
  rw [h.capTheta (σ := σ) (Pm := Pm) (st := st) (ω := ω) z, hx]

theorem TrialAE.trialQ (h : TrialAE p dat dat' n ν) (z : Fin d → ℤ) :
    trialQ p dat n σ Pm st ω ν z =ᵐ[volume.restrict
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] trialQ p dat' n σ Pm st ω ν z := by
  filter_upwards [h.dphi z, ae_restrict_of_ae h.f] with x hx hf
  unfold IsotropicDrift.Construction.trialQ
  rw [h.capTheta (σ := σ) (Pm := Pm) (st := st) (ω := ω) z, hx, hf]

/-- The mean `c_{zi}` agrees if the trials agree on a ball containing `A_i`. -/
theorem TrialAE.meanPhiAnn (h : TrialAE p dat dat' n ν) (z : Fin d → ℤ) (i : Label d)
    (hA : clearA i.center i.radius ∩ Vext p st.labels ⊆
      eBall (latticePoint z) (6 * substepScale p n (ν + 1))) :
    meanPhiAnn p dat n σ Pm st ω ν z i = meanPhiAnn p dat' n σ Pm st ω ν z i := by
  unfold IsotropicDrift.Construction.meanPhiAnn
  refine average_congr ?_
  exact ae_restrict_of_ae_restrict_of_subset hA
    (h.trialPhi (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)

end IsotropicDrift.Construction

end


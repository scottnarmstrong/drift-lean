/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.SweepInstall.Cutoff
import IsotropicDrift.Proofs.SweepInstall.Geometry
import IsotropicDrift.Proofs.SweepInstall.Components
import IsotropicDrift.Proofs.RepairConseq.Scales
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# Consequence (f): repair cutoffs and sweep geometry (Section 13)

The cutoff `ζ_γ` equals one on `B_{1.26 R}(x_γ)`, is supported in `B̄_{1.49 R}(x_γ)`, has weak gradient
bounded by `1/(.21 R)` and vanishing on the balls `B_{4 r̂_β}(x_β)`; `g_γ - 1` and `h^add_γ` vanish
off the support; `(𝒲_6, 𝒲_7)` is an increasing pair and every component of `𝒰_t` meeting `B̄_{1.50 R}`
lies in `B_{1.51 R}`.
-/

public section

open PDE MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_eBall' (z : Vec d) (r : ℝ) : IsOpen (eBall z r) := by
  have : eBall z r = (fun y => vecEuclideanNorm (y - z)) ⁻¹' Iio r := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- **(f), repair cutoffs and sweep geometry** (Section 13): cutoff, its weak slope and support, the
support of the installed corrections, and the component condition for the inward sweep. -/
theorem repair_cutoffs_sweep :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
      let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
      IsIncreasingPairBalls p n Us Vs ∧
      ∀ γ ∈ c.admitted n,
        let R := γ.radius
        let support := closedEBall γ.center (1.49 * R)
        (∀ x ∈ eBall γ.center (1.26 * R), c.zeta n γ x = 1) ∧
        tsupport (c.zeta n γ) ⊆ support ∧
        (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ ∧
          (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (Dζ x) ≤ 1 / (0.21 * R)) ∧
          ∀ β ∈ (c.st n).labels,
            Dζ =ᵐ[volume.restrict (eBall β.center (4 * (cRad d * β.radius)))] 0) ∧
        (∀ (kit : Kit d) (w : InstallWitness d), ∀ x ∉ support,
          c.gGroup n γ w x = 1 ∧ c.haddGroup kit n γ w x = 0) ∧
        ∀ x ∈ ballsSet Vs ∩ closure (eBall γ.center (1.50 * R)),
          connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.51 * R) := by
  refine forParameters_imp₂ sweepInstall_geometry sweepInstall_components ?_
  intro p hgeo hcomp c hc n hn hH hc5
  obtain ⟨hadm, -, -, hγgeo⟩ := hgeo c hc n hn hH hc5
  have hcomp' := hcomp c hc n hn hH hc5
  subst p
  refine ⟨⟨hn, c.nextLabels n, hadm, ⟨7, by decide⟩, by decide, ⟨6, by decide⟩, rfl, rfl, rfl⟩, ?_⟩
  intro γ hγ
  obtain ⟨hγpos, -, hfar, -, -⟩ := hγgeo γ hγ
  obtain ⟨h1, hs, ⟨hmem, hweak⟩, hbound, hzero⟩ := zeta_ramp_facts c n γ hγpos
  have hsupp : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius) := by
    refine hs.trans fun x hx => ?_
    change vecEuclideanNorm (x - γ.center) ≤ _
    by_contra hlt
    have hlt' : 1.49 * γ.radius ≤ vecEuclideanNorm (x - γ.center) := (not_le.mp hlt).le
    have := hfar x hlt'
    have hx' : distN c.p (c.st n).labels x γ.center ≤ 1.47 * γ.radius := hx
    have hlt2 := not_le.mp hlt
    nlinarith only [this, hx', hlt2, hγpos]
  refine ⟨zeta_eq_one_of_mem_eBall c n γ hγpos, hsupp, ⟨classicalGradient (c.zeta n γ), hmem, hweak,
    Filter.Eventually.of_forall fun x => by rw [one_div]; exact hbound x, fun β hβ => ?_⟩,
    fun kit w x hx => ?_, hcomp' γ hγ⟩
  · exact (ae_restrict_iff' (isOpen_eBall' _ _).measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hzero β hβ x hx)
  · have hz : c.zeta n γ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
    refine ⟨?_, ?_⟩
    · simp only [RepairCtx.gGroup, hz, zero_mul, add_zero, ite_self]
    · simp only [RepairCtx.haddGroup, hz, zero_smul, ite_self]

end IsotropicDrift.Construction

end

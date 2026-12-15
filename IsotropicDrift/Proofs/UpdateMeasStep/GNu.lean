/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.Partition
public import IsotropicDrift.Proofs.UpdateMeasStep.Convolution
import IsotropicDrift.Proofs.UpdateMeasStep.WeakLocal
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Foundations.MeasFields.Weak
import IsotropicDrift.Proofs.UpdateMeasStep.Trials

/-!
# The weak divergence `∇·𝐉_ν`, the gradients of `η_z`, and the field `𝐠_ν` (Section 11)

* the weak divergence of a field with a measurable version has one
  (`Foundations.MeasFields.hasMeasVersion_weakDivergence`);
* the weak gradient `∇η_z` of the partition has a measurable version;
* `𝐠_ν = a_n^{Z,t} Σ_z φ_z ∇η_z + Φ_S * 𝐉_ν - ∇Γ_S * ∇·𝐉_ν`: the first term is a finite-supported
  sum over the countable lattice, the convolutions are Borel in `(ω, x)`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- A field in `L^∞` on the whole space is locally integrable. -/
theorem locallyIntegrable_of_vecMemLp_top {F : PDE.Vec d → PDE.Vec d}
    (h : VecMemLp ⊤ Set.univ F) (j : Fin d) : LocallyIntegrable (fun x => F x j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h' : MemLp (fun x => F x j) ⊤ (volume.restrict K) :=
    (h j).mono_measure (Measure.restrict_mono (subset_univ K) le_rfl)
  exact memLp_one_iff_integrable.1 (h'.mono_exponent le_top)

/-- **The weak gradient `∇η_z` of the partition has a measurable version.** -/
theorem hasMeasVersion_deta {ν : ℕ} {z : Fin d → ℤ}
    (hEta : HasMeasVersion volume (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hdeta : ∀ ω, VecMemLp ⊤ Set.univ ((dt ω).deta ν z) ∧
      PDE.HasWeakGradientOn Set.univ (etaPart (st ω) (substepScale p n (ν + 1)) z)
        ((dt ω).deta ν z)) :
    HasMeasVersion volume (fun ω x => (dt ω).deta ν z x) := by
  have h := hasMeasVersion_weakGradient (U := Set.univ) isOpen_univ
    (F := fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x)
    (DF := fun ω => (dt ω).deta ν z)
    (by rw [Measure.restrict_univ]; exact hEta)
    (fun ω i => (locallyIntegrable_of_vecMemLp_top (hdeta ω).1 i).locallyIntegrableOn _)
    (fun ω => (hdeta ω).2)
  rwa [Measure.restrict_univ] at h

omit [MeasurableSpace Ω] in
/-- **`∇η_z` vanishes a.e. off the ball `B_{6S}(z)`**, since `η_z` vanishes off `B_{2S}(z)`. -/
theorem ae_deta_eq_zero_off_ball {ν : ℕ} {z : Fin d → ℤ} {ω : Ω}
    (hsupp : ∀ x, x ∉ eBall (latticePoint z) (2 * substepScale p n (ν + 1)) →
      etaPart (st ω) (substepScale p n (ν + 1)) z x = 0)
    (hdeta : VecMemLp ⊤ Set.univ ((dt ω).deta ν z) ∧
      PDE.HasWeakGradientOn Set.univ (etaPart (st ω) (substepScale p n (ν + 1)) z)
        ((dt ω).deta ν z)) :
    ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      (dt ω).deta ν z x = 0 := by
  have hS := substepScale_pos p n (ν + 1)
  have hU : IsOpen {x : PDE.Vec d | 2 * substepScale p n (ν + 1) <
      PDE.vecEuclideanNorm (x - latticePoint z)} :=
    isOpen_lt continuous_const
      (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
  have h := ae_weakGradient_eq_zero_on_open hU (f := etaPart (st ω) (substepScale p n (ν + 1)) z)
    (fun x hx => hsupp x (fun hx' => by
      have : PDE.vecEuclideanNorm (x - latticePoint z) < 2 * substepScale p n (ν + 1) := hx'
      exact absurd (hx.trans this) (lt_irrefl _)))
    (fun i => locallyIntegrable_of_vecMemLp_top hdeta.1 i) hdeta.2
  filter_upwards [h] with x hx hxB
  refine hx ?_
  have : 6 * substepScale p n (ν + 1) ≤ PDE.vecEuclideanNorm (x - latticePoint z) := not_lt.1 hxB
  show 2 * substepScale p n (ν + 1) < _
  linarith only [this, hS]

/-- **`φ_z ∇η_z` has a measurable version.** -/
theorem hasMeasVersion_trialPhi_smul_deta {ν : ℕ} {z : Fin d → ℤ}
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hdeta : HasMeasVersion volume (fun ω x => (dt ω).deta ν z x))
    (hz : ∀ ω, ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      (dt ω).deta ν z x = 0) :
    HasMeasVersion volume (fun ω x =>
      trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x • (dt ω).deta ν z x) := by
  have hBm := (isOpen_trialBall p n ν z).measurableSet
  have htp' := (HasMeasVersion.restrict_iff_indicator hBm).1 htp
  refine (htp'.smul hdeta).congr fun ω => ?_
  filter_upwards [hz ω] with x hx
  by_cases hxB : x ∈ eBall (latticePoint z) (6 * substepScale p n (ν + 1))
  · simp [indicator_of_mem hxB]
  · simp [hx hxB]

/-- **The weak divergence `∇·𝐉_ν` has a measurable version.** -/
theorem hasMeasVersion_divJ {ν : ℕ}
    (hJ : HasMeasVersion volume (fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x))
    (hdiv : ∀ ω, IsWeakDivergence (jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν)
      ((dt ω).divJ ν)) :
    HasMeasVersion volume (fun ω => (dt ω).divJ ν) := by
  have h := hasMeasVersion_weakDivergence (U := Set.univ) isOpen_univ
    (J := fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)
    (D := fun ω => (dt ω).divJ ν) (by rw [Measure.restrict_univ]; exact hJ)
    (fun ω => ((hdiv ω).2.1).locallyIntegrableOn _) (fun ω φ hφ hc _ => by
      simpa only [Measure.restrict_univ] using (hdiv ω).2.2 φ hφ hc)
  rwa [Measure.restrict_univ] at h

/-- **`𝐠_ν` has a measurable version.** -/
theorem hasMeasVersion_gNu {ν : ℕ} (hmol : Measurable kit.mollifier)
    (hA : HasMeasVersion volume (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x))
    (htp : ∀ z : Fin d → ℤ, HasMeasVersion volume (fun ω x =>
      trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x • (dt ω).deta ν z x))
    (hJ : HasMeasVersion volume (fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x))
    (hdiv : HasMeasVersion volume (fun ω => (dt ω).divJ ν)) :
    HasMeasVersion volume (fun ω x => gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x) := by
  have h1 : HasMeasVersion volume (fun ω x => matTVec (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x)
      (∑ᶠ z : Fin d → ℤ, trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x •
        (dt ω).deta ν z x)) :=
    hA.matrix_transpose.matVecMul (hasMeasVersion_finsum_countable htp)
  have h2 : HasMeasVersion volume (fun ω x => fun j => ∫ y,
      mollifierScaled kit.mollifier (substepScale p n (ν + 1)) (x - y) *
        jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν y j) :=
    HasMeasVersion.pi_iff.2 fun j => hasMeasVersion_convolution
      (measurable_mollifierScaled hmol _) (HasMeasVersion.pi_iff.1 hJ j)
  have h3 : HasMeasVersion volume (fun ω x => fun j => ∫ y,
      dGammaS kit (substepScale p n (ν + 1)) (x - y) j * (dt ω).divJ ν y) :=
    HasMeasVersion.pi_iff.2 fun j => hasMeasVersion_convolution
      (measurable_dGammaS kit _ j) hdiv
  exact (h1.add h2).sub h3

/-- **The skew field `𝕛_ν` has a measurable version.** -/
theorem hasMeasVersion_jjNu {ν : ℕ}
    (hJ : HasMeasVersion volume (fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)) :
    HasMeasVersion volume (fun ω x => jjNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x) :=
  HasMeasVersion.matrix_iff.2 fun i j =>
    (hasMeasVersion_convolution (measurable_dGammaS kit _ j) (HasMeasVersion.pi_iff.1 hJ i)).sub
      (hasMeasVersion_convolution (measurable_dGammaS kit _ i) (HasMeasVersion.pi_iff.1 hJ j))

end IsotropicDrift.Proofs.UpdateMeasStep

end

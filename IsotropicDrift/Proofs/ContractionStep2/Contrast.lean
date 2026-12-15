/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.Contraction.CoefficientBounds
import IsotropicDrift.Foundations.Params.Contrast
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-! # The stage coefficient outside the interior-label obstacle (Section 10) -/

public section

open PDE Matrix Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem gaugedCoeff_sub_one_apply (a h : Mat d) (ρ : ℝ) (v : Vec d) :
    (ρ • a - h - 1) *ᵥ v = ((a - 1) *ᵥ v + (ρ - 1) • (a *ᵥ v)) - h *ᵥ v := by
  rw [sub_mulVec, sub_mulVec, sub_mulVec, smul_mulVec, sub_smul, one_smul]
  abel

private theorem gaugedCoeff_close_to_one (K : DimensionalConstants d)
    {a h : Mat d} {ρ : ℝ}
    (ha : IsEllipticMatrix 1 (1 + K.c0) a)
    (hh : ∀ v : Vec d, vecEuclideanNorm (matVecMul h v) ≤
      (K.cEff / 2 - |ρ - 1|) * vecEuclideanNorm v) :
    ∀ v : Vec d, vecEuclideanNorm (matVecMul (ρ • a - h - 1) v) ≤
      K.cEff * vecEuclideanNorm v := by
  intro v
  have hc : 2 * Real.sqrt K.c0 ≤ K.cEff / 4 := by
    have hc := Real.sqrt_le_sqrt K.c0_le_cEff
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq K.cEff_pos.le, show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hc
    linarith only [hc]
  have hdiff := (K.norm_sub_one_le_of_contrast le_rfl
    (Proofs.Contraction.ellipticMatrix_sk_bounds K.c0_pos.le ha).1
    (Proofs.Contraction.ellipticMatrix_sk_bounds K.c0_pos.le ha).2) v
  have hAv := vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix ha v
  have hnon := vecEuclideanNorm_nonneg v
  have hρ' : |ρ - 1| * vecEuclideanNorm v ≤ K.cEff / 2 * vecEuclideanNorm v := by
    have h := (vecEuclideanNorm_nonneg _).trans (hh v)
    rw [sub_mul, sub_nonneg] at h
    exact h
  have hc₀ : K.c0 ≤ 1 / 2 := K.c0_le.trans (by norm_num)
  change vecEuclideanNorm ((ρ • a - h - 1) *ᵥ v) ≤ _
  rw [gaugedCoeff_sub_one_apply, sub_eq_add_neg]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_neg]
  refine (add_le_add (vecEuclideanNorm_add_le _ _) (hh v)).trans ?_
  rw [vecEuclideanNorm_smul]
  have hprod := mul_le_mul_of_nonneg_left hAv (abs_nonneg (ρ - 1))
  have hsmall := mul_le_mul hc₀ hρ'
    (mul_nonneg (abs_nonneg _) hnon) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcprod := mul_le_mul_of_nonneg_right hc hnon
  calc
    _ ≤ 2 * Real.sqrt K.c0 * vecEuclideanNorm v +
        |ρ - 1| * ((1 + K.c0) * vecEuclideanNorm v) +
        (K.cEff / 2 - |ρ - 1|) * vecEuclideanNorm v :=
      add_le_add_left (add_le_add hdiff hprod) _
    _ = 2 * Real.sqrt K.c0 * vecEuclideanNorm v + K.cEff / 2 * vecEuclideanNorm v +
        K.c0 * (|ρ - 1| * vecEuclideanNorm v) := by ring
    _ ≤ _ := by linarith only [hcprod, hsmall]

private theorem detector_subset_of_not_meets_frontier {B Q : Set (Vec d)}
    (hB : IsPreconnected B) (hQ : IsOpen Q)
    (hi : (B ∩ Q).Nonempty) (hf : ¬ (B ∩ frontier Q).Nonempty) : B ⊆ Q := by
  refine hB.subset_of_closure_inter_subset hQ hi ?_
  rintro x ⟨hx, hxB⟩
  by_contra hxQ
  exact hf ⟨x, hxB, by rw [frontier, hQ.interior_eq]; exact ⟨hx, hxQ⟩⟩

private theorem scalar_close_to_one {σ c : ℝ} (h : |σ - 1| ≤ c) (v : Vec d) :
    vecEuclideanNorm (matVecMul (σ • (1 : Mat d) - 1) v) ≤ c * vecEuclideanNorm v := by
  change vecEuclideanNorm ((σ • (1 : Mat d) - 1) *ᵥ v) ≤ _
  have hv : σ • v - v = (σ - 1) • v := by rw [sub_smul, one_smul]
  rw [sub_mulVec, smul_mulVec, one_mulVec, hv, vecEuclideanNorm_smul]
  exact mul_le_mul_of_nonneg_right h (vecEuclideanNorm_nonneg _)

/-- The near-identity premise for the faces estimates. The obstacle must cover
the nominal dilates belonging to the labels with detectors interior to the cube. -/
theorem cubeCoeff_nearIdentityOff_of_induction {Ω : Type*} [MeasurableSpace Ω]
    {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω}
    {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (hLam : 1 ≤ p.Lam) (hL : p.Lam ≤ 1 + p.K.c0)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (x : Vec d) (R : ℝ)
    (Kset : Set (Vec d)) (hClosed : IsClosed Kset)
    (hCover : removedSet p n (run.state n ω).labels ⊆ ballUnion 1.51 (run.state n ω).labels)
    (hInside : ∀ β ∈ (run.state n ω).labels,
      eBall β.center (p.K.rSep * β.radius) ⊆ cube x R →
      eBall β.center (1.51 * β.radius) ⊆ Kset) :
    IsNearIdentityOff p.K.cEff (cube x R) Kset
      (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)) := by
  classical
  let st := run.state n ω
  let Q := cube x R
  let σ := run.sigma n
  let c := cubeCoeff p.K (holes p st.labels) st ω σ Q
  have hcg : IsCGData Q c := isCGData_cubeCoeff_of_induction hRun hInd hLam hω x R
  refine ⟨hcg.2.2.1, hcg.2.2.2.1, hcg.2.2.2.2, ?_⟩
  have hμ : volume.restrict (Q \ Kset) ≤ volume := Measure.restrict_le_self
  have hdom := ae_restrict_mem (μ := volume) (hcg.1.measurableSet.diff hClosed.measurableSet)
  filter_upwards [hdom, ae_mono hμ hω.2.1, ae_mono hμ (hInd.h3 ω hω).2.2.2.2] with y hy hA hsmall
  intro v
  have hscalar := scalar_close_to_one hInd.h3_sigma v
  change vecEuclideanNorm (matVecMul (c y - 1) v) ≤ _
  dsimp only [c]
  unfold cubeCoeff faceModified
  split
  · exact hscalar
  · rename_i hface
    dsimp only
    split
    · exact hscalar
    · have hgood : y ∉ removedSet p n st.labels := by
        intro hbad
        obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp (hCover hbad)
        have hβr : 0 < β.radius := ((hInd.h2 ω hω).1.1.1 β hβ).1
        have hcr : (1 : ℝ) ≤ cRad d := by
          unfold cRad
          have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
          linarith only [hp]
        have hβd : y ∈ eBall β.center (p.K.rSep * β.radius) :=
          hb.trans_le (mul_le_mul_of_nonneg_right (by linarith only [p.K.rSep_ge, hcr]) hβr.le)
        have hf : ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty := by
          intro hmeet
          apply hface
          have hb4 : y ∈ eBall β.center (4 * (cRad d * β.radius)) :=
            eBall_mono_radius _ (by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (by linarith only [hcr]) hβr.le) hb
          exact mem_iUnion₂.mpr ⟨β, hβ, mem_iUnion.mpr ⟨hmeet, hy.1, hb4⟩⟩
        exact hy.2 (hInside β hβ (detector_subset_of_not_meets_frontier
          (eBall_preconnected _ _) hcg.1 ⟨y, hβd, hy.1⟩ hf) hb)
      have he : IsEllipticMatrix 1 (1 + p.K.c0) (ω.a y) := by
        refine ⟨one_pos, by linarith only [p.K.c0_pos], fun ξ => by simpa only [one_mul] using (hA ξ).1,
          fun ξ => ?_⟩
        exact (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hLam) hL)
          (vecNormSq_nonneg _)).trans (hA ξ).2
      have hh (ξ : Vec d) : vecEuclideanNorm (matVecMul (st.fields.h y) ξ) ≤
          (p.K.cEff / 2 - |st.fields.rho y - 1|) * vecEuclideanNorm ξ := (hsmall hgood ξ).trans (mul_le_mul_of_nonneg_right
        (by
          rw [sub_le_sub_iff_right]
          exact mul_le_of_le_one_right (by positivity [p.K.cEff_pos])
            (sub_le_self _ (by positivity))) (vecEuclideanNorm_nonneg ξ))
      exact (gaugedCoeff_close_to_one p.K he hh v).trans
        (mul_le_mul_of_nonneg_right (by linarith only [p.K.cEff_pos]) (vecEuclideanNorm_nonneg _))

end IsotropicDrift.Construction

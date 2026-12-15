/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.SeparatedFill
public import IsotropicDrift.Foundations.Neumann.Energy
import IsotropicDrift.Foundations.Poincare.SmoothDensity
import PDEFoundation.Sobolev.Inequalities.CubeShellPoincareMean
import PDEFoundation.Geometry.C1BoundaryBall
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
import IsotropicDrift.Foundations.Poincare.SegmentPoincare

/-!
# Uniform Poincaré and Neumann estimates on separated perforated shells

This gives the same-shell energy and Neumann estimates for the annular Poincaré estimates
under quantitative separation. The single ratio for the enlarged holes is
fixed before any geometric configuration. The norm uses ordinary volume.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private theorem isBounded_roundAnnulus (z : Vec d) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Bornology.IsBounded (roundAnnulus z a b) :=
  (isCompact_euclideanClosedBall z hb.le).isBounded.subset
    (sdiff_subset.trans (euclideanBall_subset_euclideanClosedBall_self _ _))

private theorem bounded_sq_poincare_on_perforated_of_smooth
    {n : ℕ} {ι : Type*} [Fintype ι] {U : Set (Vec (n + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc1 : HasC1Boundary U)
    (z : ι → Vec (n + 1)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, euclideanClosedBall (z i) (r i) ⊆ U)
    (hdisj : Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (r i))
      (euclideanClosedBall (z j) (r j)))
    {L : ℝ} (hL : 0 ≤ L)
    (hP : ∀ v : H1Function U, (∫ x in U, (v x - integralAverage U v) ^ 2) ≤
      L * ∫ x in U, vecNormSq (v.grad x))
    {C : ℝ}
    (hE : ∀ f : Vec (n + 1) → ℝ, ContDiff ℝ 1 f →
      ∃ v : H1Function U, EqOn v.toFun f (perforated U z r) ∧
        (∫ x in U, vecNormSq (v.grad x)) ≤
          C * ∫ x in perforated U z r, vecNormSq (classicalGradient f x))
    (u : H1Function (perforated U z r)) :
    (∫ x in perforated U z r, (u x - integralAverage (perforated U z r) u) ^ 2) ≤
      (L * C) * ∫ x in perforated U z r, vecNormSq (u.grad x) := by
  let W := perforated U z r
  have hW : IsOpen W := isOpen_perforated hU z r
  have hWU : W ⊆ U := sdiff_subset
  by_cases hne : W.Nonempty
  · have hWb := hUb.subset hWU
    refine poincare_sq_of_smooth hW hWb hne (hasC1Boundary_perforated hUc1 hU z r hr hsub hdisj)
      (fun f hf => ?_) u
    obtain ⟨v, hv, hvE⟩ := hE f (hf.of_le (by simp))
    let c := integralAverage U v
    have hvae : v.toFun =ᵐ[volumeOn W] f := by
      filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
      exact hv hx
    have hfi := (memLpOn_mono hWU v.memL2).ae_eq hvae
    calc
      _ ≤ ∫ x in W, (f x - c) ^ 2 :=
        setIntegral_sq_sub_integralAverage_le hfi (hW.measure_pos _ hne) hWb.measure_lt_top c
      _ = ∫ x in W, (v x - c) ^ 2 := by
        refine setIntegral_congr_fun hW.measurableSet fun x hx => ?_
        rw [hv hx]
      _ ≤ ∫ x in U, (v x - c) ^ 2 :=
        setIntegral_mono_set (integrableOn_sq_sub_const v Subset.rfl hUb.measure_lt_top c)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hWU)
      _ ≤ L * ∫ x in U, vecNormSq (v.grad x) := hP v
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hvE hL
  · have he : perforated U z r = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp only [he, setIntegral_empty, mul_zero, le_refl]

/-- Positive enlargement contains the original closed hole. -/
theorem closedBall_subset_enlarged (z : Vec d) {r q : ℝ} (hr : 0 < r) (hq : 1 < q) :
    euclideanClosedBall z r ⊆ euclideanClosedBall z (q * r) := by
  have hR : r ≤ q * r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.le hr.le
  intro x hx
  exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hr.le.trans hR)).mpr
    (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp hx).trans hR)

/-- Centered squared Poincaré on a perforated shell. The constant depends only
on dimension, the shell radius ratio, and the enlargement factor for the
separated holes. -/
theorem exists_uniform_poincare_sq_on_perforated_roundAnnulus (hd : 2 ≤ d)
    {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x R (Q * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (roundAnnulus x R (Q * R)) z r),
        (∫ y in perforated (roundAnnulus x R (Q * R)) z r,
          (u y - integralAverage (perforated (roundAnnulus x R (Q * R)) z r) u) ^ 2) ≤
          C * R ^ 2 * ∫ y in perforated (roundAnnulus x R (Q * R)) z r, vecNormSq (u.grad y) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨P, hP, hPoi⟩ := exists_poincare_sq_on_roundAnnulus hd hQ
    obtain ⟨E, hE, hExt⟩ := exists_smooth_energy_extension_perforated hd hq
    refine ⟨P * E, by positivity, fun {ι} _ x R hR z r hr hsub hdj u => ?_⟩
    let U := roundAnnulus x R (Q * R)
    have hQR : R < Q * R := by simpa only [one_mul] using mul_lt_mul_of_pos_right hQ hR
    have hU := isOpen_roundAnnulus x R (Q * R)
    have hUb := isBounded_roundAnnulus x R (hR.trans hQR)
    have hC1 : HasC1Boundary U := by
      unfold U roundAnnulus
      rw [← Neumann.roundAnnulus_eq_ball_sdiff_closedBall x hR.le (hR.trans hQR)]
      exact Neumann.hasC1Boundary_roundAnnulus x hR hQR
    have hsub' (i : ι) := closedBall_subset_enlarged (z i) (hr i) hq
    have h := bounded_sq_poincare_on_perforated_of_smooth hU hUb hC1 z r hr
      (fun i => (hsub' i).trans (hsub i)) (fun _ _ hij => (hdj hij).mono (hsub' _) (hsub' _))
      (by positivity : 0 ≤ P * R ^ 2) (hPoi x R hR)
      (hExt hU hUb z r hr hsub hdj) u
    rwa [mul_right_comm P (R ^ 2) E] at h

/-- Centered squared Poincaré on a ball with uniformly separated round holes. -/
theorem exists_uniform_poincare_sq_on_perforated_ball (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ euclideanBall x R) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (euclideanBall x R) z r),
        (∫ y in perforated (euclideanBall x R) z r,
          (u y - integralAverage (perforated (euclideanBall x R) z r) u) ^ 2) ≤
          C * R ^ 2 * ∫ y in perforated (euclideanBall x R) z r, vecNormSq (u.grad y) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨E, hE, hExt⟩ := exists_smooth_energy_extension_perforated hd hq
    let P : ℝ := ((2 : ℝ) ^ (n + 1) * 2) ^ 2
    refine ⟨P * E, by positivity, fun {ι} _ x R hR z r hr hsub hdj u => ?_⟩
    let U := euclideanBall x R
    have hU := isOpenBoundedConvexDomain_euclideanBall x hR
    have hUb := hU.isBoundedDomain.isBounded
    have hsub' (i : ι) := closedBall_subset_enlarged (z i) (hr i) hq
    have hne : U.Nonempty := ⟨x, by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_self,
        vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hR⟩
    have hP (v : H1Function U) :
        (∫ y in U, (v y - integralAverage U v) ^ 2) ≤
          P * R ^ 2 * ∫ y in U, vecNormSq (v.grad y) := by
      have h := centeredPoincare_sq_on_boundedConvexDomain hU
        (hasEuclideanDiameterLE_euclideanBall x hR) (by positivity) hne v
      have heq : ((2 : ℝ) ^ (n + 1) * (2 * R)) ^ 2 = P * R ^ 2 := by
        rw [← mul_assoc, mul_pow]
      rwa [heq] at h
    have h := bounded_sq_poincare_on_perforated_of_smooth hU.isOpen hUb
      (hasC1Boundary_euclideanBall x R) z r hr
      (fun i => (hsub' i).trans (hsub i)) (fun _ _ hij => (hdj hij).mono (hsub' _) (hsub' _))
      (by positivity : 0 ≤ P * R ^ 2) hP
      (hExt hU.isOpen hUb z r hr hsub hdj) u
    rwa [mul_right_comm P (R ^ 2) E] at h

/-- Neumann solvability on the separated perforated shell. The constant
multiplies the inner radius and the L² norm of the mean-zero source. -/
theorem exists_uniform_neumann_on_perforated_roundAnnulus (hd : 2 ≤ d)
    {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x R (Q * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ {f : Vec d → ℝ} (hf : MemL2On (perforated (roundAnnulus x R (Q * R)) z r) f),
      MeanZeroOn (perforated (roundAnnulus x R (Q * R)) z r) f →
      ∃ u : H1Function (perforated (roundAnnulus x R (Q * R)) z r),
        MeanZeroOn (perforated (roundAnnulus x R (Q * R)) z r) u ∧
        Neumann.IsWeakSolution u f 0 ∧
        Real.sqrt (∫ y in perforated (roundAnnulus x R (Q * R)) z r, vecNormSq (u.grad y)) ≤
          C * R * ‖hf.toLp f‖ := by
  obtain ⟨P, hP, hPoi⟩ := exists_uniform_poincare_sq_on_perforated_roundAnnulus hd hQ hq
  refine ⟨Real.sqrt P, Real.sqrt_nonneg _, fun {ι} _ x R hR z r hr hsub hdj f hf hf₀ => ?_⟩
  let W := perforated (roundAnnulus x R (Q * R)) z r
  have hRout : 0 < Q * R := mul_pos (zero_lt_one.trans hQ) hR
  have hfin : volume W < ⊤ :=
    (measure_mono (show W ⊆ roundAnnulus x R (Q * R) from sdiff_subset)).trans_lt
      (volume_roundAnnulus_lt_top x R hRout.le)
  have hWo := isOpen_perforated (isOpen_roundAnnulus x R (Q * R)) z r
  by_cases hne : W.Nonempty
  · have hsq : (Real.sqrt P * R) ^ 2 = P * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hP]
    have hp' (u : H1Function W) :
        (∫ y in W, (u y - integralAverage W u) ^ 2) ≤
          (Real.sqrt P * R) ^ 2 * ∫ y in W, vecNormSq (u.grad y) := by
      rw [hsq]
      exact hPoi x R hR z r hr hsub hdj u
    have hz : GradMemLpOn W 2 (0 : Vec d → Vec d) := fun _ => MemLp.zero
    obtain ⟨u, h₀, hu, hE⟩ := Neumann.exists_weakSolution_of_poincare
      (hWo.measure_pos _ hne) hfin (by positivity) hp' hf hf₀ hz
    refine ⟨u, h₀, hu, ?_⟩
    have heq : hz.toHilbertVectorLp = 0 := by
      apply Lp.ext
      filter_upwards [hz.coeFn_toHilbertVectorLp, Lp.coeFn_zero (HilbertVec d) 2 (volumeOn W)] with y hy hy'
      rw [hy, hy']
      rfl
    rwa [heq, norm_zero, add_zero] at hE
  · have he : perforated (roundAnnulus x R (Q * R)) z r = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, ?_, ⟨hf, fun _ => MemLp.zero, ?_⟩, ?_⟩
    · unfold MeanZeroOn
      rw [he, setIntegral_empty]
    · intro v
      simp only [he, setIntegral_empty, add_zero]
    · have hzero : (∫ y in W, vecNormSq ((0 : H1Function W).grad y)) = 0 := by
        change (∫ y in perforated (roundAnnulus x R (Q * R)) z r, _) = 0
        rw [he, setIntegral_empty]
      rw [hzero, Real.sqrt_zero]
      positivity


/-- The separated-hole shell has a radius-scaled mean-zero Poincaré estimate under
uniform collar separation from the radial faces and the other holes. -/
theorem exists_uniform_poincare_sq_on_perforated_energyShell (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x (1.65 * R) (1.77 * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      let W := perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r
      ∀ u : H1Function W, MeanZeroOn W u →
        (∫ y in W, (u y) ^ 2) ≤ C * R ^ 2 * ∫ y in W, vecNormSq (u.grad y) := by
  let Q : ℝ := 1.77 / 1.65
  have hQ : 1 < Q := by norm_num [Q]
  have hRadius (R : ℝ) : Q * (1.65 * R) = 1.77 * R := by
    rw [← mul_assoc]
    norm_num [Q]
  obtain ⟨C, hC, hP⟩ := exists_uniform_poincare_sq_on_perforated_roundAnnulus hd hQ hq
  refine ⟨C * (1.65 : ℝ)^2, by positivity, fun {ι} _ x R hR => ?_⟩
  have h := hP (ι := ι) x (1.65 * R) (by positivity)
  rw [hRadius, mul_pow, ← mul_assoc] at h
  intro z r hr hs hj
  dsimp only
  intro u hu
  simpa only [integralAverage_eq_zero_of_meanZeroOn hu, sub_zero] using h z r hr hs hj u

/-- The Neumann estimate on the specific shell in Section 12 of an earlier version, for
round holes whose uniformly enlarged closed balls lie disjointly inside it. -/
theorem exists_uniform_neumann_on_perforated_energyShell (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x (1.65 * R) (1.77 * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ {f : Vec d → ℝ}
        (hf : MemL2On (perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r) f),
      MeanZeroOn (perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r) f →
      ∃ u : H1Function (perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r),
        MeanZeroOn (perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r) u ∧
        Neumann.IsWeakSolution u f 0 ∧
        Real.sqrt (∫ y in perforated (roundAnnulus x (1.65 * R) (1.77 * R)) z r,
          vecNormSq (u.grad y)) ≤ C * R * ‖hf.toLp f‖ := by
  let Q : ℝ := 1.77 / 1.65
  have hQ : 1 < Q := by norm_num [Q]
  have hRadius (R : ℝ) : Q * (1.65 * R) = 1.77 * R := by
    rw [← mul_assoc]
    norm_num [Q]
  obtain ⟨C, hC, hN⟩ := exists_uniform_neumann_on_perforated_roundAnnulus hd hQ hq
  refine ⟨C * 1.65, by positivity, fun {ι} _ x R hR => ?_⟩
  have h := hN (ι := ι) x (1.65 * R) (by positivity)
  rw [hRadius, ← mul_assoc] at h
  exact h

end IsotropicDrift.Foundations.Poincare

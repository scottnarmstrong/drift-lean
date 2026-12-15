/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Strips.PoissonCollar
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.DirichletCore.BoundaryCutoff
import IsotropicDrift.Foundations.DirichletCore.BoundaryPoisson
import IsotropicDrift.Foundations.DirichletCore.Duality
import IsotropicDrift.Foundations.DirichletCore.ResidualPoisson
import IsotropicDrift.Foundations.DirichletCore.SignedPairing
import IsotropicDrift.Foundations.NewtonForms.CubePoissonForms
import IsotropicDrift.Foundations.NewtonForms.CubePoisson
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.Ch4.LipschitzProduct

/-!
# Poisson duality from signed current means

The paper, Section 15.
-/

public section

open Set Function MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

private theorem abs_add_sub_le_add (a b c d : ℝ) :
    |a + b + c - d| ≤ |a| + |b| + (|c| + |d|) := by
  rw [show a + b + c - d = (a + b) + (c - d) by ring]
  exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_sub ..))

/-- The duality step (Section 15) for the signed current means
and raw energy norms. The current equation is the zero-trace equation
supplied by the current gluing theorem. -/
theorem exists_poisson_comparison_norm_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R l σ : ℝ}, 0 < l → 3 * l ≤ R →
      1 / 2 ≤ σ → σ ≤ 2 →
      let U := cube z R
      let E := {x ∈ U | l < Metric.infDist x (frontier U)}
      ∀ {ι : Type} [Fintype ι] (zs : ι → Vec d),
      let Q := fun i => cube (zs i) l
      let A := ⋃ i, Q i
      Pairwise (Disjoint on Q) →
      (∀ i, ∀ x ∈ Q i, x ∈ U ∧ 2 * l ≤ Metric.infDist x (frontier U)) →
      ∀ {B : Set (Vec d)}, MeasurableSet B → B ⊆ U →
      (∀ᵐ x ∂volume.restrict (E \ A), x ∈ Strips.cubeBoundaryStrip z R (3 * l) ∪ B) →
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      ∀ {q : Vec d → Vec d}, MemVectorL2On U q →
      (∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x) →
      ∀ (Vflat w : H1Function U),
      (∀ t : H10Function U,
        σ * (∫ x in U, vecDot (w.grad x) (t.grad x)) = ∫ x in U, F x * t x) →
      (∃ t : H10Function U,
        t.toFun =ᵐ[volume.restrict U] (fun x => Vflat.toFun x - w.toFun x) ∧
        t.grad =ᵐ[volume.restrict U] (fun x => Vflat.grad x - w.grad x)) →
      let J := fun x => σ • Vflat.grad x - q x
      Real.sqrt (∫ x in U, (Vflat.toFun x - w.toFun x) ^ 2) ≤ C *
        (R * Real.sqrt (∑ i, l ^ d * vecNormSq (⨍ x in Q i, J x)) +
          (Real.sqrt (l * R) + (volume B).toReal ^ (1 / (d : ℝ))) *
            Real.sqrt (∫ x in E, vecNormSq (J x)) +
          Real.sqrt (l * R) *
            (Real.sqrt (∫ x in U, vecNormSq (Vflat.grad x)) +
              l * Real.sqrt (∫ x in U, F x ^ 2))) := by
  let : NeZero d := ⟨by omega⟩
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Cr, hCr, hr⟩ := exists_abs_poisson_remainder_pairing_le d hd
  obtain ⟨Cs, hCs, hs⟩ := exists_abs_poisson_boundary_terms_le d hd
  let Cd : ℝ := 2 * 2 ^ d * Real.sqrt d
  let C := 1 + Cd + Cr + Cs
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [hCd, hCr, hCs]
  refine ⟨C, hC, ?_⟩
  intro z R l σ hl hlR hσ hσ₂ U E ι _ zs Q A hdisj hQ B hB hBU hcover F hF q hq hqeq
    Vflat w hweq htrace J
  have hR : 0 < R := (mul_pos (by norm_num) hl).trans_le hlR
  have hσ₀ : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ
  have hU : IsOpen U := PoincareForms.isOpen_cube z R
  let h := fun x => Vflat.toFun x - w.toFun x
  have hh : MemLp h 2 (volume.restrict U) := Vflat.memL2.sub w.memL2
  obtain ⟨φ, hφ⟩ := NewtonForms.exists_cube_dirichlet_poisson z hR hσ₀ hh
  obtain ⟨H, hHw, hHm, hH, hG⟩ :=
    NewtonForms.exists_cube_dirichlet_poisson_endgame_bounds z hR hσ hh φ hφ
  let g (i : Fin d) : H1Function U :=
    ⟨fun x => φ.grad x i, fun x => H x i, φ.gradMemL2 i, hHm i, hHw i⟩
  obtain ⟨ξ, K, hE, hK, hKU, hξ, hξr, _, hξE, hξK, hgrad, hplateau⟩ :=
    exists_dirichlet_boundary_cutoff z (R := R) hl
  have hzero (x : Vec d) (hx : x ∈ U) (hn : x ∉ Strips.cubeBoundaryStrip z R (2 * l)) :
      ξ x = 1 ∧ classicalGradient ξ x = 0 :=
    hplateau x hx (le_of_not_gt fun h => hn ⟨hx, h⟩)
  have heq := poisson_cutoff_duality_identity hU hE inter_subset_left hK hKU
    (inv_nonneg.mpr hl.le) hξ hξr hξE hξK hF hq φ hφ hweq hqeq htrace
  have hQE (i : ι) : Q i ⊆ E := fun x hx =>
    ⟨(hQ i x hx).1, (show l < 2 * l by linarith only [hl]).trans_le (hQ i x hx).2⟩
  have hAE : A ⊆ E := iUnion_subset hQE
  have hA : MeasurableSet A := MeasurableSet.iUnion fun i =>
    (PoincareForms.isOpen_cube (zs i) l).measurableSet
  have hJ : MemVectorL2On U J := fun i => ((Vflat.gradMemL2 i).const_mul σ).sub (hq i)
  have hJE : MemVectorL2On E J := fun i => (hJ i).mono_measure
    (Measure.restrict_mono_set volume inter_subset_left)
  have hJO : MemVectorL2On (E \ A) J := fun i => (hJE i).mono_measure
    (Measure.restrict_mono_set volume sdiff_subset)
  let D := fun x => ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x
  let Drest := fun x => (1 - ξ x) • φ.grad x - φ.toFun x • classicalGradient ξ x
  have hD : MemVectorL2On E D := by
    let ψ := mulLip hU φ.toH1Function hξ (inv_nonneg.mpr hl.le)
      (M := 1) (fun x => (abs_of_nonneg (hξr x).1).trans_le (hξr x).2)
    exact fun i => (ψ.gradMemL2 i).mono_measure
      (Measure.restrict_mono_set volume inter_subset_left)
  have hsplit : (∫ x in E, vecDot (J x) (D x)) =
      (∫ x in A, vecDot (J x) (φ.grad x)) + ∫ x in E \ A, vecDot (J x) (D x) := by
    have hh := integral_inter_add_sdiff hA (integrableOn_vecDot_of_memVectorL2On hJE hD)
    rw [inter_eq_right.mpr hAE] at hh
    rw [← hh]
    congr 1
    apply setIntegral_congr_fun hA
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hr, hd⟩ := hplateau x (hQ i x hi).1 (hQ i x hi).2
    change vecDot (J x) (D x) = _
    rw [show D x = ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x from rfl, hr, hd,
      one_smul, smul_zero, add_zero]
  let N := Real.sqrt (∫ x in U, h x ^ 2)
  let L := Real.sqrt (l * R)
  let b := (volume B).toReal ^ (1 / (d : ℝ))
  let M := Real.sqrt (∑ i, l ^ d * vecNormSq (⨍ x in Q i, J x))
  let P := Real.sqrt (∫ x in E, vecNormSq (J x))
  let W := Real.sqrt (∫ x in U, vecNormSq (Vflat.grad x)) +
    l * Real.sqrt (∫ x in U, F x ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hW : 0 ≤ W := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hl.le (Real.sqrt_nonneg _))
  have hlL : l ≤ L := (Real.le_sqrt hl.le (mul_nonneg hl.le hR.le)).mpr
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith only [hlR, hl]) hl.le)
  have hret : |∫ x in A, vecDot (J x) (φ.grad x)| ≤ (R * M + Cd * L * P) * N := by
    have hh := abs_setIntegral_retained_pairing_le zs hl hdisj hQE inter_subset_left hJE g
    change _ ≤ M * Real.sqrt (∫ x in U, vecNormSq (φ.grad x)) +
      (2 : ℝ) ^ d * (Real.sqrt d * l) * P *
        Real.sqrt (∑ j : Fin d, ∫ x in U, vecNormSq (H x j)) at hh
    have heH (i : Fin d) : (∫ x in U, vecNormSq (H x i)) = ∑ j, ∫ x in U, H x i j ^ 2 := by
      simp only [vecNormSq_eq_sum_sq]
      exact integral_finsetSum _ (fun j _ => (hHm i j).integrable_sq)
    simp only [heH] at hh
    refine hh.trans ?_
    have hsec : (2 : ℝ) ^ d * (Real.sqrt d * l) * P * (2 * N) ≤ Cd * L * P * N := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlL hCd) hP) hN
      exact (show _ = Cd * l * P * N from by dsimp only [Cd]; ring).trans_le h
    calc
      _ ≤ M * (R * N) + (2 : ℝ) ^ d * (Real.sqrt d * l) * P * (2 * N) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hG hM)
        exact mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ M * (R * N) + Cd * L * P * N := add_le_add_right hsec _
      _ = _ := by ring
  have hrem : |∫ x in E \ A, vecDot (J x) (D x)| ≤ Cr * (L + b) * P * N := by
    have hsub : E \ A ⊆ U := sdiff_subset.trans inter_subset_left
    have hP' : Real.sqrt (∫ x in E \ A, vecNormSq (J x)) ≤ P :=
      Real.sqrt_le_sqrt (setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On hJE)
        (.of_forall fun _ => vecNormSq_nonneg _) (sdiff_subset (s := E) (t := A)).eventuallyLE)
    exact (hr z hl hlR hσ hsub hBU hB hcover hξ hξr hgrad (fun x hx hm =>
      (hzero x hx hm).2) hh φ hφ hJO).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP' (mul_nonneg hCr (add_nonneg hL hb))) hN)
  have hbd : |σ * ∫ x in U, vecDot (Vflat.grad x) (Drest x)| +
      |∫ x in U, (1 - ξ x) * F x * φ.toFun x| ≤ Cs * L * W * N :=
    hs z hl hlR hσ hσ₂ hξ hξr hgrad hzero hh φ hφ Vflat hF
  change (∫ x in U, h x * h x) =
    (∫ x in E, vecDot (J x) (D x)) + σ * (∫ x in U, vecDot (Vflat.grad x) (Drest x)) -
      ∫ x in U, (1 - ξ x) * F x * φ.toFun x at heq
  rw [hsplit] at heq
  simp only [← pow_two] at heq
  have habs : N ^ 2 ≤ C * (R * M + (L + b) * P + L * W) * N := by
    have heAbs : N ^ 2 = |∫ x in U, h x ^ 2| := by
      rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [heAbs, heq]
    refine (abs_add_sub_le_add ..).trans ((add_le_add (add_le_add hret hrem) hbd).trans ?_)
    have hLp : L * P ≤ (L + b) * P :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hP
    have hle₁ : 1 ≤ C := by dsimp only [C]; linarith only [hCd, hCr, hCs]
    have hle₂ : Cd + Cr ≤ C := by dsimp only [C]; linarith only [hCs]
    have hle₃ : Cs ≤ C := by dsimp only [C]; linarith only [hCd, hCr]
    have h₁ := mul_le_mul_of_nonneg_right hle₁ (mul_nonneg hR.le hM)
    have h₂ := mul_le_mul_of_nonneg_right hle₂ (mul_nonneg (add_nonneg hL hb) hP)
    have h₃ := mul_le_mul_of_nonneg_right hle₃ (mul_nonneg hL hW)
    have h₄ := mul_le_mul_of_nonneg_left hLp hCd
    have hsum : R * M + Cd * L * P + Cr * (L + b) * P + Cs * L * W ≤
        C * (R * M + (L + b) * P + L * W) := by
      linarith only [h₁, h₂, h₃, h₄]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hsum hN)
  change N ≤ C * (R * M + (L + b) * P + L * W)
  rcases hN.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact (mul_le_mul_iff_left₀ h).mp (by rwa [← pow_two])

end IsotropicDrift.Foundations.DirichletCore

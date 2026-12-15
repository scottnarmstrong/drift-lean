/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.StarPoincare
public import PDEFoundation.Sobolev.Inequalities.CubeShellPoincareGluing
public import PDEFoundation.Sobolev.Inequalities.CubeShellPoincareMean
public import PDEFoundation.Sobolev.H1.Smooth

/-!
# Poincaré on finite covers with open star-shapedness cores

The annular Poincaré proof in Section 7 of an earlier version combines the
cap estimates along a finite graph of overlaps.
-/

@[expose] public section

open MeasureTheory PDE Set Relation
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

private theorem exists_chain_constant {ι : Type*} {r : ι → ι → Prop}
    {i j : ι} (h : TransGen r i j)
    (E : ι → ι → ℝ) (hE : ∀ i j, r i j → 0 ≤ E i j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ι → ℝ) (G : ℝ),
      (∀ i j, r i j → (c i - c j) ^ 2 ≤ E i j * G) →
      (c i - c j) ^ 2 ≤ K * G := by
  induction h with
  | single hij => exact ⟨E _ _, hE _ _ hij, fun _ _ hlocal => hlocal _ _ hij⟩
  | @tail j k _ hjk ih =>
    obtain ⟨K, hK, hKbound⟩ := ih
    refine ⟨2 * (K + E j k), mul_nonneg (by norm_num) (add_nonneg hK (hE j k hjk)), ?_⟩
    intro c G hlocal
    calc
      _ ≤ 2 * (c i - c j) ^ 2 + 2 * (c j - c k) ^ 2 :=
        sq_sub_le_two_sq_sub_add_two_sq _ _ _
      _ ≤ 2 * (K * G) + 2 * (E j k * G) :=
        add_le_add (mul_le_mul_of_nonneg_left (hKbound c G hlocal) (by norm_num))
          (mul_le_mul_of_nonneg_left (hlocal j k hjk) (by norm_num))
      _ = _ := by ring

private theorem setIntegral_sq_sub_average_le_of_uniform_cover
    {d : ℕ} {ι : Type*} [Fintype ι] {U : Set (Vec d)} {V B : ι → Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty) (hUnion : (⋃ i, V i) = U)
    (hVo : ∀ i, IsOpen (V i)) (hBo : ∀ i, IsOpen (B i)) (hBn : ∀ i, (B i).Nonempty)
    (hBV : ∀ i, B i ⊆ V i)
    (hseg : ∀ i, ∀ x ∈ V i, ∀ y ∈ B i, ∀ t ∈ Icc (0 : ℝ) 1,
      segmentBlend x t y ∈ V i)
    {D M : ℝ} (hD : HasEuclideanDiameterLE U D) (hM : ∀ i, volume.real (V i) ≤ M)
    (A K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hAlocal : ∀ i, D ^ 2 * (2 : ℝ) ^ d * ((volume (V i)).toReal +
      (volume (B i)).toReal) / (volume (B i)).toReal ≤ A i)
    {r : ι → ι → Prop} {E : ι → ι → ℝ} {root : ι}
    (hover : ∀ i j, r i j → (V i ∩ V j).Nonempty)
    (hElocal : ∀ i j, r i j → 2 * (A i + A j) / volume.real (V i ∩ V j) ≤ E i j)
    (hKineq : ∀ i (c : ι → ℝ) (G : ℝ),
      (∀ i j, r i j → (c i - c j) ^ 2 ≤ E i j * G) →
      (c i - c root) ^ 2 ≤ K i * G)
    (u : Vec d → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
      (∑ i, (2 * A i + 2 * M * K i)) * ∫ x in U, vecNormSq (classicalGradient u x) := by
  classical
  have hVU (i : ι) : V i ⊆ U := hUnion ▸ subset_iUnion V i
  have hVb (i : ι) := hUb.subset (hVU i)
  have hUo : IsOpen U := hUnion ▸ isOpen_iUnion hVo
  have hUtop : volume U < ∞ := hUb.measure_lt_top
  have hBpos (i : ι) : 0 < volume (B i) := (hBo i).measure_pos volume (hBn i)
  let v := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hUo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩
      (hu.of_le (by simp) : ContDiff ℝ 1 u)
  let c (i : ι) := integralAverage (B i) u
  let g x := vecNormSq (classicalGradient u x)
  let G := ∫ x in U, g x
  have hg : IntegrableOn g U volume := integrableOn_vecNormSq_of_memVectorL2On v.gradMemL2
  have hInt (i : ι) (a : ℝ) : IntegrableOn (fun x => (u x - a) ^ 2) (V i) volume := by
    have hcont : Continuous (fun x => (u x - a) ^ 2) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact (hVb i).isCompact_closure).mono_set
      subset_closure
  have hlocal (i : ι) : (∫ x in V i, (u x - c i) ^ 2) ≤ A i * G := by
    refine (setIntegral_sq_sub_coreAverage_le (hVo i) (hVb i) (hBo i).measurableSet
      (hBV i) (hBpos i) (fun {_} hx {_} hy => hD (hVU i hx) (hVU i hy)) (hseg i) hu).trans ?_
    have hG0 : 0 ≤ G := integral_nonneg fun _ => vecNormSq_nonneg _
    refine (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hg (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
        (hVU i).eventuallyLE) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (hAlocal i) hG0
  have hPair (i j : ι) (hij : r i j) : (c i - c j) ^ 2 ≤ E i j * G := by
    have hOtop : volume (V i ∩ V j) ≠ ∞ := ((hVb i).subset inter_subset_left).measure_lt_top.ne
    have hO := (hVo i).inter (hVo j)
    have hOr : 0 < volume.real (V i ∩ V j) :=
      ENNReal.toReal_pos (hO.measure_pos volume (hover i j hij)).ne' hOtop
    have hcomp := overlap_center_distance_sq_bound (hInt i (c i)) (hInt j (c j))
      hO.measurableSet hOtop
    have hG0 : 0 ≤ G := integral_nonneg fun _ => vecNormSq_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hElocal i j hij) hG0)
    change (c i - c j) ^ 2 ≤ (2 * (A i + A j) / volume.real (V i ∩ V j)) * G
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hOr).2
    rw [mul_comm ((c i - c j) ^ 2)]
    calc
      _ ≤ _ := hcomp
      _ ≤ 2 * (A i * G + A j * G) :=
        mul_le_mul_of_nonneg_left (add_le_add (hlocal i) (hlocal j)) (by norm_num)
      _ = _ := by ring
  have hG : 0 ≤ G := integral_nonneg fun _ => vecNormSq_nonneg _
  have hEach (i : ι) : (∫ x in V i, (u x - c root) ^ 2) ≤
      (2 * A i + 2 * M * K i) * G := by
    calc
      _ ≤ 2 * (∫ x in V i, (u x - c i) ^ 2) +
          2 * volume.real (V i) * (c i - c root) ^ 2 :=
        setIntegral_sq_sub_le_change_center (hInt i (c i)) (hInt i (c root))
          (hVb i).measure_lt_top.ne
      _ ≤ 2 * (A i * G) + 2 * volume.real (V i) * (K i * G) :=
        add_le_add (mul_le_mul_of_nonneg_left (hlocal i) (by norm_num))
          (mul_le_mul_of_nonneg_left (hKineq i c G hPair) (by positivity))
      _ ≤ 2 * (A i * G) + 2 * M * (K i * G) := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM i) (by norm_num)) (mul_nonneg (hK i) hG)
      _ = _ := by ring
  calc
    _ ≤ ∫ x in U, (u x - c root) ^ 2 :=
      setIntegral_sq_sub_integralAverage_le v.memL2 (hUo.measure_pos volume hUn) hUtop _
    _ ≤ ∑ i, ∫ x in V i, (u x - c root) ^ 2 := by
      refine setIntegral_le_sum_of_finset_cover Finset.univ ?_
        (fun i _ => hInt i (c root)) (fun x => sq_nonneg _)
      rw [← hUnion]
      simp
    _ ≤ ∑ i, (2 * A i + 2 * M * K i) * G :=
      Finset.sum_le_sum fun i _ => hEach i
    _ = _ := (Finset.sum_mul ..).symm


/-- Finite star covers with fixed open cores and overlap witnesses admit a common
L² Poincaré constant. The patch shapes may vary inside a fixed bounded set. -/
theorem exists_smooth_poincare_of_uniform_finite_star_covers
    {d : ℕ} {ι α : Type*} [Fintype ι] {L : Set (Vec d)} (hL : Bornology.IsBounded L)
    {D : ℝ} (hD : HasEuclideanDiameterLE L D) (B : ι → Set (Vec d))
    (hBo : ∀ i, IsOpen (B i)) (hBn : ∀ i, (B i).Nonempty) (root : ι)
    {r : ι → ι → Prop} (hPath : ∀ i, TransGen r i root)
    (O : ι → ι → Set (Vec d)) (hOo : ∀ i j, r i j → IsOpen (O i j))
    (hOn : ∀ i j, r i j → (O i j).Nonempty)
    (U : α → Set (Vec d)) (V : α → ι → Set (Vec d))
    (hUL : ∀ a, U a ⊆ L) (hUnion : ∀ a, (⋃ i, V a i) = U a)
    (hVo : ∀ a i, IsOpen (V a i)) (hBV : ∀ a i, B i ⊆ V a i)
    (hOV : ∀ a i j, r i j → O i j ⊆ V a i ∩ V a j)
    (hseg : ∀ a i, ∀ x ∈ V a i, ∀ y ∈ B i, ∀ t ∈ Icc (0 : ℝ) 1,
      segmentBlend x t y ∈ V a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a (u : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      ∫ x in U a, (u x - integralAverage (U a) u) ^ 2 ≤
        C * ∫ x in U a, vecNormSq (classicalGradient u x) := by
  classical
  let M := volume.real L
  let A (i : ι) := D ^ 2 * (2 : ℝ) ^ d * (M + (volume (B i)).toReal) /
    (volume (B i)).toReal
  let E (i j : ι) := 2 * (A i + A j) / volume.real (O i j)
  have hA (i : ι) : 0 ≤ A i := by dsimp only [A, M, measureReal_def]; positivity
  have hE (i j : ι) (_ : r i j) : 0 ≤ E i j :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg (hA i) (hA j))) measureReal_nonneg
  choose K hK hKineq using fun i => exists_chain_constant (hPath i) E hE
  refine ⟨∑ i, (2 * A i + 2 * M * K i), ?_, fun a u hu => ?_⟩
  · exact Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (by norm_num) (hA i)) (mul_nonneg (by positivity) (hK i))
  have hVU (i : ι) : V a i ⊆ U a := hUnion a ▸ subset_iUnion (V a) i
  have hVL (i : ι) : V a i ⊆ L := (hVU i).trans (hUL a)
  have hM (i : ι) : volume.real (V a i) ≤ M :=
    measureReal_mono (hVL i) hL.measure_lt_top.ne
  have hAlocal (i : ι) :
      D ^ 2 * (2 : ℝ) ^ d * ((volume (V a i)).toReal + (volume (B i)).toReal) /
        (volume (B i)).toReal ≤ A i := by
    dsimp only [A]
    gcongr
    exact hM i
  have hElocal (i j : ι) (hij : r i j) :
      2 * (A i + A j) / volume.real (V a i ∩ V a j) ≤ E i j := by
    have htop : volume (V a i ∩ V a j) < ∞ :=
      (hL.subset (inter_subset_left.trans (hVL i))).measure_lt_top
    have hpos : 0 < volume.real (O i j) := ENNReal.toReal_pos
      ((hOo i j hij).measure_pos volume (hOn i j hij)).ne'
      ((lt_of_le_of_lt (measure_mono (hOV a i j hij)) htop).ne)
    exact div_le_div_of_nonneg_left (by positivity) hpos
      (measureReal_mono (hOV a i j hij) htop.ne)
  exact setIntegral_sq_sub_average_le_of_uniform_cover (hL.subset (hUL a))
    ((hBn root).mono ((hBV a root).trans (hVU root)))
    (hUnion a) (hVo a) hBo hBn (hBV a) (hseg a)
    (fun {_} hx {_} hy => hD (hUL a hx) (hUL a hy)) hM A K hK hAlocal
    (fun i j hij => (hOn i j hij).mono (hOV a i j hij)) hElocal hKineq u hu

/-- The bounded connected domain has a smooth L² Poincaré inequality if it
is covered by finitely many open pieces, each with an open star-shapedness core. -/
theorem exists_smooth_poincare_of_finite_star_cover
    {d N : ℕ} {U : Set (Vec d)} {V B : Fin N → Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hUn : U.Nonempty) (hUc : IsPreconnected U)
    (hUnion : (⋃ i, V i) = U) (hVo : ∀ i, IsOpen (V i))
    (hBo : ∀ i, IsOpen (B i)) (hBn : ∀ i, (B i).Nonempty)
    (hBV : ∀ i, B i ⊆ V i)
    (hseg : ∀ i, ∀ x ∈ V i, ∀ y ∈ B i, ∀ t ∈ Icc (0 : ℝ) 1,
      segmentBlend x t y ∈ V i)
    {D : ℝ} (hD : HasEuclideanDiameterLE U D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
      ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
        C * ∫ x in U, vecNormSq (classicalGradient u x) := by
  obtain ⟨x, hx⟩ := hUn
  have hx' : x ∈ ⋃ i, V i := hUnion.symm ▸ hx
  obtain ⟨root, _⟩ := mem_iUnion.mp hx'
  let r (i j : Fin N) := (V i ∩ V j).Nonempty
  have hUc' : IsPreconnected (⋃ i, V i) := hUnion.symm ▸ hUc
  have hPath (i : Fin N) : TransGen r i root :=
    hUc'.transGen_of_iUnion hVo i root ((hBn i).mono (hBV i)) ((hBn root).mono (hBV root))
  obtain ⟨C, hC, h⟩ := exists_smooth_poincare_of_uniform_finite_star_covers (α := Unit)
    hUb hD B hBo hBn root hPath (fun i j => V i ∩ V j)
    (fun i j _ => (hVo i).inter (hVo j)) (fun _ _ hij => hij)
    (fun _ => U) (fun _ => V) (fun _ => Subset.rfl) (fun _ => hUnion)
    (fun _ => hVo) (fun _ => hBV) (fun _ _ _ _ => Subset.rfl) (fun _ => hseg)
  exact ⟨C, hC, h ()⟩

end IsotropicDrift.Foundations.Neumann

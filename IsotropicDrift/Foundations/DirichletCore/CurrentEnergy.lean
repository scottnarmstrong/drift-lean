/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.DirichletCore.Current
import IsotropicDrift.Foundations.DirichletCore.LocalCurrentBound
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentLocalization
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# Summing the constitutive current estimates

The paper, Section 11 and
Section 15.
-/

public section

open Set Filter MeasureTheory PDE Function
open scoped ENNReal
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
variable {U : Set (Vec d)}

private theorem cRad_bound : (7 : ℝ) ≤ cRad d := by
  unfold cRad
  have h : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
  linarith only [h]

private theorem small_ball_subset_fill (hH : IsAdmissibleHierarchy p.S N H)
    {β : Label d} (hβ : β ∈ H) {x : Vec d} (hx : x ∈ eBall β.center (1.60 * β.radius)) :
    x ∈ eBall β.center (10 * (cRad d * β.radius)) := by
  have hr := (hH.1.1 β hβ).1.le
  have hR : (1.60 : ℝ) ≤ 10 * cRad d := by linarith only [cRad_bound (d := d)]
  exact (show vecEuclideanNorm (x - β.center) < _ from hx).trans_le
    ((mul_le_mul_of_nonneg_right hR hr).trans_eq (by ring))

private theorem small_ball_subset_flatK (hH : IsAdmissibleHierarchy p.S N H)
    {x y : Vec d}
    (hy : y ∈ connectedComponentIn (fillBalls H 10) x) (hyB : y ∈ ballUnion 1.60 H) :
    y ∈ flatK (sampLabel '' labelsInside H 10 (connectedComponentIn (fillBalls H 10) x))
      (sampCutoff H) := by
  obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hyB
  have hball := ball_subset_component (by norm_num) hH hβ (small_ball_subset_fill hH hβ hyβ)
  rw [← connectedComponentIn_eq hy] at hball
  refine mem_iUnion₂.mpr ⟨sampLabel β, mem_image_of_mem _ ⟨hβ, hball⟩, ?_⟩
  have hR : (1.60 : ℝ) ≤ cRad d / 4 := by linarith only [cRad_bound (d := d)]
  have hyR : y ∈ eBall β.center (cRad d * β.radius / 4) :=
    (show vecEuclideanNorm (y - β.center) < _ from hyβ).trans_le
      ((mul_le_mul_of_nonneg_right hR (hH.1.1 β hβ).1.le).trans_eq (by ring))
  exact sampCutoff_eq_one_of_mem_plateau H (expanded_radius_pos hH hβ) hyR

private theorem current_sq_arithmetic {k r X A B : ℝ} (hX : 0 ≤ X)
    (h : X ≤ k * (3 * A + r * B)) :
    X ^ 2 ≤ (5 * k) ^ 2 * (A ^ 2 + r ^ 2 * B ^ 2) := by
  have h₁ := pow_le_pow_left₀ hX h 2
  have h₂ : (3 * A + r * B) ^ 2 ≤ 18 * (A ^ 2 + (r * B) ^ 2) := by
    nlinarith only [sq_nonneg (3 * A - r * B), sq_nonneg (r * B)]
  calc
    _ ≤ (k * (3 * A + r * B)) ^ 2 := h₁
    _ ≤ k ^ 2 * (18 * (A ^ 2 + (r * B) ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow r B, show (5 * k) ^ 2 = 25 * k ^ 2 by ring]
      nlinarith only [mul_nonneg (sq_nonneg k) (add_nonneg (sq_nonneg A) (sq_nonneg (r * B)))]

private theorem sq_current_bound {C : Set (Vec d)} {Q : Vec d → Vec d} {F a : Vec d → ℝ}
    (hQ : MemVectorL2On C Q) (ha : MemLp a 2 (volume.restrict C))
    (hF : MemLp F 2 (volume.restrict C)) {k r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r)
    (hb : vecLpNorm 2 C Q ≤ ENNReal.ofReal k *
      (3 * eLpNorm a 2 (volume.restrict C) + ENNReal.ofReal r * eLpNorm F 2 (volume.restrict C))) :
    (∫ x in C, vecNormSq (Q x)) ≤
      (5 * k) ^ 2 * (∫ x in C, a x ^ 2 + r ^ 2 * F x ^ 2) := by
  have hfin : ENNReal.ofReal k *
       (3 * eLpNorm a 2 (volume.restrict C) + ENNReal.ofReal r * eLpNorm F 2 (volume.restrict C)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ha.eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top⟩)
  have hb' := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hk),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) ha.eLpNorm_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hr] at hb'
  have hb'' := current_sq_arithmetic ENNReal.toReal_nonneg hb'
  have hQeq : (vecLpNorm 2 C Q).toReal = Real.sqrt (∫ x in C, vecNormSq (Q x)) :=
    euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq hQ
  rw [hQeq, Real.sq_sqrt (integral_nonneg fun _ => vecNormSq_nonneg _),
    toReal_eLpNorm_two_sq_eq_integral_sq ha, toReal_eLpNorm_two_sq_eq_integral_sq hF,
    ← integral_const_mul, ← integral_add ha.integrable_sq (hF.integrable_sq.const_mul _)] at hb''
  exact hb''

/-- The squared current estimate over a region that contains every whole
component of H(10) it meets, with those components interior to U. The input
a is the weighted gradient magnitude and r bounds the sampling radii. -/
theorem setIntegral_constitutiveQhat_sq_le (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {E : Set (Vec d)} (hE : MeasurableSet E)
    (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 10 →
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
        connectedComponentIn (fillBalls H 10) x ⊆ E)
    {κ : KitConstants d} {kit : Kit d} (hflat : FlatSpec κ kit.currentRep)
    {q : Vec d → Vec d} {F a : Vec d → ℝ} (hq : MemVectorL2On U q)
    (hF : MemLp F 2 (volume.restrict U)) (ha : MemLp a 2 (volume.restrict U))
    (heq : ∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x)
    (hOff : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), vecEuclideanNorm (q x) ≤ 3 * |a x|)
    (hsamp : ∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      let C := connectedComponentIn (fillBalls H 10) x
      FlatHyp C (sampLabel '' labelsInside H 10 C) (sampCutoff H))
    {r : ℝ} (hr : 0 ≤ r)
    (hRad : ∀ β ∈ H, (eBall β.center (10 * (cRad d * β.radius)) ∩ E).Nonempty →
      (sampLabel β).radius ≤ r) :
    let Q := constitutiveQhat kit H U q F
    (∫ x in E, vecNormSq (Q x)) ≤
      (5 * κ.C) ^ 2 * (∫ x in E, a x ^ 2 + r ^ 2 * F x ^ 2) := by
  classical
  intro Q
  let η : Vec d → ℝ := fun x => a x ^ 2 + r ^ 2 * F x ^ 2
  let Cst : ℝ := (5 * κ.C) ^ 2
  let Cs : Set (Set (Vec d)) :=
    {C | ∃ x ∈ fillBalls H 10 ∩ E, C = connectedComponentIn (fillBalls H 10) x}
  have hFinit := finite_components_meeting (by norm_num : 0 < (10 : ℝ)) le_rfl hH (hUb.subset hEU)
  let : Fintype Cs := hFinit.fintype
  let A := ⋃ i : Cs, i.val
  have hDo (i : Cs) : IsOpen i.val := by
    obtain ⟨x, _, h⟩ := i.property
    rw [h]
    exact (isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _).connectedComponentIn
  have hAE : A ⊆ E := iUnion_subset fun i => by
    obtain ⟨x, hx, h⟩ := i.property
    rw [h]
    exact (hSat x hx.2 hx.1).2
  have hDdisj : Pairwise (Disjoint on fun i : Cs => i.val) := by
    intro i j hne
    obtain ⟨x, _, hi⟩ := i.property
    obtain ⟨y, _, hj⟩ := j.property
    apply disjoint_left.mpr
    intro z hz hz'
    change z ∈ i.val at hz
    change z ∈ j.val at hz'
    apply hne
    exact Subtype.ext (hi.trans ((connectedComponentIn_eq (hi ▸ hz)).trans
      ((connectedComponentIn_eq (hj ▸ hz')).symm.trans hj.symm)))
  have hAmeas := (isOpen_iUnion hDo).measurableSet
  have hη : IntegrableOn η U := ha.integrable_sq.add (hF.integrable_sq.const_mul _)
  have hQ := (constitutiveQhat_weak_equation hH hU hUb hflat hq hF heq hsamp).1
  have hQI : IntegrableOn (fun x => vecNormSq (Q x)) U :=
    integrableOn_vecNormSq_of_memVectorL2On hQ
  have hi (i : Cs) : (∫ x in i.val, vecNormSq (Q x)) ≤ Cst * ∫ x in i.val, η x := by
    obtain ⟨x, hx, h⟩ := i.property
    rw [h]
    let C := connectedComponentIn (fillBalls H 10) x
    let Ls := sampLabel '' labelsInside H 10 C
    let Qc := kit.currentRep C Ls (sampCutoff H) q F
    have hC := hSat x hx.2 hx.1
    have hCU : C ⊆ U := hC.2.trans hEU
    have hm := Measure.restrict_mono_set volume hCU
    have hs : FlatHyp C Ls (sampCutoff H) := hsamp x hx.1 hC.1
    have hQc := constitutiveQhat_eqOn_component kit hC.1 q F
    have hL2 : MemVectorL2On C Qc :=
      fun j => ((hQ j).mono_measure hm).ae_eq
        ((ae_restrict_mem hs.1.measurableSet).mono fun y hy => congrFun (hQc hy) j)
    have hO : C \ flatK Ls (sampCutoff H) ⊆ U \ ballUnion 1.60 H :=
      fun y hy => ⟨hCU hy.1, fun hyB => hy.2 (small_ball_subset_flatK hH hy.1 hyB)⟩
    have hr' : ∀ β ∈ Ls, β.radius ≤ r := by
      rintro _ ⟨β, hβ, rfl⟩
      have hc : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
        change vecEuclideanNorm (β.center - β.center) < _
        rw [sub_self, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
        exact mul_pos (by norm_num) (expanded_radius_pos hH hβ.1)
      exact hRad β hβ.1 ⟨β.center, hc, hC.2 (hβ.2 hc)⟩
    rw [setIntegral_congr_fun hs.1.measurableSet (fun y hy => congrArg vecNormSq (hQc hy))]
    exact sq_current_bound hL2 (ha.mono_measure hm) (hF.mono_measure hm) κ.one_le_C hr
      (vecLpNorm_currentRep_le hs hflat (fun j => (hq j).mono_measure hm) (hF.mono_measure hm)
        (current_equation_restrict hU hs.1 hCU heq)
        (ae_mono (Measure.restrict_mono_set volume hO) hOff) hr hr')
  have hOutside : E \ A ⊆ U \ ballUnion 1.60 H := by
    intro x hx
    refine ⟨hEU hx.1, ?_⟩
    intro hb
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp hb
    have hH' : x ∈ fillBalls H 10 := mem_iUnion₂.mpr ⟨β, hβ, small_ball_subset_fill hH hβ hb⟩
    let i : Cs := ⟨connectedComponentIn (fillBalls H 10) x, ⟨x, ⟨hH', hx.1⟩, rfl⟩⟩
    exact hx.2 (mem_iUnion.mpr ⟨i, mem_connectedComponentIn hH'⟩)
  have hQout : EqOn Q q (E \ A) := by
    intro x hx
    apply constitutiveQhat_eq_of_not_interior _ (q := q) (f := F)
    intro hc
    let i : Cs := ⟨connectedComponentIn (fillBalls H 10) x, ⟨x, ⟨hc.1, hx.1⟩, rfl⟩⟩
    exact hx.2 (mem_iUnion.mpr ⟨i, mem_connectedComponentIn hc.1⟩)
  have ho : (∫ x in E \ A, vecNormSq (Q x)) ≤ Cst * ∫ x in E \ A, η x := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hQI.mono_set (sdiff_subset.trans hEU))
      ((hη.mono_set (sdiff_subset.trans hEU)).const_mul _)
    filter_upwards [ae_restrict_mem (hE.diff hAmeas),
      ae_mono (Measure.restrict_mono_set volume hOutside) hOff] with x hx hb
    rw [hQout hx, ← vecEuclideanNorm_sq]
    have hB := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hb 2
    have hk : 3 ≤ 5 * κ.C := by linarith only [κ.one_le_C]
    calc
      _ ≤ (3 * |a x|) ^ 2 := hB
      _ ≤ (5 * κ.C * |a x|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) _
      _ = Cst * a x ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  have hMain : (∫ x in A, vecNormSq (Q x)) ≤ Cst * ∫ x in A, η x := by
    have hSplit (f : Vec d → ℝ) (hf : IntegrableOn f U) :
        (∫ x in A, f x) = ∑ i : Cs, ∫ x in i.val, f x :=
      integral_iUnion_fintype (fun i => (hDo i).measurableSet) hDdisj
        (fun i => hf.mono_set ((subset_iUnion (fun i : Cs => i.val) i).trans (hAE.trans hEU)))
    rw [hSplit _ hQI, hSplit _ hη, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hi i
  have hsplit (f : Vec d → ℝ) (hf : IntegrableOn f U) :
      (∫ x in E, f x) = (∫ x in A, f x) + ∫ x in E \ A, f x := by
    have h := integral_inter_add_sdiff hAmeas (hf.mono_set hEU)
    rwa [inter_eq_right.mpr hAE, eq_comm] at h
  change (∫ x in E, vecNormSq (Q x)) ≤ Cst * ∫ x in E, η x
  rw [hsplit _ hQI, hsplit _ hη, mul_add]
  exact add_le_add hMain ho

/-- The interior-current norm at Section 15. Applying the estimate
to the union of the inner cube and the whole components it meets keeps the
sampling corrections within the test region of Section 11. -/
theorem sqrt_constitutiveQhat_le_of_depth [Nonempty (Fin d)] (hH : IsAdmissibleHierarchy p.S N H)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 100)
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    (z : Vec d) (R l : ℝ)
    (hl : 21 * uStar H (cube z R) ≤ l)
    (κ : KitConstants d) (kit : Kit d) (hflat : FlatSpec κ kit.currentRep)
    (q : Vec d → Vec d) (F a : Vec d → ℝ) :
    let U := cube z R
    let Uₗ := {x ∈ U | l < Metric.infDist x (frontier U)}
    MemVectorL2On U q → MemLp F 2 (volume.restrict U) → MemLp a 2 (volume.restrict U) →
    (∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x) →
    (∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), vecEuclideanNorm (q x) ≤ 3 * |a x|) →
    (∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      let C := connectedComponentIn (fillBalls H 10) x
      FlatHyp C (sampLabel '' labelsInside H 10 C) (sampCutoff H)) →
    Real.sqrt (∫ x in Uₗ, vecNormSq (constitutiveQhat kit H U q F x)) ≤
      5 * κ.C * (Real.sqrt (∫ x in U, a x ^ 2) +
        uStar H U * Real.sqrt (∫ x in U, F x ^ 2)) := by
  intro U Uₗ hq hF ha heq hOff hsamp
  let r := uStar H U
  have hr := uStar_nonneg hH (U := U)
  have hU := PoincareForms.isOpen_cube z R
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded
  have hUn : U ≠ univ := by
    intro he
    let i : Fin d := Classical.choice inferInstance
    have hy : (fun j => z j + R / 2) ∈ U := he.symm ▸ mem_univ _
    exact lt_irrefl _ (hy i (mem_univ i)).2
  let E := Uₗ ∪ ⋃ x ∈ fillBalls H 10 ∩ Uₗ, connectedComponentIn (fillBalls H 10) x
  have hOpen : IsOpen (fillBalls H 10) :=
    isOpen_biUnion fun β (_ : β ∈ H) => isOpen_eBall β.center _
  have hE : IsOpen E :=
    (hU.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier U)))).union
      (isOpen_biUnion fun _ _ => hOpen.connectedComponentIn)
  have hClosure (x : Vec d) (hx : x ∈ fillBalls H 10 ∩ Uₗ) :
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U := by
    apply (interior_component_ten hH hg hg' hgap hx.1 ?_).1
    apply closedBall_subset_of_lt_dist_frontier hx.2.1 hUn
    exact fun b hb => (hl.trans_lt hx.2.2).trans_le (Metric.infDist_le_dist_of_mem hb)
  have hEU : E ⊆ U := by
    rintro x (hx | hx)
    · exact hx.1
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      exact hClosure y hy (subset_closure hxy)
  have hSat (x : Vec d) (hx : x ∈ E) (hx' : x ∈ fillBalls H 10) :
      closure (connectedComponentIn (fillBalls H 10) x) ⊆ U ∧
        connectedComponentIn (fillBalls H 10) x ⊆ E := by
    have hm : ∃ y ∈ fillBalls H 10 ∩ Uₗ,
        connectedComponentIn (fillBalls H 10) x = connectedComponentIn (fillBalls H 10) y := by
      rcases hx with hx | hx
      · exact ⟨x, ⟨hx', hx⟩, rfl⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
        exact ⟨y, hy, (connectedComponentIn_eq hxy).symm⟩
    obtain ⟨y, hy, hEq⟩ := hm
    rw [hEq]
    exact ⟨hClosure y hy, fun u hu => Or.inr (mem_iUnion₂.mpr ⟨y, hy, hu⟩)⟩
  have hRadius (β : Label d) (hβ : β ∈ H)
      (hβE : (eBall β.center (10 * (cRad d * β.radius)) ∩ E).Nonempty) :
      (sampLabel β).radius ≤ r := by
    obtain ⟨y, hyB, hyE⟩ := hβE
    have hR := expanded_radius_le_uStar hH hβ ⟨y, hyB, hEU hyE⟩
    exact (mul_le_of_le_one_left (expanded_radius_pos hH hβ).le (by norm_num)).trans hR
  have hsq := setIntegral_constitutiveQhat_sq_le hH hU hUb hE.measurableSet hEU hSat
    hflat hq hF ha heq hOff hsamp hr hRadius
  have hQ := (constitutiveQhat_weak_equation hH hU hUb hflat hq hF heq hsamp).1
  have hpart := setIntegral_mono_set
    ((integrableOn_vecNormSq_of_memVectorL2On hQ).mono_set hEU)
    (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
    (show Uₗ ⊆ E from subset_union_left).eventuallyLE
  have hInt : IntegrableOn (fun x => a x ^ 2 + r ^ 2 * F x ^ 2) U :=
    ha.integrable_sq.add (hF.integrable_sq.const_mul _)
  have hPart' := setIntegral_mono_set hInt (Filter.Eventually.of_forall fun x =>
    add_nonneg (sq_nonneg (a x)) (mul_nonneg (sq_nonneg r) (sq_nonneg (F x)))) hEU.eventuallyLE
  have hle := hpart.trans (hsq.trans (mul_le_mul_of_nonneg_left hPart' (sq_nonneg _)))
  have hVa : 0 ≤ ∫ x in U, a x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hVF : 0 ≤ ∫ x in U, F x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hk : 0 ≤ 5 * κ.C := mul_nonneg (by norm_num) (zero_le_one.trans κ.one_le_C)
  refine (Real.sqrt_le_sqrt hle).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk,
    integral_add ha.integrable_sq (hF.integrable_sq.const_mul _), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  let X := Real.sqrt (∫ x in U, a x ^ 2)
  let Y := r * Real.sqrt (∫ x in U, F x ^ 2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := mul_nonneg hr (Real.sqrt_nonneg _)
  have hXsq : X ^ 2 = ∫ x in U, a x ^ 2 := Real.sq_sqrt hVa
  have hYsq : Y ^ 2 = r ^ 2 * ∫ x in U, F x ^ 2 := by
    dsimp only [Y]
    rw [mul_pow, Real.sq_sqrt hVF]
  change Real.sqrt ((∫ x in U, a x ^ 2) + r ^ 2 * (∫ x in U, F x ^ 2)) ≤ X + Y
  rw [← hXsq, ← hYsq]
  exact (Real.sqrt_le_left (add_nonneg hX hY)).mpr (by nlinarith only [mul_nonneg hX hY])

end IsotropicDrift.Foundations.DirichletCore

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutComponentGrad
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.FaceEnergy
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Ambient.MatrixPerturbation
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# Local energy estimate for the filled scalar gradient

For a region containing the cut components it meets, the gradient of the
filled solution is controlled by the solution energy and the (L²)
norm of the free-fill gradient on the same region
(Section 11).
-/

public section

open MeasureTheory Filter Set Function PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem vecLpNorm_sq_of_memL2 {S : Set (Vec d)} {q : Vec d → Vec d}
    (hq : MemVectorL2On S q) :
    (vecLpNorm 2 S q).toReal ^ 2 = ∫ x in S, vecNormSq (q x) := by
  rw [vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq hq.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq]

private theorem square_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq.mpr (by simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)] using h)

private theorem integrated_component_bound {A B D e g L : ℝ}
    (hA : A ≤ 2 * (g + D)) (hg : g ≤ e) (hB : D ≤ L ^ 2 * B)
    (hB' : B ≤ 4 * e) (hL : 1 ≤ L ^ 2) (he : 0 ≤ e) :
    A ≤ 10 * L ^ 2 * e := by
  have hle : e ≤ L ^ 2 * e := by
    exact le_mul_of_one_le_left he hL
  have hD : D ≤ L ^ 2 * (4 * e) := hB.trans (mul_le_mul_of_nonneg_left hB' (sq_nonneg _))
  linarith only [hA, hg, hle, hD]

private theorem sum_over_cut_pieces {E : Set (Vec d)} (hU : IsOpen U)
    (hH : IsAdmissibleHierarchy p.S N H) (hEb : Bornology.IsBounded E)
    (hEU : E ⊆ U) (f g : Vec d → ℝ)
    (hf : IntegrableOn f E) (hg : IntegrableOn g E) {K : ℝ}
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 3.6 →
      U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ E)
    (hCut : ∀ x ∈ E ∩ fillBalls H 3.6,
      let D := U ∩ connectedComponentIn (fillBalls H 3.6) x
      ∫ y in D, f y ≤ K * ∫ y in D, g y)
    (hOut : ∫ y in E \ fillBalls H 3.6, f y ≤ K * ∫ y in E \ fillBalls H 3.6, g y) :
    ∫ y in E, f y ≤ K * ∫ y in E, g y := by
  classical
  let Cs : Set (Set (Vec d)) := {C | ∃ x ∈ fillBalls H 3.6 ∩ E, C = connectedComponentIn (fillBalls H 3.6) x}
  have hfin : Cs.Finite := finite_components_meeting (by norm_num) (by norm_num) hH hEb
  let : Fintype Cs := hfin.fintype
  let A (i : Cs) := U ∩ i.val
  have hA (i : Cs) : IsOpen (A i) := by
    obtain ⟨x, _, h⟩ := i.property
    change IsOpen (U ∩ i.val)
    rw [h]
    exact hU.inter ((isOpen_biUnion fun β (_ : β ∈ H) =>
      isOpen_eBall β.center (3.6 * (cRad d * β.radius))).connectedComponentIn)
  have hAE (i : Cs) : A i ⊆ E := by
    obtain ⟨x, hx, h⟩ := i.property
    change U ∩ i.val ⊆ E
    rw [h]
    exact hSat x hx.2 hx.1
  have hAB : (⋃ i, A i) = E ∩ fillBalls H 3.6 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, _, he⟩ := i.property
      have hi' : x ∈ i.val := hi.2
      exact ⟨hAE i hi, connectedComponentIn_subset _ _ (he ▸ hi')⟩
    · rintro x ⟨hxE, hxH⟩
      exact mem_iUnion.mpr ⟨⟨_, x, ⟨hxH, hxE⟩, rfl⟩, hEU hxE, mem_connectedComponentIn hxH⟩
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hne
    obtain ⟨x, _, hx⟩ := i.property
    obtain ⟨y, _, hy⟩ := j.property
    refine disjoint_left.mpr fun z hzi hzj => hne (Subtype.ext ?_)
    have hi : z ∈ i.val := hzi.2
    have hj : z ∈ j.val := hzj.2
    exact hx.trans ((connectedComponentIn_eq (hx ▸ hi)).trans
      ((connectedComponentIn_eq (hy ▸ hj)).symm.trans hy.symm))
  have hp : E ∩ (⋃ i, A i) = ⋃ i, A i := inter_eq_right.mpr (iUnion_subset hAE)
  have hp' : E \ (⋃ i, A i) = E \ fillBalls H 3.6 := by
    rw [hAB, inter_comm]
    exact sdiff_inter_self_eq_sdiff
  rw [← integral_inter_add_sdiff (isOpen_iUnion hA).measurableSet hf,
    ← integral_inter_add_sdiff (isOpen_iUnion hA).measurableSet hg, hp, hp',
    integral_iUnion_fintype (fun i => (hA i).measurableSet) hdisj (fun i => hf.mono_set (hAE i)),
    integral_iUnion_fintype (fun i => (hA i).measurableSet) hdisj (fun i => hg.mono_set (hAE i)),
    mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => by
    obtain ⟨x, hx, h⟩ := i.property
    change (∫ t in U ∩ i.val, f t) ≤ K * ∫ t in U ∩ i.val, g t
    rw [h]
    exact hCut x ⟨hx.2, hx.1⟩) hOut

/-- The scalar gradient part of the localized fill estimate (Section 11),
in squared unnormalized form. For the global bound use the entire cube. -/
theorem setIntegral_filled_gradient_energy_le (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp) (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsFillWindow U) (hUb : Bornology.IsBounded U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (G V W : H1Function U) (hw : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : W.toFun = fun x => G x + cutFill kit H U (fun y => V y - G y) x)
    {c : Vec d → Mat d}
    (hq : VecMemLp 2 U (fun x => matVecMul (c x) (V.grad x)))
    (hclose : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff))
    (hpos : ∀ᵐ x ∂volume.restrict U,
      0 ≤ vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
    {E : Set (Vec d)} (hEU : E ⊆ U)
    (hSat : ∀ x ∈ E, x ∈ fillBalls H 3.6 →
      U ∩ connectedComponentIn (fillBalls H 3.6) x ⊆ E) :
    ∫ x in E, vecNormSq (W.grad x) ≤ (10 * (κ.C ^ (N + 1)) ^ 2) *
      ∫ x in E, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)) + vecNormSq (G.grad x) := by
  classical
  let e := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  let g := fun x => vecNormSq (G.grad x)
  let L := κ.C ^ (N + 1)
  have hL : 1 ≤ L := one_le_pow₀ κ.one_le_C
  have hK : 1 ≤ L ^ 2 := by simpa only [one_pow] using square_mono zero_le_one hL
  have he : IntegrableOn e U := by
    have h (x : Vec d) : e x = vecDot (matVecMul (c x) (V.grad x)) (V.grad x) := by
      dsimp only [e]
      rw [vecDot_symmPart_matVecMul, vecDot_comm]
    rw [funext h]
    exact integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2
  have hg : IntegrableOn g U := integrableOn_vecNormSq_of_memVectorL2On G.gradMemL2
  have hInt : IntegrableOn (fun x => e x + g x) U := he.add hg
  have hWInt := integrableOn_vecNormSq_of_memVectorL2On W.gradMemL2
  have hmono {A B : Set (Vec d)} (hAB : A ⊆ B) (hB : B ⊆ U) :
      (∫ x in A, e x + g x) ≤ ∫ x in B, e x + g x := by
    refine setIntegral_mono_set (hInt.mono_set hB) ?_ (Eventually.of_forall hAB)
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hB) hpos] with x hx
    exact add_nonneg hx (vecNormSq_nonneg _)
  have hfloor {A : Set (Vec d)} (hA : A ⊆ U \ fillBalls H 3.20) :
      ∀ᵐ x ∂volume.restrict A, vecNormSq (V.grad x) ≤ 2 * e x := by
    have ha : A ⊆ U \ ballUnion 1.60 H := fun x hx =>
      ⟨(hA hx).1, fun hb => (hA hx).2 (badRegion_subset_fillPlateaux hH hb)⟩
    filter_upwards [ae_mono (Measure.restrict_mono_set volume ha) hclose] with x hx
    have h := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hx (V.grad x)
    rw [← vecDot_symmPart_matVecMul] at h
    have hc : (1 / 2 : ℝ) ≤ 1 - 2 * p.K.cEff := by linarith only [p.K.cEff_le]
    have hh := (mul_le_mul_of_nonneg_right hc (vecNormSq_nonneg (V.grad x))).trans h
    change 1 / 2 * vecNormSq (V.grad x) ≤ e x at hh
    linarith only [hh]
  apply sum_over_cut_pieces hU.1 hH (hUb.subset hEU) hEU _ _
    (hWInt.mono_set hEU) (hInt.mono_set hEU) hSat
  · intro x hx D
    have hDU : D ⊆ U := inter_subset_left
    obtain ⟨dv, hdv, hgrad, hnorm⟩ :=
      exists_cut_component_gradient hstand hfill hH hU hfin G V W hw hW ⟨hEU hx.1, hx.2⟩
    let A := D \ fillBalls H 3.20
    have hAU : A ⊆ U \ fillBalls H 3.20 := fun _ hy => ⟨hDU hy.1, hy.2⟩
    let w := V - G
    have hwA : MemVectorL2On A w.grad := fun i => (w.gradMemL2 i).mono_measure
      (Measure.restrict_mono_set volume (sdiff_subset.trans hDU))
    have hdvR : (vecLpNorm 2 D dv).toReal ≤ L * (vecLpNorm 2 A w.grad).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L)) hwA.memLp_vecEuclideanNorm.eLpNorm_ne_top)
        hnorm
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hL)] at h
    have hb := square_mono ENNReal.toReal_nonneg hdvR
    rw [mul_pow, vecLpNorm_sq_of_memL2 hdv, vecLpNorm_sq_of_memL2 hwA] at hb
    have hAint : ∫ y in A, vecNormSq (w.grad y) ≤ 4 * ∫ y in D, e y + g y := by
      calc
        _ ≤ ∫ y in A, 4 * (e y + g y) := by
          refine integral_mono_ae (integrableOn_vecNormSq_of_memVectorL2On hwA)
            ((hInt.mono_set (sdiff_subset.trans hDU)).const_mul _) ?_
          filter_upwards [hfloor hAU] with y hy
          have hsub := vecNormSq_add_le (V.grad y) (-G.grad y)
          rw [vecNormSq_neg] at hsub
          have hnon := vecNormSq_nonneg (G.grad y)
          simp only [w, H1Function.sub_grad]
          rw [sub_eq_add_neg]
          dsimp only [g]
          linarith only [hsub, hy, hnon]
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hmono sdiff_subset hDU) (by norm_num)
    have hA : ∫ y in D, vecNormSq (W.grad y) ≤
        2 * ((∫ y in D, g y) + ∫ y in D, vecNormSq (dv y)) := by
      rw [← integral_add (hg.mono_set hDU) (integrableOn_vecNormSq_of_memVectorL2On hdv),
        ← integral_const_mul]
      refine integral_mono_ae (hWInt.mono_set hDU)
        (((hg.mono_set hDU).add (integrableOn_vecNormSq_of_memVectorL2On hdv)).const_mul _) ?_
      filter_upwards [hgrad] with y hy
      rw [hy]
      exact vecNormSq_add_le _ _
    have hge : (∫ y in D, g y) ≤ ∫ y in D, e y + g y := by
      refine integral_mono_ae (hg.mono_set hDU) (hInt.mono_set hDU) ?_
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hDU) hpos] with y hy
      exact le_add_of_nonneg_left hy
    have hnn : 0 ≤ ∫ y in D, e y + g y := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hDU) hpos] with y hy
      exact add_nonneg hy (vecNormSq_nonneg _)
    exact integrated_component_bound hA hge hb hAint hK hnn
  · let D := U ∩ fillComponents H U
    let A := E \ fillBalls H 3.6
    have hAU : A ⊆ U := sdiff_subset.trans hEU
    have hAK : A ⊆ U \ fillBalls H 3.20 := by
      rintro x ⟨hx, hxH⟩
      refine ⟨hEU hx, fun hy => hxH ?_⟩
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨β, hβ,
        (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hyβ).trans
          (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))⟩
    have hD : IsOpen D := hU.1.inter isOpen_fillComponents
    obtain ⟨δ, _, hδ, _, _, _, _, _⟩ := exists_cutFill_change hstand hfill hH hU hfin (V - G) hw
    let δU := δ.zeroExtend hU.1 hD inter_subset_left
    have hval : W.toFun =ᵐ[volume.restrict U] (V + δU.toH1Function).toFun := by
      filter_upwards [hδ] with x hx
      change δU.toFun x = cutFill kit H U (V - G).toFun x - (V - G) x at hx
      simp only [hW, H1Function.add_toFun, H1Function.sub_toFun, hx]
      abel
    have hgr := RoughDrift.grad_ae_eq_of_ae_eq hU.1 W (V + δU.toH1Function) hval
    have hAH : ∀ᵐ x ∂volume.restrict A, x ∉ D := by
      have hHo : IsOpen (fillBalls H 3.6) := isOpen_biUnion fun β _ => isOpen_eBall _ _
      filter_upwards [ae_restrict_mem (hU.1.measurableSet.diff hHo.measurableSet) |>.filter_mono
        (ae_mono (Measure.restrict_mono_set volume (show A ⊆ U \ fillBalls H 3.6 from fun _ hx =>
          ⟨hEU hx.1, hx.2⟩)))] with x hx
      rw [show D = U ∩ fillBalls H 3.6 from inter_fillComponents]
      exact fun hh => hx.2 hh.2
    have hgradA : W.grad =ᵐ[volume.restrict A] V.grad := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hAU) hgr, hAH] with x hx hn
      simp only [H1Function.add_grad] at hx
      rw [hx, H10Function.zeroExtend_grad, indicator_of_notMem hn, add_zero]
    have hne : 2 ≤ 10 * L ^ 2 := by linarith only [hK]
    rw [integral_congr_ae (hgradA.mono fun _ hx => congrArg vecNormSq hx), ← integral_const_mul]
    apply integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On V.gradMemL2).mono_set hAU)
      ((hInt.mono_set hAU).const_mul _)
    filter_upwards [hfloor hAK, ae_mono (Measure.restrict_mono_set volume hAU) hpos] with x hx he
    exact hx.trans ((mul_le_mul_of_nonneg_right hne he).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vecNormSq_nonneg _)) (by positivity)))

end IsotropicDrift.Foundations.ConstitutiveCore

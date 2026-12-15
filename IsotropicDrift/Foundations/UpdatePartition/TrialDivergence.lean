/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularUnity
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.PDE.DGNM.Bridge
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Weak divergence of a flattened trial

The correction from the annular lift cancels the divergence of its cutoff
term on the partition ball (Section 11).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra PDE.DGNM

variable {d : ℕ}

private theorem isOpen_update_ball (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

private theorem update_ball_inclusion (x : Vec d) {r s : ℝ} (h : r ≤ s) :
    eBall x r ⊆ eBall x s :=
  fun y hy => (show vecEuclideanNorm (y - x) < r from hy).trans_le h

private theorem vecDot_finsetSum_left {ι : Type*} (t : Finset ι) (f : ι → Vec d) (v : Vec d) :
    vecDot (∑ i ∈ t, f i) v = ∑ i ∈ t, vecDot (f i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, vecDot_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vecDot_add_left, ih]

private theorem vecDot_sub_left_update (a b c : Vec d) :
    vecDot (a - b) c = vecDot a c - vecDot b c := by
  rw [sub_eq_add_neg, vecDot_add_left, ← neg_one_smul ℝ b, vecDot_smul_left, neg_one_mul, sub_eq_add_neg]

private theorem vecMemLp_two_on_ball {x : Vec d} {r : ℝ} {a : ℝ≥0∞}
    {f : Vec d → Vec d} (ha : 2 ≤ a) (hf : VecMemLp a (eBall x r) f) :
    MemVectorL2On (eBall x r) f := by
  have : IsFiniteMeasure (volume.restrict (eBall x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_eBall_ne_top x r).lt_top⟩
  exact fun j => (hf j).mono_exponent ha

private theorem conjExp_four_d_le_two (hd : 3 ≤ d) : conjExp (4 * (d : ℝ)) ≤ 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [conjExp, ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by linarith only [hd'] : (0 : ℝ) < 4 * d - 1)]
  linarith only [hd']

private theorem lift_pairing_on_trial_ball (hd : 3 ≤ d)
    (κ : KitConstants d) (p : ConstructionParams d) (kit : Kit d) (n : ℕ)
    (st : State d) (i : Label d) {S : ℝ} (hS : 0 < S) (z : Fin d → ℤ)
    (hi : i ∈ annIndex p st S z)
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hFixed : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hClear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    {g : Vec d → ℝ} (hg : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius g)
    (hg0 : ∀ᵐ x ∂volume,
      x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) → g x = 0)
    (ψ : H1Function (eBall (latticePoint z) (6 * S))) :
    let U := eBall (latticePoint z) (4 * S)
    let w := kit.lift (oldBalls p st.labels) i.center i.radius i.generation g
    (∫ x in U, vecDot (w x) (ψ.grad x)) = ∫ x in U, g x * ψ x := by
  dsimp only
  let U := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (6 * S)
  let O := obstacleSet (oldBalls p st.labels)
  let A := clearA i.center i.radius
  let Ap := clearAplus i.center i.radius
  let P := Ap \ O
  let w := kit.lift (oldBalls p st.labels) i.center i.radius i.generation g
  have hAp : Ap ⊆ U := fun _ hx => hi.2 (subset_closure hx.2)
  have hA : A ⊆ U := fun _ hx => hi.2 (subset_closure
    (hx.2.trans (by linarith only [hClear.1])))
  have hU : U ⊆ B := update_ball_inclusion _ (by linarith only [hS])
  have hP : P ⊆ U := sdiff_subset.trans hAp
  have hPopen : IsOpen P := by
    refine IsOpen.sdiff ?_ isClosed_closure
    exact (isOpen_lt continuous_const (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).inter (isOpen_update_ball _ _)
  have : IsFiniteMeasure (volumeOn P) :=
    ⟨by
      change volume.restrict P univ < ∞
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hP).trans_lt (volume_eBall_ne_top _ _).lt_top⟩
  let ψP := ψ.restrict hPopen (hP.trans hU)
  let v : W1pFunction P (conjExp (4 * (d : ℝ))) :=
    ⟨ψP.toFun, ψP.grad, ψP.memL2.mono_exponent (conjExp_four_d_le_two hd),
      fun j => (ψP.gradMemL2 j).mono_exponent (conjExp_four_d_le_two hd), ψP.hasWeakGradient⟩
  obtain ⟨_, hwK, ⟨C, _, hC, hwS⟩, hwtest, _⟩ :=
    (hKit hstand n _ hFixed _ _ _ hClear).1 g hg
  have htest := hwtest v
  change (∫ x in P, vecDot (w x) (ψ.grad x)) =
    ∫ x in A \ O, g x * ψ x at htest
  have hLeft : (∫ x in U, vecDot (w x) (ψ.grad x)) =
      ∫ x in P, vecDot (w x) (ψ.grad x) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_update_ball _ _).measurableSet.nullMeasurableSet hP
    filter_upwards [hwK, hwS] with x hxK hxS hx
    have hz : w x = 0 := by
      by_cases h : x ∈ O
      · exact hxK h
      · exact hxS fun hc => hx.2 ⟨hC hc, h⟩
    rw [hz, vecDot_zero_left]
  have hRight : (∫ x in U, g x * ψ x) = ∫ x in A \ O, g x * ψ x := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_update_ball _ _).measurableSet.nullMeasurableSet (sdiff_subset.trans hA)
    filter_upwards [hg0] with x hzero hx
    rw [hzero hx.2, zero_mul]
  exact hLeft.trans (htest.trans hRight.symm)

/-- The locally flattened trial is divergence-free on the partition ball
(Section 11), tested with a zero-boundary trial function whose
gradient is carried there. -/
theorem integral_jQ_dot_grad_eq_zero (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ)
      (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      ∀ ψ : H10Function B,
        (∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (1.1 * S) → ψ.grad x = 0) →
        ∫ x in eBall (latticePoint z) (4 * S), vecDot (jQ p kit dat n σ Pm st ω ν z x) (ψ.grad x) =
          0 := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annIndex_finite hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (piAnn_add_lamAnn_annIndex_eq_one hd)
    (ForHierarchyScales.and (update_lift_clearDomain hd) (dlam_eq_zero_off_clearing_exterior hd)))))))
  intro K α T ⟨hscale, hfinite, hclear, hRamp, hunity, hDomain, hDsupport⟩ E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hD hq htrial ψ hψS
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν + 1)
  let xz := latticePoint z
  let U := eBall xz (4 * S)
  let B := eBall xz (6 * S)
  let Bnear := eBall xz (1.1 * S)
  let q := trialQ p dat n σ Pm st ω ν z
  let u := ψ.toH1Function
  let I := annIndex p st S z
  let hI := hfinite n st hH p S z
  let t := hI.toFinset
  let A (i : Label d) := clearA i.center i.radius
  let O := obstacleSet (oldBalls p st.labels)
  let g (i : Label d) (x : Vec d) := vecDot (dat.dlam i x) (q x)
  let w (i : Label d) := liftZI p kit dat n σ Pm st ω ν z i
  let L (i : Label d) := lamAnn p st i
  let G (i : Label d) (x : Vec d) := L i x * vecDot (q x) (ψ.grad x)
  let W (i : Label d) (x : Vec d) := vecDot (w i x) (ψ.grad x)
  obtain ⟨hs, hr, _, hR⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hU : U ⊆ B := update_ball_inclusion _ (by linarith only [hS])
  have hNear : Bnear ⊆ U := update_ball_inclusion _ (by linarith only [hS])
  have hB := isOpen_update_ball xz (6 * S)
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hq₂ := vecMemLp_two_on_ball (by exact_mod_cast (show 2 ≤ 2 * d by omega)) hq
  have hψ₂ : MemVectorL2On U ψ.grad :=
    fun j => (u.gradMemL2 j).mono_measure (Measure.restrict_mono hU le_rfl)
  have hbaseI : IntegrableOn (fun x => vecDot (q x) (ψ.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2On hq₂ hψ₂
  have hbase : (∫ x in U, vecDot (q x) (ψ.grad x)) = 0 := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.measurableSet.nullMeasurableSet hU ?_).symm.trans (integral_trialQ_dot_grad_eq_zero p dat n σ Pm st ω ν z htrial ψ)
    filter_upwards [hψS] with x hx hBx
    rw [hx (fun h => hBx.2 (hNear h)), vecDot_zero_right]
  have hEach (i : Label d) (hi : i ∈ t) :
      IntegrableOn (G i) U ∧ IntegrableOn (W i) U ∧
        (∫ x in U, G i x + W i x) = 0 := by
    have hiI : i ∈ I := hI.mem_toFinset.mp hi
    have hiR := (hR i hiI.1).1
    have hClear := hclear E η Λ n st hH i hiI.1
    have hg := hDomain n st hH p dat σ Pm ω ν z i hiI hiR (hD i hiI.1).1
      (hD i hiI.1).2 hq htrial
    have hD0 := hDsupport n st hH p i hiI.1 hiR (dat.dlam i) (hD i hiI.1).1 (hD i hiI.1).2
    have hG0 : ∀ᵐ x ∂volume, x ∉ A i \ O → g i x = 0 := by
      filter_upwards [hD0] with x hx h
      change vecDot (dat.dlam i x) (q x) = 0
      rw [hx h, vecDot_zero_left]
    have hWtest : (∫ x in U, W i x) = ∫ x in U, g i x * ψ x :=
      lift_pairing_on_trial_ball hd κ p kit n st i hS z hiI hKit hstand hFixed hClear hg hG0 u
    have hw := ((hKit hstand n _ hFixed _ _ _ hClear).1 (g i) hg).1
    have hw₂ : MemVectorL2On U (w i) :=
      vecMemLp_two_on_ball (by exact_mod_cast (show 2 ≤ 4 * d by omega))
        (fun j => (hw j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))
    have hWI : IntegrableOn (W i) U := integrableOn_vecDot_of_memVectorL2On hw₂ hψ₂
    obtain ⟨hLip, hLsupport, _⟩ :=
      lamAnn_eucLip_of_ramp_support p st hiI.1 hiR (hRamp n st hH p i hiI.1)
    have hL : 0 ≤ 5 / i.radius := by positivity
    have hLs : tsupport (L i) ⊆ U := by
      intro x hx
      apply hiI.2 (subset_closure ?_)
      exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hLsupport hx).trans
        (by linarith only [hiR])
    have hLc : HasCompactSupport (L i) :=
      (PDE.isCompact_euclideanClosedBall xz (by positivity : 0 ≤ 4 * S)).of_isClosed_subset
        (isClosed_tsupport _) (fun x hx =>
          (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
            (by positivity : 0 ≤ 4 * S)).mpr (hLs hx).le)
    obtain ⟨M, hM⟩ := (hLip.continuous hL).bounded_above_of_compact_support hLc
    have hGI : IntegrableOn (G i) U := by
      have hh := hbaseI.mul_bdd (hLip.continuous hL).aestronglyMeasurable (Eventually.of_forall hM)
      exact hh.congr (.of_forall fun x => mul_comm _ _)
    let ψL := mulLipOfH10 hB ψ hLip hL (fun x => by simpa only [Real.norm_eq_abs] using hM x)
    have hDsame := weak_gradient_ae_eq_fderiv_of_eucLip hL hLip (hD i hiI.1).1 (hD i hiI.1).2
    have htest := integral_trialQ_dot_grad_eq_zero p dat n σ Pm st ω ν z htrial ψL
    have hEq : (fun x => vecDot (q x) (ψL.grad x)) =ᵐ[volume]
        fun x => G i x + g i x * ψ x := by
      filter_upwards [hDsame] with x hx
      change vecDot (q x) (L i x • ψ.grad x + ψ x • classicalGradient (L i) x) =
        L i x * vecDot (q x) (ψ.grad x) + vecDot (dat.dlam i x) (q x) * ψ x
      rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hx,
        vecDot_comm (q x) (classicalGradient (L i) x), mul_comm (ψ x)]
      rfl
    have hsum : (∫ x in U, G i x + g i x * ψ x) = 0 := by
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.measurableSet.nullMeasurableSet hU ?_).symm.trans ?_
      · filter_upwards [hG0] with x hx hBx
        have hLam : L i x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hBx.2 (hLs hm))
        have hxA : x ∉ A i \ O := by
          intro h
          apply hBx.2
          exact hiI.2 (subset_closure (h.1.2.trans (by linarith only [hiR])))
        simp only [G, hLam, hx hxA, zero_mul, add_zero]
      · rw [← integral_congr_ae (hEq.filter_mono (ae_mono Measure.restrict_le_self))]
        exact htest
    have hHI : IntegrableOn (fun x => g i x * ψ x) U := by
      have hD₂ : MemVectorL2On U (fun x => ψ x • dat.dlam i x) := by
        intro j
        have h₁ := u.memL2.mono_measure (Measure.restrict_mono hU le_rfl)
        have h₂ := ((hD i hiI.1).1 j).mono_measure (Measure.restrict_mono (subset_univ U) le_rfl)
        exact h₁.mul (r := 2) h₂
      refine (integrableOn_vecDot_of_memVectorL2On hD₂ hq₂).congr (.of_forall fun x => ?_)
      change vecDot (ψ x • dat.dlam i x) (q x) = _
      rw [vecDot_smul_left, mul_comm]
    refine ⟨hGI, hWI, ?_⟩
    rw [integral_add hGI hWI, hWtest, ← integral_add hGI hHI]
    exact hsum
  have hAssem : (fun x => vecDot (jQ p kit dat n σ Pm st ω ν z x) (ψ.grad x)) =ᵐ[volume.restrict U]
      fun x => vecDot (q x) (ψ.grad x) - ∑ i ∈ t, (G i x + W i x) := by
    filter_upwards [hψS.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    by_cases h : x ∈ Bnear
    · have hpart := hunity n st hH p S hS
        (fun i hi => ⟨(hR i hi).1, (hR i hi).2.2.trans hr⟩) z x h
      rw [finsum_mem_eq_finite_toFinset_sum _ hI] at hpart
      have hpi : piAnn p st x = 1 - ∑ i ∈ t, L i x := eq_sub_of_add_eq hpart
      change vecDot (piAnn p st x • q x - (∑ᶠ i ∈ I, w i x)) (ψ.grad x) = _
      rw [finsum_mem_eq_finite_toFinset_sum _ hI, vecDot_sub_left_update,
        vecDot_smul_left, vecDot_finsetSum_left, hpi, Finset.sum_add_distrib]
      simp only [G, W, ← Finset.sum_mul]
      ring
    · simp only [hx h, vecDot_zero_right, G, W, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  have hfinInt : ∀ i ∈ t, IntegrableOn (fun x => G i x + W i x) U :=
    fun i hi => (hEach i hi).1.add (hEach i hi).2.1
  rw [integral_congr_ae hAssem, integral_sub hbaseI (integrable_finsetSum t hfinInt),
    hbase, integral_finsetSum t hfinInt, Finset.sum_eq_zero (fun i hi => (hEach i hi).2.2), sub_zero]

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.Lemmas
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.LipschitzH1
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The weak gradient and integrability of the scalar `w`

The product rule behind the identity of `l.patch`(a) (Section 11): the scalar
`w = v + Π_D χ d_F + ∑_i χ(x_i) ω_i d̄_i` lies in `W^{1,2d}(ℝ^d)` with the expected gradient.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PDE.Ch4Infra

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ DdF Dχ : Vec d → Vec d}
  {v dF : Vec d → ℝ} {Dω : Hole d → Vec d → Vec d} {j : Hole d}

/-- The gradient `Dv + Π_D χ ∇d_F + d_F ∇χ - ∑_i χ(x_i)(d_F - d̄_i)∇ω_i` of the scalar `w`. -/
@[expose] noncomputable def patchDw (p : ConstructionParams d) (H : Set (Label d)) (D : Hole d)
    (dF : Vec d → ℝ) (Dv DdF Dχ : Vec d → Vec d) (Dω : Hole d → Vec d → Vec d)
    (x : Vec d) : Vec d :=
  Dv x + (patchPi p H D x * holeCutoff p H D x) • DdF x + dF x • Dχ x -
    ∑ᶠ D' ∈ patchI p H D,
      (holeCutoff p H D D'.rootCenter * (dF x - patchMean p H dF D')) • Dω D' x

/-- The equation defining `patchDw`. -/
theorem patchDw_apply (x : Vec d) :
    patchDw p H D dF Dv DdF Dχ Dω x =
      Dv x + (patchPi p H D x * holeCutoff p H D x) • DdF x + dF x • Dχ x -
        ∑ᶠ D' ∈ patchI p H D,
          (holeCutoff p H D D'.rootCenter * (dF x - patchMean p H dF D')) • Dω D' x := rfl

private theorem sum_toFun {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    (f : ι → H1Function U) (x : Vec d) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_toFun, Pi.zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H1Function.add_toFun,
      ← ih]

private theorem sum_grad {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    (f : ι → H1Function U) (x : Vec d) :
    (∑ i ∈ s, f i).grad x = ∑ i ∈ s, (f i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_grad, Pi.zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H1Function.add_grad,
      ← ih]

/-- The product `ζ_j d_F`, extended by zero, as a function of `H¹(ℝ^d)`. -/
private theorem PatchCtx.exists_cutoff_mul (X : PatchCtx κ p kit n H tr D c)
    (W : PatchWitness p H D c F dF DdF Dχ Dω) (hj : j ∈ insert D (patchI p H D)) :
    ∃ Z : H1Function (univ : Set (Vec d)),
      Z.toFun =ᵐ[volume] (fun x => holeCutoff p H j x * dF x) ∧
      Z.grad =ᵐ[volume] fun x => holeCutoff p H j x • DdF x +
        dF x • classicalGradient (holeCutoff p H j) x := by
  have G := X.geom
  have hj' := G.mem_of_mem_insert hj
  let B := eBall D.rootCenter (1.8 * D.rootRadius)
  have hB : IsOpen B := eBall_isOpen _ _
  obtain ⟨w, hw1, hw2⟩ := PatchCore.patch_h10_of_dirichlet_solution W.1
  have hs : tsupport (holeCutoff p H j) ⊆ B :=
    (G.tsupport_subset hj).trans G.ball165_subset
  let z := mulLipH10 hB w.toH1Function (G.eucLip hj') (G.lip_nonneg hj')
    (abs_holeCutoff_le_one j) (G.hasCompactSupport_cutoff hj') hs
  refine ⟨z.zeroExtendToH1 isOpen_univ hB (subset_univ _), ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' hB.measurableSet).mp hw1] with x hx
    rw [H10Function.zeroExtendToH1_toFun]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      change holeCutoff p H j x * w.toFun x = _
      rw [hx hxB]
    · rw [indicator_of_notMem hxB,
        image_eq_zero_of_notMem_tsupport fun h => hxB (hs h), zero_mul]
  · filter_upwards [(ae_restrict_iff' hB.measurableSet).mp hw1,
      (ae_restrict_iff' hB.measurableSet).mp hw2] with x hx hx'
    rw [H10Function.zeroExtendToH1_grad]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      change holeCutoff p H j x • w.grad x +
        w.toFun x • classicalGradient (holeCutoff p H j) x = _
      rw [hx hxB, hx' hxB]
    · rw [indicator_of_notMem hxB,
        image_eq_zero_of_notMem_tsupport fun h => hxB (hs h),
        G.gradient_off_clearA hj' fun h =>
          hxB (G.ball165_subset (G.clearA_subset hj h)),
        zero_smul, smul_zero, add_zero]

/-- `v ∈ H¹(ℝ^d)`: it is compactly supported and in `W^{1,2d}`. -/
private theorem PatchGeom.exists_data_h1 (G : PatchGeom κ p n H tr D)
    (hdata : PatchData D c F v Dv ξ) :
    ∃ V : H1Function (univ : Set (Vec d)), V.toFun = v ∧ V.grad = Dv := by
  obtain ⟨_, hv, hg, hDv, _, ⟨S, hS, _, h0⟩, _⟩ := hdata
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by have := G.standing.1; omega)
  have hv2 : MemLp v 2 volume :=
    memLp_of_ae_eq_zero_off hq hS.measurableSet hS.measure_lt_top.ne
      (hv.mono_measure Measure.restrict_le_self) (h0.mono fun x hx h => (hx h).1)
  have hDv2 (i : Fin d) : MemLp (fun x => Dv x i) 2 volume := by
    have h : MemLp (fun x => Dv x i) (2 * d : ℕ) volume := by
      simpa only [Measure.restrict_univ] using hDv i
    refine memLp_of_ae_eq_zero_off hq hS.measurableSet hS.measure_lt_top.ne
      (h.mono_measure Measure.restrict_le_self) (h0.mono fun x hx h => ?_)
    rw [(hx h).2.1, Pi.zero_apply]
  refine ⟨⟨v, Dv, ?_, fun i => ?_, hg⟩, rfl, rfl⟩
  · change MemLp v 2 (volume.restrict univ)
    rw [Measure.restrict_univ]
    exact hv2
  · change MemLp (fun x => Dv x i) 2 (volume.restrict univ)
    rw [Measure.restrict_univ]
    exact hDv2 i

/-- The scalar of the formula has the weak gradient `patchDw` on `ℝ^d`. -/
theorem PatchCtx.hasWeakGradientOn_patchW (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    HasWeakGradientOn univ (patchW p H D v dF) (patchDw p H D dF Dv DdF Dχ Dω) := by
  classical
  have G := X.geom
  obtain ⟨V, hV, hVg⟩ := G.exists_data_h1 hdata
  have hI (i : Hole d) (hi : i ∈ G.finite.toFinset) : i ∈ insert D (patchI p H D) :=
    mem_insert_of_mem D (G.finite.mem_toFinset.mp hi)
  obtain ⟨ZD, hZD, hZDg⟩ := X.exists_cutoff_mul W (mem_insert D _)
  have hZ (i : Hole d) : ∃ Z : H1Function (univ : Set (Vec d)),
      i ∈ G.finite.toFinset →
        Z.toFun =ᵐ[volume] (fun x => holeCutoff p H i x * dF x) ∧
        Z.grad =ᵐ[volume] fun x => holeCutoff p H i x • DdF x +
          dF x • classicalGradient (holeCutoff p H i) x := by
    by_cases hi : i ∈ G.finite.toFinset
    · obtain ⟨Z, hZ⟩ := X.exists_cutoff_mul W (hI i hi)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose Z hZ using hZ
  have hL (i : Hole d) : ∃ L : H1Function (univ : Set (Vec d)),
      i ∈ G.finite.toFinset →
        L.toFun = holeCutoff p H i ∧ L.grad = classicalGradient (holeCutoff p H i) := by
    by_cases hi : i ∈ G.finite.toFinset
    · have hi' := (G.finite.mem_toFinset.mp hi).1
      exact ⟨lipH1 isOpen_univ (G.eucLip hi') (G.lip_nonneg hi')
        (G.hasCompactSupport_cutoff hi'), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose L hL using hL
  let k : Hole d → ℝ := fun i => holeCutoff p H D i.rootCenter * patchCoef p H D i
  let T : H1Function (univ : Set (Vec d)) :=
    V + ZD - ∑ i ∈ G.finite.toFinset, k i • (Z i - patchMean p H dF i • L i)
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ G.finite.toFinset,
      Z i x = holeCutoff p H i x * dF x ∧
      (Z i).grad x = holeCutoff p H i x • DdF x +
        dF x • classicalGradient (holeCutoff p H i) x ∧
      Dω i x = patchCoef p H D i • classicalGradient (holeCutoff p H i) x := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    exact (hZ i hi).1.and ((hZ i hi).2.and
      (G.ae_eq_omegaGradient hi' (W.2.2.2 i hi').1 (W.2.2.2 i hi').2))
  have hmask (x : Vec d) : patchPi p H D x * holeCutoff p H D x =
      holeCutoff p H D x - ∑ i ∈ G.finite.toFinset, k i * holeCutoff p H i x := by
    rw [G.pi_mul_eq, finsum_mem_eq_finite_toFinset_sum _ G.finite]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [G.omega_eq (G.finite.mem_toFinset.mp hi), mul_assoc]
  have hTf : T.toFun =ᵐ[volume] patchW p H D v dF := by
    filter_upwards [hZD, hall] with x hx hxa
    change (V + ZD - ∑ i ∈ G.finite.toFinset, k i • (Z i - patchMean p H dF i • L i)).toFun x
      = _
    rw [H1Function.sub_toFun]
    simp only [H1Function.add_toFun, sum_toFun]
    unfold patchW
    rw [hV, hx, hmask, finsum_mem_eq_finite_toFinset_sum _ G.finite]
    have hs : ∑ i ∈ G.finite.toFinset, (k i • (Z i - patchMean p H dF i • L i)).toFun x =
        (∑ i ∈ G.finite.toFinset, k i * holeCutoff p H i x) * dF x -
          ∑ i ∈ G.finite.toFinset, holeCutoff p H D i.rootCenter * patchOmega p H D i x *
            patchMean p H dF i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [H1Function.smul_toFun]
      simp only [H1Function.sub_toFun, H1Function.smul_toFun]
      rw [(hxa i hi).1, (hL i hi).1, G.omega_eq (G.finite.mem_toFinset.mp hi)]
      simp only [k]
      ring
    rw [hs]
    ring
  have hTg : T.grad =ᵐ[volume] patchDw p H D dF Dv DdF Dχ Dω := by
    filter_upwards [hZDg, hall,
      G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1] with x hx hxa hχ
    change (V + ZD - ∑ i ∈ G.finite.toFinset, k i • (Z i - patchMean p H dF i • L i)).grad x
      = _
    rw [H1Function.sub_grad]
    simp only [H1Function.add_grad, sum_grad]
    rw [patchDw_apply, hVg, hx, hmask, hχ, finsum_mem_eq_finite_toFinset_sum _ G.finite]
    have hs : ∑ i ∈ G.finite.toFinset, (k i • (Z i - patchMean p H dF i • L i)).grad x =
        (∑ i ∈ G.finite.toFinset, k i * holeCutoff p H i x) • DdF x +
          ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
            (dF x - patchMean p H dF i)) • Dω i x := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [H1Function.smul_grad]
      simp only [H1Function.sub_grad, H1Function.smul_grad]
      rw [(hxa i hi).2.1, (hL i hi).2, (hxa i hi).2.2]
      funext m
      simp only [k, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hs, sub_smul]
    abel
  have h := T.hasWeakGradient
  refine fun i φ hφ hc hs => ?_
  have e := h i φ hφ hc hs
  simp only [Measure.restrict_univ] at e ⊢
  have e1 : (fun x => patchW p H D v dF x * fderiv ℝ φ x (basisVec i)) =ᵐ[volume]
      fun x => T.toFun x * fderiv ℝ φ x (basisVec i) := by
    filter_upwards [hTf] with x hx
    rw [hx]
  have e2 : (fun x => patchDw p H D dF Dv DdF Dχ Dω x i * φ x) =ᵐ[volume]
      fun x => T.grad x i * φ x := by
    filter_upwards [hTg] with x hx
    rw [hx]
  rw [integral_congr_ae e1, integral_congr_ae e2]
  exact e

/-- A function vanishing off `B_{1.65}` and essentially bounded there is in `L^{2d}(ℝ^d)`. -/
private theorem PatchGeom.memLp_of_bounded (_G : PatchGeom κ p n H tr D) {g : Vec d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))))
    (h0 : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → g x = 0) :
    MemLp g (2 * d : ℕ) volume :=
  memLp_of_ae_eq_zero_off le_top (eBall_isOpen _ _).measurableSet
    (isBounded_eBall _ _).measure_lt_top.ne hg h0

/-- `w ∈ L^{2d}(ℝ^d)`. -/
theorem PatchCtx.memLp_patchW (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    MemLp (patchW p H D v dF) (2 * d : ℕ) volume := by
  have G := X.geom
  have hdFtop := (X.regular F hdata.1 dF DdF W.1).2
  have hmask : MemLp (fun x => patchPi p H D x * holeCutoff p H D x * dF x)
      (2 * d : ℕ) volume := by
    refine G.memLp_of_bounded ?_ (ae_of_all _ fun x hx => ?_)
    · have hm : MemLp (fun x => patchPi p H D x * holeCutoff p H D x) ⊤
          (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))) :=
        memLp_top_of_bound
          ((G.continuous_pi.mul (G.continuous_cutoff G.mem)).aestronglyMeasurable) 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            exact G.abs_mask_le_one x)
      exact hm.fun_mul (hdFtop.mono_measure (Measure.restrict_mono G.ball165_subset le_rfl))
    · rw [G.mask_eq_zero_off hx, zero_mul]
  have hsum : MemLp (fun x => ∑ i ∈ G.finite.toFinset,
      holeCutoff p H D i.rootCenter * patchOmega p H D i x * patchMean p H dF i)
      (2 * d : ℕ) volume := by
    refine memLp_finsetSum _ fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    have hc : MemLp (holeCutoff p H i) (2 * d : ℕ) volume :=
      (G.continuous_cutoff hi'.1).memLp_of_hasCompactSupport
        (G.hasCompactSupport_cutoff hi'.1)
    refine (hc.const_mul (holeCutoff p H D i.rootCenter * patchCoef p H D i *
      patchMean p H dF i)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [G.omega_eq hi']
    ring
  refine ((hdata.2.1.add hmask).add hsum).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, patchW, finsum_mem_eq_finite_toFinset_sum _ G.finite]

/-- `∇w ∈ L^{2d}(ℝ^d)`. -/
theorem PatchCtx.memLp_patchDw (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (W : PatchWitness p H D c F dF DdF Dχ Dω) :
    VecMemLp (2 * d : ℕ) univ (patchDw p H D dF Dv DdF Dχ Dω) := by
  have G := X.geom
  have hreg := X.regular F hdata.1 dF DdF W.1
  have hdFtop := hreg.2.mono_measure (Measure.restrict_mono G.ball165_subset le_rfl)
  obtain ⟨K, hK, h1, h2⟩ := G.exists_compact_between
  intro m
  rw [Measure.restrict_univ]
  have hDv : MemLp (fun x => Dv x m) (2 * d : ℕ) volume := by
    simpa only [Measure.restrict_univ] using hdata.2.2.2.1 m
  have hA : MemLp (fun x => (patchPi p H D x * holeCutoff p H D x) * DdF x m)
      (2 * d : ℕ) volume := by
    have hm : MemLp (fun x => patchPi p H D x * holeCutoff p H D x) ⊤
        (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))) :=
      memLp_top_of_bound
        ((G.continuous_pi.mul (G.continuous_cutoff G.mem)).aestronglyMeasurable) 1
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact G.abs_mask_le_one x)
    refine memLp_of_ae_eq_zero_off le_rfl
      (eBall_isOpen D.rootCenter (1.65 * D.rootRadius)).measurableSet
      (isBounded_eBall _ _).measure_lt_top.ne
      (hm.fun_mul ((hreg.1.2.2 K hK h2 m).mono_measure
        (Measure.restrict_mono h1 le_rfl))) (ae_of_all _ fun x hx => ?_)
    rw [G.mask_eq_zero_off hx, zero_mul]
  have hgrad {i : Hole d} (hi : i ∈ insert D (patchI p H D)) {Dg : Vec d → Vec d} (k : ℝ)
      (hDg : Dg =ᵐ[volume] fun x => k • classicalGradient (holeCutoff p H i) x) (s : ℝ) :
      MemLp (fun x => (s * dF x) * Dg x m) (2 * d : ℕ) volume ∧
        MemLp (fun x => Dg x m) (2 * d : ℕ) volume := by
    have hi' := G.mem_of_mem_insert hi
    have hc := (G.memLp_gradient hi' m).const_mul k
    have hDgtop : MemLp (fun x => Dg x m) ⊤
        (volume.restrict (eBall D.rootCenter (1.65 * D.rootRadius))) := by
      refine (hc.mono_measure Measure.restrict_le_self).ae_eq (ae_restrict_of_ae ?_)
      filter_upwards [hDg] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    have h0 : ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → Dg x m = 0 := by
      filter_upwards [hDg] with x hx hxB
      rw [hx, G.gradient_off_clearA hi' fun h => hxB (G.clearA_subset hi h), smul_zero,
        Pi.zero_apply]
    refine ⟨G.memLp_of_bounded ((hdFtop.const_mul s).fun_mul hDgtop)
      (h0.mono fun x hx h => by rw [hx h, mul_zero]), G.memLp_of_bounded hDgtop h0⟩
  have hB : MemLp (fun x => dF x * Dχ x m) (2 * d : ℕ) volume := by
    have h := (hgrad (mem_insert D _) 1 (Dg := Dχ)
      (by
        filter_upwards [G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1] with x hx
        rw [hx, one_smul]) 1).1
    simpa only [one_mul] using h
  have hC : MemLp (fun x => ∑ i ∈ G.finite.toFinset,
      (holeCutoff p H D i.rootCenter * (dF x - patchMean p H dF i)) * Dω i x m)
      (2 * d : ℕ) volume := by
    refine memLp_finsetSum _ fun i hi => ?_
    have hi' := G.finite.mem_toFinset.mp hi
    have h := hgrad (mem_insert_of_mem D hi') (patchCoef p H D i) (Dg := Dω i)
      (G.ae_eq_omegaGradient hi' (W.2.2.2 i hi').1 (W.2.2.2 i hi').2)
      (holeCutoff p H D i.rootCenter)
    refine (h.1.sub (h.2.const_mul
      (holeCutoff p H D i.rootCenter * patchMean p H dF i))).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  refine (((hDv.add hA).add hB).sub hC).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, patchDw_apply,
    finsum_mem_eq_finite_toFinset_sum _ G.finite, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]

end IsotropicDrift.Foundations.PatchA

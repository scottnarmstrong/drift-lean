/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
public import IsotropicDrift.Proofs.UpdateCompetitor.Indices
public import IsotropicDrift.Proofs.UpdateCompetitor.Tools
import IsotropicDrift.Proofs.UpdateStage2.AnnularBounds

/-!
# `k = Ṽ - ∇(a · y - B_a)` (Section 11)

On `U = B_{6S}(z₀)`, at almost every point and for every vector `a`:

`Ṽ - ∇(a · y - B_a) = Π (V - a) + Σ_i [(a - V(p_i)) · (y - x̄_i)] ∇λ_i`.

Hence `|Ṽ - ∇(a · y - B_a)| ≤ |V(y) - a| + 16 max_i |a - V(p_i)|`, the maximum being over the roots
`i` whose annulus contains `y`; both `Ṽ` and `∇(a · y - B_a)` vanish on the old obstacle.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2
open scoped Topology ENNReal

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ} {p : ConstructionParams d} {st : State d} {H S : ℝ} {z0 : Fin d → ℤ}

/-- `a · y - B_a` is bounded Lipschitz on every bounded subset of `U`. -/
theorem s2b_aff_bLip (G : CmpRootGeometry p st H) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    {s : Set (Vec d)} (hs : s ⊆ U) (a : Vec d) : CmpBLip s (s2Aff p st a) := by
  have hfin : (cmpRootsIn p st U).Finite := G.finite U hUb
  set I := hfin.toFinset with hIdef
  have hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U := fun i => hfin.mem_toFinset
  have hsb : Bornology.IsBounded s := hUb.subset hs
  have h1 : CmpBLip s fun y => vecDot a (y - 0) := cmpBLip_dot hsb a 0
  have h2 : CmpBLip s fun y => ∑ i ∈ I, lamAnn p st i y * vecDot a (y - cmpAnnBar p st i) := by
    refine CmpBLip.sum _ fun i hi => ?_
    have hi' := ((hI i).mp hi).1
    have hr := (G.radius i hi').1
    refine (cmpBLip_of_eucLip (G.lam_lip hi') (div_nonneg (by norm_num) hr.le) (M := 1)
      (fun x => ?_) s).mul (cmpBLip_dot hsb a _)
    have h := cmp_lamAnn_mem_Icc p st i x
    rw [abs_of_nonneg h.1]
    exact h.2
  have h := h1.sub h2
  have heq : ∀ y ∈ s, s2Aff p st a y = vecDot a (y - 0) -
      ∑ i ∈ I, lamAnn p st i y * vecDot a (y - cmpAnnBar p st i) := by
    intro y hy
    rw [s2Aff, sub_zero, cmpBp, cmp_finsum_lam_eq G hI (hs hy)]
  obtain ⟨M, hM, hbd⟩ := h.bound
  obtain ⟨K, hK, hlip⟩ := h.lip
  refine ⟨⟨M, hM, fun x hx => ?_⟩, ⟨K, hK, fun x hx y hy => ?_⟩⟩
  · rw [heq x hx]
    exact hbd x hx
  · rw [heq x hx, heq y hy]
    exact hlip x hx y hy

@[simp] theorem s2b_aff_zero (p : ConstructionParams d) (st : State d) :
    s2Aff p st (0 : Vec d) = fun _ => 0 := by
  funext y
  have h : ∀ w : Vec d, vecDot (0 : Vec d) w = 0 := fun w => by simp [vecDot]
  simp only [s2Aff, cmpBp, h, mul_zero, finsum_zero, sub_zero]

@[simp] theorem s2b_cgrad_aff_zero (p : ConstructionParams d) (st : State d) (y : Vec d) :
    classicalGradient (s2Aff p st (0 : Vec d)) y = 0 := by
  rw [s2b_aff_zero]
  funext j
  change fderiv ℝ (fun _ : Vec d => (0 : ℝ)) y (basisVec j) = 0
  rw [fderiv_fun_const]
  rfl

/-- The data used by the formula: `U = B_{6S}(z₀)`, the test field supported in `B_{2S}(z₀)`
and the weak gradients `∇λ_i`. -/
structure S2bField (p : ConstructionParams d) (st : State d) (H S : ℝ) (z0 : Fin d → ℤ)
    (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d) : Prop where
  geom : CmpRootGeometry p st H
  side_pos : 0 < H
  side_le : 1000 * H ≤ S
  weak : ∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
    HasWeakGradientOn univ (lamAnn p st i) (dlam i)
  support : tsupport V ⊆ eBall (latticePoint z0) (2 * S)
  cont : Continuous V
  index : (annIndex p st S z0).Finite

variable {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d}

theorem S2bField.scale_pos (F : S2bField p st H S z0 dlam V) : 0 < S := by
  linarith only [F.side_pos, F.side_le]

/-- The finitely many roots meeting `U`. -/
theorem S2bField.exists_roots (F : S2bField p st H S z0 dlam V) :
    ∃ I : Finset (Label d), ∀ i, i ∈ I ↔
      i ∈ cmpRootsIn p st (eBall (latticePoint z0) (6 * S)) := by
  have hUb : Bornology.IsBounded (eBall (latticePoint z0) (6 * S)) := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (latticePoint z0) (6 * S))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (le_of_lt hy)
  have h := F.geom.finite _ hUb
  exact ⟨h.toFinset, fun i => h.mem_toFinset⟩

/-- `Ṽ` as a sum over the roots meeting `U`. -/
theorem S2bField.vtilde_eq (F : S2bField p st H S z0 dlam V) {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st (eBall (latticePoint z0) (6 * S))) :
    ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * S)),
      cmpVtilde p st dlam S z0 V y = piAnn p st y • V y -
        ∑ i ∈ I, vecDot (V i.center) (y - cmpAnnBar p st i) • dlam i y := by
  have G := F.geom
  have hS := F.scale_pos
  have hHS := F.side_le
  have hH := F.side_pos
  have hAfin := F.index
  have hfA : ∀ᵐ y ∂volume, ∀ i ∈ hAfin.toFinset,
      (dlam i y ≠ 0 → y ∈ clearA i.center i.radius) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' := (hAfin.mem_toFinset.mp hi).1
    filter_upwards [G.dlam_facts hi' (F.weak i hi').1 (F.weak i hi').2] with y h
    exact h.2.2
  have hUm : MeasurableSet (eBall (latticePoint z0) (6 * S)) :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  filter_upwards [ae_restrict_of_ae hfA, ae_restrict_mem hUm] with y hAy hyU
  unfold cmpVtilde
  congr 1
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext i
  constructor
  · rintro ⟨hi, hne⟩
    have hdl : dlam i y ≠ 0 := fun h => hne (by simp only [h, smul_zero])
    have hyA := hAy i (hAfin.mem_toFinset.mpr hi) hdl
    refine ⟨(hI i).mpr ⟨hi.1, y, ?_, hyU⟩, hne⟩
    exact (show vecEuclideanNorm (y - i.center) < 1.60 * i.radius from hyA.2).trans
      (mul_lt_mul_of_pos_right (by norm_num) (G.radius i hi.1).1)
  · rintro ⟨hi, hne⟩
    have hir := ((hI i).mp hi).1
    refine ⟨⟨hir, ?_⟩, hne⟩
    have hVne : V i.center ≠ 0 := fun h => hne (by
      have h0 : vecDot (0 : Vec d) (y - cmpAnnBar p st i) = 0 := by simp [vecDot]
      simp only [h, h0, zero_smul])
    have hp : vecEuclideanNorm (i.center - latticePoint z0) < 2 * S :=
      F.support (subset_tsupport _ hVne)
    have hr := G.radius i hir
    have hcl : closure (eBall i.center (1.62 * i.radius)) ⊆
        closedEBall i.center (1.62 * i.radius) :=
      closure_minimal
        (fun w hw => le_of_lt (show vecEuclideanNorm (w - i.center) < _ from hw))
        (isClosed_le (continuous_vecEuclideanNorm.comp
          (continuous_id.sub continuous_const)) continuous_const)
    refine hcl.trans fun w hw => ?_
    have hw' : vecEuclideanNorm (w - i.center) ≤ 1.62 * i.radius := hw
    have h := vecEuclideanNorm_add_le (w - i.center) (i.center - latticePoint z0)
    rw [sub_add_sub_cancel] at h
    change vecEuclideanNorm (w - latticePoint z0) < 4 * S
    linarith only [h, hw', hp, hr.2, hHS, hH]

/-- **The formula for `Ṽ - ∇(a · y - B_a)`** at almost every point of `U`, for all `a`, together
with the facts on the gradients `∇λ_i`. -/
theorem S2bField.ae_formula (F : S2bField p st H S z0 dlam V) {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st (eBall (latticePoint z0) (6 * S))) :
    ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * S)),
      (∀ a : Vec d, cmpVtilde p st dlam S z0 V y - classicalGradient (s2Aff p st a) y =
        piAnn p st y • (V y - a) +
          ∑ i ∈ I, vecDot (a - V i.center) (y - cmpAnnBar p st i) • dlam i y) ∧
      (∀ i ∈ I, vecEuclideanNorm (dlam i y) ≤ 5 / i.radius ∧
        (dlam i y ≠ 0 → y ∈ clearA i.center i.radius)) ∧
      ∀ i ∈ I, ∀ j ∈ I, dlam i y ≠ 0 → dlam j y ≠ 0 → i = j := by
  have G := F.geom
  have hIr : ∀ i ∈ I, i ∈ oldRoots p st := fun i hi => ((hI i).mp hi).1
  have hUo : IsOpen (eBall (latticePoint z0) (6 * S)) :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hlamd : ∀ᵐ y ∂volume, ∀ i ∈ I, DifferentiableAt ℝ (lamAnn p st i) y :=
    (eventually_all_finset I).mpr fun i hi =>
      (G.lam_lip (hIr i hi)).ae_differentiableAt
        (div_nonneg (by norm_num) (G.radius i (hIr i hi)).1.le)
  have hfI : ∀ᵐ y ∂volume, ∀ i ∈ I, dlam i y = classicalGradient (lamAnn p st i) y ∧
      vecEuclideanNorm (dlam i y) ≤ 5 / i.radius ∧
      (dlam i y ≠ 0 → y ∈ clearA i.center i.radius) :=
    (eventually_all_finset I).mpr fun i hi =>
      G.dlam_facts (hIr i hi) (F.weak i (hIr i hi)).1 (F.weak i (hIr i hi)).2
  have huniq := G.dlam_unique hIr F.weak
  filter_upwards [F.vtilde_eq hI, ae_restrict_mem hUo.measurableSet,
    ae_restrict_of_ae hlamd, ae_restrict_of_ae hfI, ae_restrict_of_ae huniq]
    with y hvt hyU hlamy hIy huy
  refine ⟨fun a => ?_, fun i hi => ⟨(hIy i hi).2.1, (hIy i hi).2.2⟩, huy⟩
  have hloc : s2Aff p st a =ᶠ[𝓝 y] fun x => vecDot a (x - 0) -
      ∑ i ∈ I, lamAnn p st i x * vecDot a (x - cmpAnnBar p st i) := by
    filter_upwards [hUo.mem_nhds hyU] with x hx
    rw [s2Aff, sub_zero, cmpBp, cmp_finsum_lam_eq G hI hx]
  have hterm : ∀ i ∈ I, DifferentiableAt ℝ
      (fun x => lamAnn p st i x * vecDot a (x - cmpAnnBar p st i)) y := fun i hi =>
    (hlamy i hi).mul (cmp_differentiableAt_dot _ _ _)
  have hgrad : classicalGradient (s2Aff p st a) y =
      a - ∑ i ∈ I, (lamAnn p st i y • a +
        vecDot a (y - cmpAnnBar p st i) • dlam i y) := by
    have h1 : classicalGradient (s2Aff p st a) y = classicalGradient (fun x => vecDot a (x - 0) -
        ∑ i ∈ I, lamAnn p st i x * vecDot a (x - cmpAnnBar p st i)) y := by
      funext j
      change fderiv ℝ (s2Aff p st a) y (basisVec j) = _
      rw [hloc.fderiv_eq]
      rfl
    rw [h1, cmp_cgrad_sub (cmp_differentiableAt_dot _ _ _) (DifferentiableAt.fun_sum hterm),
      cmp_cgrad_dot, cmp_cgrad_sum I hterm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [cmp_cgrad_mul (hlamy i hi) (cmp_differentiableAt_dot _ _ _), cmp_cgrad_dot,
      (hIy i hi).1]
  have hpi := cmp_piAnn_eq G hI hyU
  have hdot : ∀ i : Label d, vecDot (a - V i.center) (y - cmpAnnBar p st i) =
      vecDot a (y - cmpAnnBar p st i) - vecDot (V i.center) (y - cmpAnnBar p st i) :=
    fun i => by simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∑ i ∈ I, lamAnn p st i y • a = (1 - piAnn p st y) • a := by
    rw [← Finset.sum_smul]
    congr 1
    linarith only [hpi]
  rw [hvt, hgrad]
  simp only [hdot, sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, smul_sub]
  module

/-- **The bound** `|Ṽ - ∇(a · y - B_a)| ≤ M₁ + 16 M₂`. -/
theorem S2bField.ae_bound (F : S2bField p st H S z0 dlam V) {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st (eBall (latticePoint z0) (6 * S))) :
    ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * S)),
      ∀ (a : Vec d) (M1 M2 : ℝ), 0 ≤ M2 → vecEuclideanNorm (V y - a) ≤ M1 →
        (∀ i ∈ I, vecEuclideanNorm (y - i.center) < 1.60 * i.radius →
          vecEuclideanNorm (a - V i.center) ≤ M2) →
        vecEuclideanNorm (cmpVtilde p st dlam S z0 V y - classicalGradient (s2Aff p st a) y) ≤
          M1 + 16 * M2 := by
  have G := F.geom
  have hIr : ∀ i ∈ I, i ∈ oldRoots p st := fun i hi => ((hI i).mp hi).1
  filter_upwards [F.ae_formula hI] with y ⟨hf, hfacts, huniq⟩ a M1 M2 hM2 hM1 hM2'
  rw [hf a]
  refine (vecEuclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hpi := G.pi_mem y
    rw [vecEuclideanNorm_smul, abs_of_nonneg hpi.1]
    exact (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) hpi.2).trans hM1
  · set f : Label d → Vec d := fun i =>
      vecDot (a - V i.center) (y - cmpAnnBar p st i) • dlam i y with hf'
    have hone : ∀ i ∈ I, vecEuclideanNorm (f i) ≤ 16 * M2 := by
      intro i hi
      by_cases h0 : dlam i y = 0
      · have : f i = 0 := by simp only [hf', h0, smul_zero]
        rw [this, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
        positivity
      have hr := (G.radius i (hIr i hi)).1
      have hy : vecEuclideanNorm (y - i.center) < 1.60 * i.radius := ((hfacts i hi).2 h0).2
      have h1 := abs_vecDot_sub_annBar_le G (hIr i hi) (a - V i.center) hy
      have h2 : |vecDot (a - V i.center) (y - cmpAnnBar p st i)| ≤ 3.2 * i.radius * M2 :=
        h1.trans (mul_le_mul_of_nonneg_left (hM2' i hi hy) (by positivity))
      rw [hf', vecEuclideanNorm_smul]
      refine (mul_le_mul h2 (hfacts i hi).1 (vecEuclideanNorm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    by_cases hex : ∃ i ∈ I, dlam i y ≠ 0
    · obtain ⟨i, hi, h0⟩ := hex
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => ?_]
      · exact hone i hi
      · have : dlam j y = 0 := by
          by_contra h
          exact hne (huniq j hj i hi h h0)
        simp only [this, smul_zero]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi => by simp only [hex i hi, smul_zero],
        (vecEuclideanNorm_eq_zero_iff).mpr rfl]
      positivity

/-- `Ṽ` is measurable. -/
theorem S2bField.aesm_vtilde (F : S2bField p st H S z0 dlam V) :
    AEStronglyMeasurable (cmpVtilde p st dlam S z0 V) volume := by
  have G := F.geom
  have hAfin := F.index
  have heq : cmpVtilde p st dlam S z0 V = fun y => piAnn p st y • V y -
      ∑ i ∈ hAfin.toFinset, vecDot (V i.center) (y - cmpAnnBar p st i) • dlam i y := by
    funext y
    unfold cmpVtilde
    rw [finsum_mem_eq_finite_toFinset_sum _ hAfin]
  rw [heq]
  refine (G.pi_continuous.smul F.cont).aestronglyMeasurable.sub
    (Finset.aestronglyMeasurable_fun_sum _ fun i hi => ?_)
  have hi' := (hAfin.mem_toFinset.mp hi).1
  have hdot : Continuous fun y : Vec d => vecDot (V i.center) (y - cmpAnnBar p st i) := by
    unfold vecDot
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp (continuous_id.sub continuous_const))
  have hdl : AEMeasurable (dlam i) volume := by
    refine AEMeasurable.of_eval fun j => ?_
    have h := ((F.weak i hi').1 j).aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  exact hdot.aestronglyMeasurable.smul hdl.aestronglyMeasurable

end IsotropicDrift.UpdateStage2b

end

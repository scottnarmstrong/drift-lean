/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Currents
public import IsotropicDrift.Proofs.UpdateCovariance.Patch

/-!
# The conditions of `d.update` are covariant (Section 11)

If `dat` satisfies `IsUpdateData` for a stage state, a realization and a mask, the moved witnesses
satisfy it for the moved state, realization and mask. The premises beyond the motion are the
domain conditions of the operators of Section 8 for the *original* witnesses: the lift data of the
annuli lie in the domain of `p.clearing`(i), and every hole at which a compact correction is taken
carries the setting `PatchCtx` of Lemma `l.patch`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-- The weak divergence respects a.e. classes of the current. -/
theorem isWeakDivergence_ae_congr {J J' : Vec d → Vec d} {D : Vec d → ℝ}
    (h : J =ᵐ[volume] J') (hJ : IsWeakDivergence J D) : IsWeakDivergence J' D := by
  obtain ⟨h1, h2, h3⟩ := hJ
  have h1' : LocallyIntegrable J' volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (h1.integrableOn_isCompact hK).congr (ae_restrict_of_ae h)
  refine ⟨h1', h2, fun φ hφ hc => ?_⟩
  rw [h3 φ hφ hc]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h] with y hy
  rw [hy]

variable {st st' : State d} {ω ω' : Realization d} (hM : g.Moved st st' ω ω')
  {p : ConstructionParams d} {n : ℕ} (hn : ∀ β ∈ st.labels, β.generation ≤ n)
  (Pm : Set (Vec d)) (hres : ∀ᵐ y ∂(volume : Measure (Vec d)),
    st'.residual ω' (p.S.m n) (g.T y) = matVecMul g.O (st.residual ω (p.S.m n) y))

include hM hn hres

theorem isSelectedHole_move (D : Hole d) :
    IsSelectedHole p n (g.T '' Pm) st' ω' (g.hole D) ↔ IsSelectedHole p n Pm st ω D := by
  unfold IsSelectedHole
  have h1 : g.hole D ∈ holes p st'.labels ↔ D ∈ holes p st.labels := by
    rw [hM.labels, g.hole_mem_holes hn]
  have h2 : Disjoint (g.hole D).carrier (g.T '' Pm) ↔ Disjoint D.carrier Pm :=
    disjoint_image_iff g.T.injective
  have h3 : (∀ᵐ x ∂volume.restrict (g.hole D).carrier, st'.residual ω' (p.S.m n) x = 0) ↔
      ∀ᵐ y ∂volume.restrict D.carrier, st.residual ω (p.S.m n) y = 0 := by
    rw [g.hole_carrier, g.ae_restrict_iff]
    have hr : ∀ᵐ y ∂volume.restrict D.carrier,
        (st'.residual ω' (p.S.m n) (g.T y) = 0 ↔ st.residual ω (p.S.m n) y = 0) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hres] with y hy
      rw [hy]
      constructor
      · intro h
        exact g.matVecMul_O_injective (h.trans g.matVecMul_O_zero.symm)
      · intro h
        rw [h, g.matVecMul_O_zero]
    constructor
    · intro h
      filter_upwards [h, hr] with y a b using b.mp a
    · intro h
      filter_upwards [h, hr] with y a b using b.mpr a
  have h4 : (∀ x ∈ (g.hole D).carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ st'.fields.rho x ∧
        st'.fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)) ↔
      ∀ x ∈ D.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ st.fields.rho x ∧
        st.fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α) := by
    rw [g.hole_carrier, forall_mem_image]
    simp only [hM.rho]
  rw [h1, h2, h3, h4]

theorem isPassingHole_move (D : Hole d) :
    IsPassingHole p n (g.T '' Pm) st' ω' (g.hole D) ↔ IsPassingHole p n Pm st ω D := by
  unfold IsPassingHole
  rw [g.isSelectedHole_move hM hn Pm hres, g.hole_rootRadius, g.hole_carrier]
  have h : vecAvgLpNorm (2 * d : ℕ) (g.T '' D.carrier)
        (fun x => st'.fields.rho x • deltaB p n ω' x) =
      vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) := by
    unfold vecAvgLpNorm
    rw [g.avgLpNorm_image]
    refine congrArg _ (funext fun y => ?_)
    change vecEuclideanNorm (st'.fields.rho (g.T y) • deltaB p n ω' (g.T y)) =
      vecEuclideanNorm (st.fields.rho y • deltaB p n ω y)
    rw [hM.rho, g.deltaB_move p hM.b, ← g.matVecMul_O_smul, g.norm_O]
  rw [h]

theorem selectedHoles_move :
    selectedHoles p n (g.T '' Pm) st' ω' = g.hole '' selectedHoles p n Pm st ω := by
  ext D
  obtain ⟨D, rfl⟩ := g.hole.surjective D
  rw [g.hole.injective.mem_set_image]
  exact g.isSelectedHole_move hM hn Pm hres D

theorem passingGen_move (k : ℕ) :
    {D | IsPassingHole p n (g.T '' Pm) st' ω' D ∧ holeGen p st'.labels D = k} =
      g.hole '' {D | IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = k} := by
  ext D
  obtain ⟨D, rfl⟩ := g.hole.surjective D
  rw [g.hole.injective.mem_set_image]
  simp only [mem_ofPred_eq]
  rw [g.isPassingHole_move hM hn Pm hres, hM.labels, g.holeGen_hole p hn]

variable (σ : ℝ) (dat : UpdateData d)

theorem chiLin_move (x : Vec d) :
    chiLin p (g.data dat) n σ (g.T '' Pm) st' ω' (g.T x) = chiLin p dat n σ Pm st ω x := by
  unfold chiLin
  refine congrArg _ (Finset.sum_congr rfl fun ν _ => ?_)
  rw [g.psiNu_move hM hn, g.selectedHoles_move hM hn Pm hres,
    finsum_mem_image g.hole.injective.injOn]
  refine congrArg _ (finsum_mem_congr rfl fun D _ => ?_)
  rw [g.data_lin, g.patch_w]

theorem rhoLin_move (x : Vec d) :
    rhoLin p (g.data dat) n σ (g.T '' Pm) st' ω' (g.T x) = rhoLin p dat n σ Pm st ω x := by
  unfold rhoLin
  rw [g.chiLin_move hM hn Pm hres, hM.rho]

variable {kit : Kit d} {κ : KitConstants d}
  (hL : LiftSpec κ p kit.lift) (hs : κ.Standing p)
  (hfix : IsFixedObstacleBalls p n (oldBalls p st.labels))
  (hlift : ∀ ν < nSub d, ∀ z : Fin d → ℤ,
    ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
      ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)))
  (hcount : ∀ (S : ℝ) (z : Fin d → ℤ), (annIndex p st S z).Countable)
  (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
    kit.mollifier x = kit.mollifier y)

include hL hs hfix hlift hcount hΦ

theorem hLin_move (x : Vec d) :
    hLin p kit (g.data dat) n σ (g.T '' Pm) st' ω' (g.T x) =
      g.O * hLin p kit dat n σ Pm st ω x * g.O.transpose := by
  unfold hLin
  rw [g.conj_add, g.conj_smul, g.chiLin_move hM hn Pm hres, hM.h, g.conj_sum]
  refine congrArg _ (Finset.sum_congr rfl fun ν hν => ?_)
  rw [g.conj_add, g.jjNu_move hM hn σ Pm dat hL hs hfix hlift hcount hΦ (Finset.mem_range.mp hν),
    g.selectedHoles_move hM hn Pm hres, finsum_mem_image g.hole.injective.injOn,
    g.conj_finsum]
  refine congrArg _ (finsum_congr fun D => ?_)
  rw [g.conj_finsum]
  refine finsum_congr fun _ => ?_
  rw [g.data_lin, g.patch_P]

variable (hG : ∀ D ∈ holes p st.labels, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
    PatchGeom κ p n (g.lab '' st.labels) tr (g.hole D))
  (hlin : ∀ D ∈ selectedHoles p n Pm st ω,
    PatchCtx κ p kit n st.labels 0 D (st.coeff ω))
  (hnl : ∀ k < n - 8, ∀ D, IsPassingHole p n Pm st ω D → holeGen p st.labels D = n - k →
    PatchCtx κ p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq k) (dat.hSeq k)))

include hG hlin hnl

/-- **The conditions of `d.update` are covariant**: the moved witnesses satisfy `IsUpdateData`
for the moved state, realization and mask. -/
theorem isUpdateData_move (h : IsUpdateData p kit dat n σ Pm st ω) :
    IsUpdateData p kit (g.data dat) n σ (g.T '' Pm) st' ω' := by
  obtain ⟨h0, hfLp, hdlam, hdeta, hsub, hrho0, hh0, hgen⟩ := h
  have huniv : g.T '' (univ : Set (Vec d)) = univ := g.image_univ
  have hcpt (K : Set (Vec d)) (hK : IsCompact K) :
      ∃ K₀, IsCompact K₀ ∧ g.T '' K₀ = K :=
    ⟨g.T.symm '' K, hK.image g.T.symm.continuous, g.T.toEquiv.image_symm_image K⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine g.ae_eq_of_T ?_
    filter_upwards [h0, hres] with y hy hr
    have hset : (g.T '' Pm ∪ holeUnion p st')ᶜ = g.T '' (Pm ∪ holeUnion p st)ᶜ := by
      rw [g.image_compl, image_union, g.holeUnion_move hM.labels hn]
    rw [g.data_f, hy, hset, g.vecIndicator_move (F := st.residual ω (p.S.m n)) (fun _ => hr)]
  · intro ν hν K hK
    obtain ⟨K₀, hK₀, rfl⟩ := hcpt K hK
    exact g.vecMemLp_move (g.data_f dat ν) (hfLp ν hν K₀ hK₀)
  · intro i hi
    obtain ⟨i, rfl⟩ := g.lab.surjective i
    rw [g.mem_oldRoots_move hM.labels hn] at hi
    have h1 := g.vecMemLp_move (g.data_dlam dat i) (hdlam i hi).1
    have h2 := g.hasWeakGradientOn_move (fun y => g.lamAnn_move (p := p) hM.labels hn i y)
      (g.data_dlam dat i) (hdlam i hi).2
    rw [huniv] at h1 h2
    exact ⟨h1, h2⟩
  · intro ν hν z
    obtain ⟨z, rfl⟩ := g.lat.surjective z
    have h1 := g.vecMemLp_move (g.data_deta dat ν z) (hdeta ν hν z).1
    have h2 := g.hasWeakGradientOn_move
      (fun y => g.etaPart_move hM.labels (substepScale p n (ν + 1)) z y)
      (g.data_deta dat ν z) (hdeta ν hν z).2
    rw [huniv] at h1 h2
    exact ⟨h1, h2⟩
  · intro ν hν
    obtain ⟨htr, hdiv, hdivLp, hcorr, hfnext⟩ := hsub ν hν
    have hJ := g.jNu_move hM hn σ Pm dat hL hs hfix hlift hcount hν
    set Jm : Vec d → Vec d := actVec g.O g.z (jNu p kit dat n σ Pm st ω ν) with hJm
    have hJmT (y : Vec d) : Jm (g.T y) = matVecMul g.O (jNu p kit dat n σ Pm st ω ν y) :=
      g.actVec_T _ _
    have hJe : Jm =ᵐ[volume] jNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν :=
      g.ae_eq_of_T (by
        filter_upwards [hJ] with y hy
        rw [hJmT, hy])
    refine ⟨fun z => ?_, ?_, fun K hK => ?_, fun D hD => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := g.lat.surjective z
      have hB : eBall (latticePoint (g.lat z)) (6 * substepScale p n (ν + 1)) =
          g.T '' eBall (latticePoint z) (6 * substepScale p n (ν + 1)) := by
        rw [g.image_eBall, g.latticePoint_lat]
      intro B
      refine ⟨?_, fun K hK hKB => ?_⟩
      · rw [show B = g.T '' eBall (latticePoint z) (6 * substepScale p n (ν + 1)) from hB]
        refine g.isDirichletSolution_move (fun y => ?_) (g.data_f dat ν) (fun _ => rfl)
          (fun _ => rfl) (fun _ => g.matVecMul_O_zero.symm) (g.data_phi dat ν z)
          (g.data_dphi dat ν z) (htr z).1
        rw [g.trialCoeff_move hM, g.transpose_conj]
      · obtain ⟨K₀, hK₀, rfl⟩ := hcpt K hK
        refine g.vecMemLp_move (g.data_dphi dat ν z) ((htr z).2 K₀ hK₀ ?_)
        have h : g.T '' K₀ ⊆ g.T '' eBall (latticePoint z) (6 * substepScale p n (ν + 1)) :=
          hB ▸ hKB
        exact (image_subset_image_iff g.T.injective).mp h
    · refine isWeakDivergence_ae_congr hJe ?_
      exact g.isWeakDivergence_move hJmT (g.data_divJ dat ν) hdiv
    · obtain ⟨K₀, hK₀, rfl⟩ := hcpt K hK
      refine ⟨fun i => ?_, g.memLp_move (g.data_divJ dat ν) (hdivLp K₀ hK₀).2⟩
      refine ((g.vecMemLp_move hJmT (hdivLp K₀ hK₀).1) i).ae_eq (ae_restrict_of_ae ?_)
      filter_upwards [hJe] with y hy
      rw [hy]
    · rw [g.selectedHoles_move hM hn Pm hres] at hD
      obtain ⟨D, hD, rfl⟩ := hD
      have hDH : D ∈ holes p st.labels := hD.1
      have hP := g.isPatchOut_move (c' := st'.coeff ω')
        (F' := gNu p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν)
        (v' := vLin p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D))
        (Dv' := dvLin p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D))
        (ξ' := xiLin p kit (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D))
        hn (g.coeff_move hM) (g.gNu_move hM hn σ Pm dat hL hs hfix hlift hcount hΦ hν)
        (g.vLin_move hM hn σ Pm dat ν D) (g.dvLin_move hM hn σ Pm dat ν D)
        (g.xiLin_move hM hn σ Pm dat hL hs hfix hlift hcount hν D) (hlin D hD)
        (hG D hDH 0 (Or.inl rfl)) (hcorr D hD)
      rw [hM.labels, g.data_lin]
      exact hP
    · refine g.ae_eq_of_T ?_
      filter_upwards [hfnext] with y hy
      have hset : (g.T '' Pm ∪ holeUnion p st')ᶜ = g.T '' (Pm ∪ holeUnion p st)ᶜ := by
        rw [g.image_compl, image_union, g.holeUnion_move hM.labels hn]
      rw [g.data_f, hy, hset]
      refine (g.vecIndicator_move (fun _ => ?_)).symm
      have hsum : (∑ᶠ z : Fin d → ℤ, etaPart st' (substepScale p n (ν + 1)) z (g.T y) *
            capTheta p (g.data dat) n σ (g.T '' Pm) st' ω' ν z) =
          ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z y *
            capTheta p dat n σ Pm st ω ν z := by
        rw [← finsum_comp_equiv g.lat]
        refine finsum_congr fun z => ?_
        rw [g.etaPart_move hM.labels, g.capTheta_move hM hn]
      have hE : (∑ᶠ D ∈ selectedHoles p n (g.T '' Pm) st' ω',
            ((g.data dat).lin ν D).E (g.T y)) =
          matVecMul g.O (∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E y) := by
        rw [g.selectedHoles_move hM hn Pm hres, finsum_mem_image g.hole.injective.injOn,
          g.matVecMul_O_finsum]
        refine finsum_congr fun D => ?_
        rw [g.matVecMul_O_finsum]
        refine finsum_congr fun _ => ?_
        rw [g.data_lin, g.patch_E]
      rw [hsum, g.data_f, g.gNu_move hM hn σ Pm dat hL hs hfix hlift hcount hΦ hν, hE,
        g.matVecMul_O_add, g.matVecMul_O_add, g.matVecMul_O_smul]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hrho0] with y hy
    rw [g.data_rhoSeq, g.rhoLin_move hM hn Pm hres, hy]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hh0] with y hy
    rw [g.data_hSeq, g.hLin_move hM hn Pm hres σ dat hL hs hfix hlift hcount hΦ, hy]
  · intro k hk
    obtain ⟨hD, hrhoS, hhS⟩ := hgen k hk
    have hPG := g.passingGen_move hM hn Pm hres (n - k)
    have hc (y : Vec d) : gaugedCoeff ω'.a ((g.data dat).rhoSeq k) ((g.data dat).hSeq k) (g.T y) =
        g.O * gaugedCoeff ω.a (dat.rhoSeq k) (dat.hSeq k) y * g.O.transpose := by
      unfold gaugedCoeff
      rw [hM.a, g.data_rhoSeq, g.data_hSeq, g.conj_sub, g.conj_smul]
    have hv (y : Vec d) : (g.data dat).rhoSeq k (g.T y) • deltaB p n ω' (g.T y) =
        matVecMul g.O (dat.rhoSeq k y • deltaB p n ω y) := by
      rw [g.data_rhoSeq, g.deltaB_move p hM.b, g.matVecMul_O_smul]
    intro PG c v
    refine ⟨fun D hDm => ?_, ?_, ?_⟩
    · have hDm' : D ∈ g.hole '' {D | IsPassingHole p n Pm st ω D ∧
          holeGen p st.labels D = n - k} := hPG ▸ hDm
      obtain ⟨D, hD0, rfl⟩ := hDm'
      obtain ⟨u, Du, hsol, hpatch⟩ := hD D hD0
      let u' : Vec d → ℝ := actScalar g.O g.z u
      let Du' : Vec d → Vec d := actVec g.O g.z Du
      have hu (y : Vec d) : u' (g.T y) = u y := g.actScalar_T _ _
      have hDu (y : Vec d) : Du' (g.T y) = matVecMul g.O (Du y) := g.actVec_T _ _
      have huv (y : Vec d) : (fun x => u' x • v x) (g.T y) =
          matVecMul g.O (u y • (dat.rhoSeq k y • deltaB p n ω y)) := by
        change u' (g.T y) • ((g.data dat).rhoSeq k (g.T y) • deltaB p n ω' (g.T y)) = _
        rw [hu, hv, g.matVecMul_O_smul (u y)]
      have hDH : D ∈ holes p st.labels := hD0.1.1.1
      refine ⟨u', Du', ?_, ?_⟩
      · have hB : eBall (g.hole D).rootCenter (1.8 * (g.hole D).rootRadius) =
            g.T '' eBall D.rootCenter (1.8 * D.rootRadius) := by
          rw [g.image_eBall]
          rfl
        rw [hB]
        refine g.isDirichletSolution_move (fun y => ?_) (fun y => ?_) (fun _ => rfl)
          (fun _ => rfl) (fun _ => g.matVecMul_O_zero.symm) hu hDu hsol
        · change (c (g.T y)).transpose = _
          rw [show c (g.T y) = _ from hc y, g.transpose_conj]
        · rw [g.hole_carrier]
          exact g.vecIndicator_move (F := fun x => u x • (dat.rhoSeq k x • deltaB p n ω x))
            (F' := fun x => u' x • v x) fun _ => huv y
      · have hP := g.isPatchOut_move (c' := c) (F' := fun x => u' x • v x)
          (v' := fun _ => 0) (Dv' := fun _ => 0) (ξ' := fun _ => 0) hn hc huv (fun _ => rfl)
          (fun _ => g.matVecMul_O_zero.symm)
          (Filter.Eventually.of_forall fun _ => g.matVecMul_O_zero.symm)
          (hnl k hk D hD0.1 hD0.2) (hG D hDH 2 (Or.inr rfl)) hpatch
        rw [hM.labels, g.data_nl]
        exact hP
    · refine g.ae_eq_of_T ?_
      filter_upwards [hrhoS] with y hy
      rw [g.data_rhoSeq, g.data_rhoSeq, hy]
      change _ = (∏ᶠ D ∈ {D | IsPassingHole p n (g.T '' Pm) st' ω' D ∧
        holeGen p st'.labels D = n - k}, (1 + ((g.data dat).nl k D).w (g.T y))) * _
      rw [hPG, finprod_mem_image g.hole.injective.injOn]
      refine congrArg (· * dat.rhoSeq k y) (finprod_mem_congr rfl fun D _ => ?_)
      rw [g.data_nl, g.patch_w]
    · refine g.ae_eq_of_T ?_
      filter_upwards [hhS] with y hy
      rw [g.data_hSeq, g.data_hSeq, hy]
      change _ = (∏ᶠ D ∈ {D | IsPassingHole p n (g.T '' Pm) st' ω' D ∧
          holeGen p st'.labels D = n - k}, (1 + ((g.data dat).nl k D).w (g.T y))) • _ +
        ∑ᶠ D ∈ {D | IsPassingHole p n (g.T '' Pm) st' ω' D ∧
          holeGen p st'.labels D = n - k}, ((g.data dat).nl k D).P (g.T y)
      rw [hPG, finprod_mem_image g.hole.injective.injOn,
        finsum_mem_image g.hole.injective.injOn, g.conj_add, g.conj_smul, g.conj_finsum]
      refine congrArg₂ (· + ·) ?_ (finsum_congr fun D => ?_)
      · refine congrArg (· • (g.O * dat.hSeq k y * g.O.transpose))
          (finprod_mem_congr rfl fun D _ => ?_)
        rw [g.data_nl, g.patch_w]
      · rw [g.conj_finsum]
        refine finsum_congr fun _ => ?_
        rw [g.data_nl, g.patch_P]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

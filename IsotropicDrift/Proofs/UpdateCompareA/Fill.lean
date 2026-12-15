/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Proofs.UpdateStage2.Defs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateStage2b.Components
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage3.Fill
import IsotropicDrift.Proofs.UpdateStage3.Convert
import IsotropicDrift.Proofs.UpdateStage3.ZeroOutside
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Tools
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The fill `ṽ` of `v = Ψ - Ψ_#` on all the components meeting `U` (Section 11)

`cmpA_fill`: the fill of `stage3_fill` applied to all labels of the components of `H(3.6)`
meeting `U = B_{6S}(z₀)`:
`ṽ ∈ H¹₀(U)`, `v - ṽ ∈ H¹₀(⋃ D_i)`, `ṽ = v` off `⋃ D_i`, `∇ṽ = 0` on `U ∩ H(3.20)`,
`‖∇ṽ‖_{L²(U)} ≤ (C^{n+1} + 1) ‖∇v‖_{L²(U ∖ H(3.20))}`, and an `H¹₀(U)` representative of `∇ṽ`
which is constant on every ball `B_β(3.20)`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- The labels of the components of `H(3.6)` meeting `U`. -/
private theorem cmpA_labels {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hH : IsAdmissibleHierarchy p.S n st.labels) {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ fillBalls st.labels 3.6, Bornology.IsBounded (comp st x)) :
    ∃ I : Set (Label d), I ⊆ st.labels ∧
      FillHypII p n I (eBall z R ∩ fillBalls I 3.6) ∧
      eBall z R ∩ fillBalls I 3.6 = testHoleSet st (eBall z R) ∧
      eBall z R ∩ fillBalls I 3.20 = eBall z R ∩ fillBalls st.labels 3.20 ∧
      ∀ γ ∈ st.labels, γ ∉ I →
        Disjoint (eBall γ.center (3.20 * (cRad d * γ.radius))) (eBall z R) := by
  set U := eBall z R with hU
  have hUb : Bornology.IsBounded U := UpdateStage2b.s2b_isBounded_window _ _
  have hUo : IsOpen U := UpdateStage2b.s2b_isOpen_window _ _
  have hfin := UpdateStage2b.s2b_finite_comps (p := p) hH hUb
  set I : Set (Label d) :=
    ⋃ x ∈ fillBalls st.labels 3.6 ∩ U, compLabels st x with hI
  have hIsub : I ⊆ st.labels := by
    refine iUnion₂_subset fun x _ β hβ => hβ.1
  have hmemI : ∀ x ∈ fillBalls st.labels 3.6 ∩ U, compLabels st x ⊆ I := fun x hx =>
    subset_biUnion_of_mem (u := fun x => compLabels st x) hx
  have hIfin : I.Finite := by
    have : I ⊆ ⋃ C ∈ UpdateStage2b.s2bComps st U,
        labelsInside st.labels 3.6 C := by
      refine iUnion₂_subset fun x hx β hβ => ?_
      exact mem_iUnion₂.mpr ⟨comp st x, UpdateStage2b.s2b_comp_mem hx.1 hx.2, hβ⟩
    refine (hfin.biUnion fun C hC => ?_).subset this
    obtain ⟨x, hx, rfl⟩ := hC
    exact UpdateStage2b.s2b_finite_compLabels hH (hb x hx.1)
  -- the union of the balls of `I`
  have hfill : ∀ y, y ∈ fillBalls I 3.6 ↔
      ∃ x ∈ fillBalls st.labels 3.6 ∩ U, y ∈ comp st x := by
    intro y
    constructor
    · intro hy
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
      obtain ⟨x, hx, hβx⟩ := mem_iUnion₂.mp hβ
      exact ⟨x, hx, hβx.2 hyβ⟩
    · rintro ⟨x, hx, hy⟩
      rw [← UpdateStage2b.s2b_fill_compLabels hH x] at hy
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨β, hmemI x hx hβ, hyβ⟩
  have hrad : ∀ β ∈ st.labels, 0 < cRad d * β.radius := fun β hβ =>
    Foundations.ConstitutiveCore.expanded_radius_pos hH hβ
  -- a ball `B_β(c)`, `c ≤ 3.6`, meeting `U` belongs to a label of `I`
  have hmeet : ∀ β ∈ st.labels, ∀ y ∈ U, y ∈ eBall β.center (3.6 * (cRad d * β.radius)) →
      β ∈ I := by
    intro β hβ y hyU hy
    have hy36 : y ∈ fillBalls st.labels 3.6 := mem_iUnion₂.mpr ⟨β, hβ, hy⟩
    refine hmemI y ⟨hy36, hyU⟩ ⟨hβ, ?_⟩
    have hBe : eBall β.center (3.6 * (cRad d * β.radius)) =
        euclideanBall β.center (3.6 * (cRad d * β.radius)) := by
      ext w
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt
        (mul_pos (by norm_num) (hrad β hβ))).symm
    have hc : IsPreconnected (eBall β.center (3.6 * (cRad d * β.radius))) := by
      rw [hBe]
      exact (isOpenBoundedConvexDomain_euclideanBall _
        (mul_pos (by norm_num) (hrad β hβ))).convex.isPreconnected
    refine hc.subset_connectedComponentIn hy fun w hw => ?_
    exact mem_iUnion₂.mpr ⟨β, hβ, hw⟩
  have hD : U ∩ fillBalls I 3.6 = testHoleSet st U := by
    rw [UpdateStage2b.s2b_testHoleSet_eq]
    ext y
    constructor
    · rintro ⟨hyU, hy⟩
      obtain ⟨x, -, hyx⟩ := (hfill y).mp hy
      exact ⟨hyU, UpdateStage2b.s2b_comp_subset st x hyx⟩
    · rintro ⟨hyU, hy⟩
      exact ⟨hyU, (hfill y).mpr ⟨y, ⟨hy, hyU⟩, UpdateStage2b.s2b_mem_comp_self hy⟩⟩
  have h32 : ∀ β ∈ st.labels, eBall β.center (3.20 * (cRad d * β.radius)) ⊆
      eBall β.center (3.6 * (cRad d * β.radius)) := fun β hβ w hw =>
    (show vecEuclideanNorm (w - β.center) < 3.20 * (cRad d * β.radius) from hw).trans
      (mul_lt_mul_of_pos_right (by norm_num) (hrad β hβ))
  refine ⟨I, hIsub, ⟨st.labels, hH, hIsub, hIfin, fun y hy => ?_, fun β hβ h => ?_,
    Or.inr ⟨U, ⟨hUo, Or.inr ⟨z, R, hR, rfl⟩⟩, rfl⟩⟩, hD, ?_, fun γ hγ hγI => ?_⟩
  · obtain ⟨x, hx, hyx⟩ := (hfill y).mp hy
    intro w hw
    have e : comp st y = comp st x := UpdateStage2b.s2b_comp_eq hyx
    exact (hfill w).mpr ⟨x, hx, e ▸ hw⟩
  · have hc : β.center ∈ eBall β.center (3.6 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_pos (by norm_num) (hrad β hβ)
    obtain ⟨x, hx, hcx⟩ := (hfill _).mp (h hc)
    refine hmemI x hx ⟨hβ, ?_⟩
    have hBe : eBall β.center (3.6 * (cRad d * β.radius)) =
        euclideanBall β.center (3.6 * (cRad d * β.radius)) := by
      ext w
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt
        (mul_pos (by norm_num) (hrad β hβ))).symm
    have hcon : IsPreconnected (eBall β.center (3.6 * (cRad d * β.radius))) := by
      rw [hBe]
      exact (isOpenBoundedConvexDomain_euclideanBall _
        (mul_pos (by norm_num) (hrad β hβ))).convex.isPreconnected
    have h1 := hcon.subset_connectedComponentIn hc
      (show _ ⊆ fillBalls st.labels 3.6 from fun w hw => mem_iUnion₂.mpr ⟨β, hβ, hw⟩)
    change _ ⊆ comp st β.center at h1
    rwa [UpdateStage2b.s2b_comp_eq hcx] at h1
  · apply Subset.antisymm
    · rintro y ⟨hyU, hy⟩
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
      exact ⟨hyU, mem_iUnion₂.mpr ⟨β, hIsub hβ, hyβ⟩⟩
    · rintro y ⟨hyU, hy⟩
      obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
      exact ⟨hyU, mem_iUnion₂.mpr ⟨β, hmeet β hβ y hyU (h32 β hβ hyβ), hyβ⟩⟩
  · exact disjoint_left.mpr fun y hy hyU => hγI (hmeet γ hγ y hyU (h32 γ hγ hy))

/-- **The fill of `v` on all the components** (Section 11). -/
theorem cmpA_fill {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n : ℕ}
    {st : State d} (hstand : κ.Standing p) (hspec : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ fillBalls st.labels 3.6, Bornology.IsBounded (comp st x))
    {v : Vec d → ℝ} {Dv : Vec d → Vec d} (hv : IsW10pIn 2 (eBall z R) v Dv) :
    ∃ (vt : Vec d → ℝ) (Dvt : Vec d → Vec d),
      IsW10pIn 2 (eBall z R) vt Dvt ∧
      IsW10pIn 2 (testHoleSet st (eBall z R)) (fun x => v x - vt x) (fun x => Dv x - Dvt x) ∧
      (∀ᵐ x ∂volume.restrict (eBall z R \ testHoleSet st (eBall z R)),
        vt x = v x ∧ Dvt x = Dv x) ∧
      (∀ᵐ x ∂volume.restrict (eBall z R ∩ fillBalls st.labels 3.20), Dvt x = 0) ∧
      Real.sqrt (∫ x in eBall z R, vecNormSq (Dvt x)) ≤ (κ.C ^ (n + 1) + 1) *
        Real.sqrt (∫ x in eBall z R \ fillBalls st.labels 3.20, vecNormSq (Dv x)) ∧
      ∃ w : H10Function (eBall z R), (∀ᵐ x ∂volume.restrict (eBall z R), w.grad x = Dvt x) ∧
        ∀ γ ∈ st.labels, ∃ c : ℝ, ∀ᵐ x ∂volume,
          x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → w.toFun x = c := by
  set U := eBall z R with hU
  have hUo : IsOpen U := UpdateStage2b.s2b_isOpen_window _ _
  obtain ⟨I, hIsub, hHyp, hD, h320, hout⟩ := cmpA_labels (p := p) hH hR hb
  rw [← hU] at hHyp hD h320 hout
  obtain ⟨v0, hv0, hv0f, hv0g⟩ := UpdateStage3.stage3_h10_of_isW10pIn_zero hUo hv
  obtain ⟨vt, Dvt, hvt, hoff, -, hdiff, hzero, hconst, hnorm⟩ :=
    UpdateStage3.stage3_fill hstand hspec ⟨hUo, Or.inr ⟨z, R, hR, rfl⟩⟩ hHyp rfl v0 hv0
  rw [hD] at hdiff hoff
  set T := testHoleSet st U with hT
  have hTo : IsOpen T := UpdateStage2b.s2b_isOpen_testHoleSet hUo
  have hTU : T ⊆ U := UpdateStage2b.s2b_testHoleSet_subset st U
  have hfT : v0.toFun =ᵐ[volume.restrict T] v :=
    ae_restrict_of_ae_restrict_of_subset hTU hv0f
  have hgT : v0.grad =ᵐ[volume.restrict T] Dv :=
    ae_restrict_of_ae_restrict_of_subset hTU hv0g
  have hdiff' : IsW10pIn 2 T (fun x => v x - vt x) (fun x => Dv x - Dvt x) := by
    refine UpdateStage3.stage3_isW10pIn_congr hdiff ?_ ?_
    · filter_upwards [hfT] with x hx
      rw [hx]
    · filter_upwards [hgT] with x hx
      rw [hx]
  have hoff' : ∀ᵐ x ∂volume.restrict (U \ T), vt x = v x ∧ Dvt x = Dv x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hv0f,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hv0g,
      ae_restrict_mem (hUo.measurableSet.diff hTo.measurableSet)] with x h1 h2 hx
    exact ⟨(hoff x hx.2).1.trans h1, (hoff x hx.2).2.trans h2⟩
  have hzero' : ∀ᵐ x ∂volume.restrict (U ∩ fillBalls st.labels 3.20), Dvt x = 0 := by
    rw [← h320]
    exact hzero
  have hset : U \ fillBalls I 3.20 = U \ fillBalls st.labels 3.20 := by
    rw [← sdiff_self_inter, h320, sdiff_self_inter]
  have hsub : U \ fillBalls st.labels 3.20 ⊆ U := sdiff_subset
  have hDvm : VecMemLp 2 U Dv := UpdateStage3.stage3_vecMemLp_of_isW10pIn hv
  have hbound : Real.sqrt (∫ x in U, vecNormSq (Dvt x)) ≤ (κ.C ^ (n + 1) + 1) *
      Real.sqrt (∫ x in U \ fillBalls st.labels 3.20, vecNormSq (Dv x)) := by
    have hC : (0 : ℝ) ≤ κ.C ^ (n + 1) + 1 :=
      add_nonneg (pow_nonneg (zero_le_one.trans κ.one_le_C) _) zero_le_one
    refine UpdateStage3.stage3_fill_real (UpdateStage3.stage3_vecMemLp_of_isW10pIn hvt)
      (fun i => (hDvm i).mono_measure (Measure.restrict_mono_set _ hsub)) hC ?_
    refine hnorm.trans (le_of_eq ?_)
    congr 1
    rw [hset]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv0g] with x hx
    rw [hx]
  obtain ⟨w, hw0, hwf, hwg⟩ := UpdateStage3.stage3_h10_of_isW10pIn_zero hUo hvt
  refine ⟨vt, Dvt, hvt, hdiff', hoff', hzero', hbound, w, hwg, fun γ hγ => ?_⟩
  -- `ṽ` vanishes off `U`
  have hvtout : ∀ x, x ∉ U → vt x = 0 := fun x hx => by
    rw [(hoff x fun h => hx (hTU h)).1, (hv0 x hx).1]
  have hwvt : ∀ᵐ x ∂volume, w.toFun x = vt x := by
    filter_upwards [(ae_restrict_iff' hUo.measurableSet).mp hwf] with x hx
    by_cases hxU : x ∈ U
    · exact hx hxU
    · rw [(hw0 x hxU).1, hvtout x hxU]
  by_cases hγI : γ ∈ I
  · obtain ⟨c, hc⟩ := hconst γ hγI
    refine ⟨c, ?_⟩
    filter_upwards [hc, hwvt] with x h1 h2 hx
    rw [h2, h1 hx]
  · refine ⟨0, ae_of_all _ fun x hx => ?_⟩
    exact (hw0 x (disjoint_left.mp (hout γ hγ hγI) hx)).1

end IsotropicDrift.UpdateCompareA

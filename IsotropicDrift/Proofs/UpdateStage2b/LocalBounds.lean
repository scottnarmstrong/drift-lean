/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.Assembly
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.UpdateStage2.WholeCells
import IsotropicDrift.Proofs.UpdateStage2.WholePointwise
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.UpdateStage2.AnnularBounds
import IsotropicDrift.Proofs.UpdateStage2.Decomp
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateCompetitor.Cells
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SweepCore.DisjointLp

/-!
# The local errors (Section 11)

The `L²` bounds over `⋃ D_i ∖ Z` of `∇d_i + k_i` (`s2b_X_whole`, `s2b_X_strip`: components
missing and meeting `Σ_H`), with explicit constants in terms of the data of the cells.  The
bounds of `k_i` are in `KBounds.lean`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ} {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {dlam : Label d → Vec d → Vec d}
  {V : Vec d → Vec d} {π : Vec d → ℝ} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du : (Fin d → ℤ) → Vec d → Vec d} {A : Vec d → Mat d} {Z : Set (Vec d)}

open scoped Classical in
/-- The union of the `D_i ∖ Z` over the components whose part in `U` misses `Σ_H`. -/
@[expose] noncomputable def s2bWholeSet (p : ConstructionParams d) (st : State d) (n : ℕ)
    (U Pm Z : Set (Vec d)) : Set (Vec d) :=
  (⋃ C ∈ {C ∈ s2bComps st U | Disjoint (U ∩ C) (cmpSigmaH U Pm (p.rShifted (n + 1)))},
    U ∩ C) \ Z

open scoped Classical in
/-- The union of the `D_i ∖ Z` over the components meeting `Σ_H`. -/
@[expose] noncomputable def s2bStripSet (p : ConstructionParams d) (st : State d) (n : ℕ)
    (U Pm Z : Set (Vec d)) : Set (Vec d) :=
  (⋃ C ∈ {C ∈ s2bComps st U | ¬Disjoint (U ∩ C) (cmpSigmaH U Pm (p.rShifted (n + 1)))},
    U ∩ C) \ Z

theorem s2b_whole_union_strip (U : Set (Vec d)) :
    s2bWholeSet p st n U Pm Z ∪ s2bStripSet p st n U Pm Z = testHoleSet st U \ Z := by
  unfold s2bWholeSet s2bStripSet
  rw [← union_sdiff_distrib]
  congr 1
  rw [s2b_testHoleSet_eq_iUnion]
  ext y
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨C, hC, hy⟩ | ⟨C, hC, hy⟩)
    · exact ⟨⟨C, hC.1⟩, hy⟩
    · exact ⟨⟨C, hC.1⟩, hy⟩
  · rintro ⟨C, hy⟩
    by_cases h : Disjoint (U ∩ (C : Set (Vec d))) (cmpSigmaH U Pm (p.rShifted (n + 1)))
    · exact Or.inl ⟨C, ⟨C.2, h⟩, hy⟩
    · exact Or.inr ⟨C, ⟨C.2, h⟩, hy⟩

private theorem s2b_measurable_sets (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    {U : Set (Vec d)} (hU : IsOpen U) (Q : Set (Set (Vec d))) (hQ : Q ⊆ s2bComps st U) :
    MeasurableSet ((⋃ C ∈ Q, U ∩ C) \ Z) :=
  (isOpen_biUnion fun _ hC => hU.inter (s2b_isOpen_of_mem (hQ hC))).measurableSet.diff
    D.obstacle_meas

/-- A point of the whole (strip) set lies in a component of the corresponding kind, and its root
satisfies the same predicate. -/
theorem s2b_mem_wholeSet {U : Set (Vec d)} {y : Vec d} (hy : y ∈ s2bWholeSet p st n U Pm Z) :
    y ∈ testHoleSet st U ∧ y ∈ U ∧ y ∉ Z ∧
      s2bRoot U (comp st y) ∈ fillBalls st.labels 3.6 ∧ s2bRoot U (comp st y) ∈ U ∧
      comp st (s2bRoot U (comp st y)) = comp st y ∧ y ∈ comp st y ∧
      s2Whole st U Pm (p.rShifted (n + 1)) (s2bRoot U (comp st y)) := by
  obtain ⟨hy1, hyZ⟩ := hy
  obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hy1
  have hcomp : comp st y = C := s2b_eq_comp_of_mem hC.1 hyC.2
  obtain ⟨h1, h2, h3⟩ := s2bRoot_spec hC.1
  rw [hcomp]
  refine ⟨s2b_piece_subset hC.1 hyC, hyC.1, hyZ, h1, h2, h3, hyC.2, ?_⟩
  unfold s2Whole
  rw [h3]
  exact hC.2

theorem s2b_mem_stripSet {U : Set (Vec d)} {y : Vec d} (hy : y ∈ s2bStripSet p st n U Pm Z) :
    y ∈ testHoleSet st U ∧ y ∈ U ∧ y ∉ Z ∧
      comp st y ∈ s2bComps st U ∧
      ¬Disjoint (U ∩ comp st y) (cmpSigmaH U Pm (p.rShifted (n + 1))) ∧ y ∈ comp st y ∧
      ¬s2Whole st U Pm (p.rShifted (n + 1)) (s2bRoot U (comp st y)) := by
  obtain ⟨hy1, hyZ⟩ := hy
  obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hy1
  have hcomp : comp st y = C := s2b_eq_comp_of_mem hC.1 hyC.2
  obtain ⟨-, -, h3⟩ := s2bRoot_spec hC.1
  rw [hcomp]
  refine ⟨s2b_piece_subset hC.1 hyC, hyC.1, hyZ, hC.1, hC.2, hyC.2, ?_⟩
  unfold s2Whole
  rw [h3]
  exact hC.2

private theorem s2b_cgrad_cellWeight_le {C H : ℝ} {xW y : Vec d}
    (h : ‖fderiv ℝ (cmpCellWeight π H xW) y‖ ≤ C / H) :
    vecEuclideanNorm (classicalGradient (cmpCellWeight π H xW) y) ≤
      Real.sqrt d * (C / H) := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h0 : 0 ≤ C / H := (norm_nonneg _).trans h
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
  have hb : ‖(basisVec j : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [basisVec, Pi.single_apply]
    split_ifs <;> simp
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul h hb (norm_nonneg _) h0).trans_eq (mul_one _))

private theorem s2b_cgrad_cellWeight_zero (hπ : PartitionSpec π) {H : ℝ} (hH : 0 < H)
    {xW y : Vec d} (hy : y ∉ cube xW (1.5 * H)) :
    classicalGradient (cmpCellWeight π H xW) y = 0 := by
  have h : y ∉ tsupport (cmpCellWeight π H xW) := by
    intro hy'
    have := tsupport_cmpCellWeight_subset hπ hH xW hy'
    exact hy (cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp this i).trans_le
      (by linarith only [hH]))
  funext j
  change fderiv ℝ (cmpCellWeight π H xW) y (basisVec j) = 0
  rw [fderiv_of_notMem_tsupport ℝ h, zero_apply]

/-- The data of the local bounds: bounds on the profile, on `F` and on the cells
(`e.upd.energy`, `e.upd.H`), the root radii, and the components in `Σ_H^+`. -/
structure S2bCellBounds (p : ConstructionParams d) (st : State d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) (π : Vec d → ℝ) (F : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (Cπ Cπ1 M L CE κ' b : ℝ) : Prop where
  partition : PartitionSpec π
  profile : ∀ x, |π x| ≤ Cπ
  weight_lip : ∀ H : ℝ, 0 < H → ∀ xW : Vec d, EucLip (Cπ1 / H) (cmpCellWeight π H xW)
  weight_grad : ∀ H : ℝ, 0 < H → ∀ xW y : Vec d,
    ‖fderiv ℝ (cmpCellWeight π H xW) y‖ ≤ Cπ1 / H
  const_nonneg : 0 ≤ Cπ ∧ 0 ≤ Cπ1 ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ CE ∧ 0 ≤ κ' ∧ 0 ≤ b
  field_bound : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
    vecEuclideanNorm (F y) ≤ M
  field_holder : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
    ∀ y' ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y - F y') ≤ L * Real.sqrt (vecEuclideanNorm (y - y'))
  radius : ∀ i ∈ oldRoots p st, i.radius ≤ b
  energy : ∀ k ∈ cmpCells p n ν z z0 Pm,
    vecLpNorm 2 (cube (cellCenter p n z k) (3 / 2 * p.rShifted (n + 1)))
        (vecIndicator (Vext p st.labels) (Du k)) ≤
      ENNReal.ofReal (CE * vecEuclideanNorm
        (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
          Real.sqrt (p.rShifted (n + 1) ^ d))
  affine : ∀ k ∈ cmpCells p n ν z z0 Pm,
    avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
        (fun x => |u k x - vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
      ENNReal.ofReal (κ' * p.rShifted (n + 1) *
        vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))

variable {F : Vec d → Vec d} {Cπ Cπ1 M L CE κ' b : ℝ}

private theorem s2b_slope_le (Q : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1 M L CE κ' b)
    (hH : 0 < p.rShifted (n + 1)) {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) :
    vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ M := by
  have hQU : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) := fun w hw =>
    cube_cmpCells_subset p n ν z z0 Pm hk (cmp_mem_cube.mpr fun i =>
      (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH]))
  have h := cmp_slope_near (a := 0) (cmp_continuousOn_of_sqrt Q.field_holder) Q.field_bound hH hQU
    (M := M) fun x hx => by
      rw [sub_zero]
      exact Q.field_bound x (hQU hx)
  rwa [sub_zero] at h

/-- **The engine over a region** `E ⊆ U ∖ Z`, with the cells `K` and the region `Bs` containing
the cubes `3W/2`, `W ∈ K`. -/
private theorem s2b_region_bound (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Q : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1 M L CE κ' b)
    (hZ : Z = closure (oldObstacle p st.labels))
    (K : Finset (Fin d → ℤ)) (hK : ∀ k ∈ K, k ∈ cmpCells p n ν z z0 Pm)
    (E Bs : Set (Vec d)) (hE : MeasurableSet E) (hEZ : ∀ y ∈ E, y ∉ Z)
    (hEU : E ⊆ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hBs : Bornology.IsBounded Bs)
    (hsub : ∀ k ∈ K, cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆ Bs)
    (G : Vec d → Vec d) (hG : AEMeasurable G (volume.restrict E)) {e1 eR c2 c3 : ℝ}
    (hpt : ∀ᵐ y ∂volume.restrict E, vecNormSq (G y) ≤
      4 * (e1 ^ 2 + eR ^ 2 +
        2 ^ d * c2 ^ 2 * ∑ k ∈ K,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        2 ^ d * c3 ^ 2 * ∑ k ∈ K,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => cmpT p st (u k)
              (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2) y)) :
    vecLpNorm 2 E G ≤ ENNReal.ofReal (Real.sqrt (
      4 * (e1 ^ 2 + eR ^ 2) * (volume E).toReal +
      4 * (2 ^ d * c2 ^ 2 * (CE ^ 2 * (2 ^ d * M ^ 2 * (volume Bs).toReal))) +
      4 * (2 ^ d * c3 ^ 2 * (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * p.rShifted (n + 1) ^ 2 +
        (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) * (2 ^ d * M ^ 2 * (volume Bs).toReal))))) := by
  have hH : 0 < p.rShifted (n + 1) := D.field.side_pos
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  have hEfin : volume E < ⊤ := (hUb.subset hEU).measure_lt_top
  have hEV : E ⊆ Vext p st.labels := by
    intro y hy
    have h := hEZ y hy
    rw [hZ] at h
    exact h
  obtain ⟨I, hI⟩ := D.field.exists_roots
  have hcubeU : ∀ k ∈ K, cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆ U := by
    intro k hk w hw
    exact cube_cmpCells_subset p n ν z z0 Pm (hK k hk) (cmp_mem_cube.mpr fun i =>
      (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH]))
  obtain ⟨-, -, hM, -, hCE, hκ, hb⟩ := Q.const_nonneg
  refine whole_L2_abstract K (latticePoint z) hH u Du
    (fun k => cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
    (fun k y => cmpBp p st (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y)
    (Vext p st.labels) E Bs hE hEV hEfin hBs G
    ((measurable_vecEuclideanNorm.comp_aemeasurable hG).aestronglyMeasurable)
    (CE := CE) (κ' := κ') (b := b) (B0 := M) hCE hκ ?_ hsub
    (fun k hk => s2b_slope_le Q hH (hK k hk)) (fun k hk => ?_) (fun k hk => Q.affine k (hK k hk))
    (fun k hk => ?_) (fun k hk y hy => ?_) (fun k hk => ?_)
  · filter_upwards [hpt] with y hy
    exact_mod_cast hy
  · have h := Q.energy k (hK k hk)
    rw [show (3 / 2 : ℝ) * p.rShifted (n + 1) = 1.5 * p.rShifted (n + 1) by norm_num] at h
    exact h
  · have h := (D.cells k (hK k hk)).1.aestronglyMeasurable
    refine h.mono_measure (Measure.restrict_mono (fun w hw => ?_) le_rfl)
    exact cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH])
  · exact cmpBp_abs_le D.field.geom hI hb Q.radius _ (hcubeU k hk hy)
  · set q := cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) with hq
    have haff := s2b_aff_bLip D.field.geom hUb (hcubeU k hk) q
    obtain ⟨K', hK', hlip⟩ := haff.lip
    have hcont : ContinuousOn (s2Aff p st q)
        (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))) := by
      refine LipschitzOnWith.continuousOn (K := Real.toNNReal K') ?_
      refine LipschitzOnWith.of_dist_le_mul fun a ha c hc => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK']
      exact hlip a ha c hc
    have hQm : MeasurableSet (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))) :=
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    have hdot : Continuous fun y : Vec d => vecDot q y := by
      unfold vecDot
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have e : (fun y => cmpBp p st q y) = fun y => vecDot q y - s2Aff p st q y := by
      funext y
      unfold s2Aff
      ring
    change AEStronglyMeasurable (fun y => cmpBp p st q y) _
    rw [e]
    exact hdot.aestronglyMeasurable.sub (hcont.aestronglyMeasurable hQm)

/-- **`‖∇d + k‖` on the components missing `Σ_H`** (Section 11). -/
theorem s2b_X_whole (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Q : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1 M L CE κ' b)
    (hZ : Z = closure (oldObstacle p st.labels))
    (DΨ0 : Vec d → Vec d)
    {diam eR : ℝ}
    (hdiam : ∀ x ∈ fillBalls st.labels 3.6, ∀ y ∈ comp st x, ∀ w ∈ comp st x,
      vecEuclideanNorm (y - w) ≤ diam)
    (hR : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1)) →
      vecEuclideanNorm (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
        DΨ0 y - F y - cmpCellSum p st π n ν z z0 Pm F u Du y) ≤ eR)
    (hXm : AEMeasurable (fun y => s2DD p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) DΨ0 V Du
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y +
      s2Ki p st π n ν z z0 Pm (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y)
      (volume.restrict (s2bWholeSet p st n
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm Z))) :
    vecLpNorm 2 (s2bWholeSet p st n (eBall (latticePoint z0)
        (6 * substepScale p n (ν + 1))) Pm Z)
      (fun y => s2DD p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) DΨ0 V Du
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y +
      s2Ki p st π n ν z z0 Pm (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y) ≤
    ENNReal.ofReal (Real.sqrt (
      4 * ((2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * p.rShifted (n + 1))))) ^ 2 +
          eR ^ 2) *
        (volume (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal +
      4 * (2 ^ d * (Cπ1 / p.rShifted (n + 1) * diam) ^ 2 * (CE ^ 2 * (2 ^ d * M ^ 2 *
        (volume (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal))) +
      4 * (2 ^ d * (Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ^ 2 *
        (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * p.rShifted (n + 1) ^ 2 +
          (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) * (2 ^ d * M ^ 2 *
          (volume (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal))))) := by
  classical
  have hH : 0 < p.rShifted (n + 1) := D.field.side_pos
  have hd : 0 < d := by
    have := D.dim
    omega
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  set E := s2bWholeSet p st n U Pm Z with hE
  have hEm : MeasurableSet E := s2b_measurable_sets D hUo _ (sep_subset _ _)
  have hEU : E ⊆ U := fun y hy => (s2b_mem_wholeSet hy).2.1
  have hfin := finite_cmpCells p n ν z z0 Pm
  have hpt : ∀ᵐ y ∂volume.restrict E, vecNormSq (s2DD p st π n ν z z0 Pm U DΨ0
        V Du (s2bRoot U (comp st y)) y + s2Ki p st π n ν z z0 Pm U dlam
        (substepScale p n (ν + 1)) V (s2bRoot U (comp st y)) y) ≤
      4 * ((2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * p.rShifted (n + 1))))) ^ 2 +
          eR ^ 2 +
        2 ^ d * (Cπ1 / p.rShifted (n + 1) * diam) ^ 2 * ∑ k ∈ hfin.toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        2 ^ d * (Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ^ 2 * ∑ k ∈ hfin.toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => cmpT p st (u k)
              (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2) y) := by
    filter_upwards [ae_restrict_mem hEm, ae_restrict_of_ae_restrict_of_subset hEU hR]
      with y hyE hRy
    obtain ⟨-, hyU, -, hx, hxU, hxc, hyc, hw⟩ := s2b_mem_wholeSet hyE
    set x := s2bRoot U (comp st y) with hxdef
    have hdisj : Disjoint (U ∩ comp st x) (cmpSigmaH U Pm (p.rShifted (n + 1))) := hw
    rw [hxc] at hdisj
    have hySig : y ∉ cmpSigmaH U Pm (p.rShifted (n + 1)) :=
      disjoint_left.mp hdisj ⟨hyU, hyc⟩
    rw [s2DD_add_s2Ki, ite_eq_left hw]
    have hyx : y ∈ comp st x := hxc ▸ hyc
    have hxx : x ∈ comp st x := s2b_mem_comp_self hx
    refine whole_pointwise p st π n ν z z0 Pm F V DΨ0 dlam
      (substepScale p n (ν + 1)) u Du x y
      (e1 := 2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * p.rShifted (n + 1)))))
      (eR := eR) (c2 := Cπ1 / p.rShifted (n + 1) * diam)
      (c3 := Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ?_ (hRy hySig) (fun k _ => ?_)
      (fun k _ hne => ?_) (fun k _ => ?_) (fun k _ hk => ?_)
    · exact frozen_field_bound hd Q.partition Q.profile p n ν z z0 Pm Q.const_nonneg.2.2.2.1
        Q.field_bound Q.field_holder hyU hySig
    · have h := Q.weight_lip _ hH (cellCenter p n z k) y x
      refine h.trans (mul_le_mul_of_nonneg_left (hdiam x hx y hyx x hxx)
        (div_nonneg Q.const_nonneg.2.1 hH.le))
    · by_cases hy0 : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y = 0
      · have hx0 : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x ≠ 0 := by
          intro h
          exact hne (hy0.trans h.symm)
        have hsub := ((D.whole x hx ⟨x, hxU, hxx⟩ hw).2 k ⟨x, hxx, hx0⟩).1
        exact hsub hyx
      · have h := mem_cube_of_cmpCellWeight_ne_zero Q.partition hH hy0
        exact cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h i).trans_le (by linarith only [hH])
    · exact s2b_cgrad_cellWeight_le (Q.weight_grad _ hH _ _)
    · exact s2b_cgrad_cellWeight_zero Q.partition hH hk
  have h := s2b_region_bound D Q hZ hfin.toFinset (fun k hk => hfin.mem_toFinset.mp hk) E U hEm
    (fun y hy => (s2b_mem_wholeSet hy).2.2.1) hEU hUb
    (fun k hk w hw => cube_cmpCells_subset p n ν z z0 Pm (hfin.mem_toFinset.mp hk)
      (cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH])))
    _ hXm hpt
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  have hvol : (volume E).toReal ≤ (volume U).toReal :=
    ENNReal.toReal_mono hUb.measure_lt_top.ne (measure_mono hEU)
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvol ?_) le_rfl) le_rfl
  positivity

/-- **`‖∇d + k‖` on the components meeting `Σ_H`** (Section 11). -/
theorem s2b_X_strip (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A Z)
    (Q : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1 M L CE κ' b)
    (hZ : Z = closure (oldObstacle p st.labels))
    (DΨ0 : Vec d → Vec d)
    {eR : ℝ}
    (hstrip : ∀ C ∈ s2bComps st (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      ¬Disjoint (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) ∩ C)
        (cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1))) →
      C ⊆ cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∧
      ∀ xW : Vec d, (cube xW (2 * p.rShifted (n + 1)) ∩ C).Nonempty →
        cube xW (2 * p.rShifted (n + 1)) ⊆
          cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
            (p.rShifted (n + 1)))
    (hR : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      vecEuclideanNorm (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
        DΨ0 y - F y - cmpCellSum p st π n ν z z0 Pm F u Du y) ≤ eR)
    (hXm : AEMeasurable (fun y => s2DD p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) DΨ0 V Du
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y +
      s2Ki p st π n ν z z0 Pm (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y)
      (volume.restrict (s2bStripSet p st n
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm Z))) :
    vecLpNorm 2 (s2bStripSet p st n (eBall (latticePoint z0)
        (6 * substepScale p n (ν + 1))) Pm Z)
      (fun y => s2DD p st π n ν z z0 Pm
        (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) DΨ0 V Du
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y +
      s2Ki p st π n ν z z0 Pm (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) dlam
        (substepScale p n (ν + 1)) V
        (s2bRoot (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) (comp st y)) y) ≤
    ENNReal.ofReal (Real.sqrt (
      4 * (((1 + 2 ^ d * Cπ) * M) ^ 2 + eR ^ 2) *
        (volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∩
            eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal +
      4 * (2 ^ d * Cπ ^ 2 * (CE ^ 2 * (2 ^ d * M ^ 2 *
        (volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∩
            eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal))) +
      4 * (2 ^ d * (Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ^ 2 *
        (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * p.rShifted (n + 1) ^ 2 +
          (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) * (2 ^ d * M ^ 2 *
          (volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∩
            eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))).toReal))))) := by
  classical
  have hH : 0 < p.rShifted (n + 1) := D.field.side_pos
  have hd : 0 < d := by
    have := D.dim
    omega
  set U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) with hU
  have hUo : IsOpen U := s2b_isOpen_window _ _
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  set E := s2bStripSet p st n U Pm Z with hE
  set Bs := cmpSigmaHPlus U Pm (p.rShifted (n + 1)) ∩ U with hBsdef
  have hEm : MeasurableSet E := s2b_measurable_sets D hUo _ (sep_subset _ _)
  have hEU : E ⊆ U := fun y hy => (s2b_mem_stripSet hy).2.1
  have hBsb : Bornology.IsBounded Bs := hUb.subset inter_subset_right
  have hEBs : E ⊆ Bs := by
    intro y hy
    obtain ⟨-, hyU, -, hC, hnd, hyc, -⟩ := s2b_mem_stripSet hy
    exact ⟨(hstrip _ hC hnd).1 hyc, hyU⟩
  have hfin := finite_cmpCells p n ν z z0 Pm
  set J := hfin.toFinset.filter fun k =>
    (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ∩ E).Nonempty with hJ
  have hJc : ∀ k ∈ J, k ∈ cmpCells p n ν z z0 Pm := fun k hk =>
    hfin.mem_toFinset.mp (Finset.mem_filter.mp hk).1
  have hsub : ∀ k ∈ J, cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆ Bs := by
    intro k hk w hw
    obtain ⟨y, hyQ, hyE⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨-, -, -, hC, hnd, hyc, -⟩ := s2b_mem_stripSet hyE
    have h2 : ∀ v ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
        v ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) := fun v hv =>
      cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp hv i).trans_le (by linarith only [hH])
    refine ⟨(hstrip _ hC hnd).2 (cellCenter p n z k) ⟨y, h2 y hyQ, hyc⟩ (h2 w hw), ?_⟩
    exact cube_cmpCells_subset p n ν z z0 Pm (hJc k hk) (h2 w hw)
  have hpt : ∀ᵐ y ∂volume.restrict E, vecNormSq (s2DD p st π n ν z z0 Pm U DΨ0
        V Du (s2bRoot U (comp st y)) y + s2Ki p st π n ν z z0 Pm U dlam
        (substepScale p n (ν + 1)) V (s2bRoot U (comp st y)) y) ≤
      4 * (((1 + 2 ^ d * Cπ) * M) ^ 2 + eR ^ 2 +
        2 ^ d * Cπ ^ 2 * ∑ k ∈ J,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        2 ^ d * (Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ^ 2 * ∑ k ∈ J,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => cmpT p st (u k)
              (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2) y) := by
    filter_upwards [ae_restrict_mem hEm, ae_restrict_of_ae_restrict_of_subset hEU hR]
      with y hyE hRy
    obtain ⟨-, hyU, -, -, -, -, hw⟩ := s2b_mem_stripSet hyE
    rw [s2DD_add_s2Ki, ite_eq_right hw, sub_zero]
    have hsum : ∀ f : (Fin d → ℤ) → ℝ,
        ∑ k ∈ hfin.toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator (fun _ => f k) y =
        ∑ k ∈ J,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator (fun _ => f k) y := by
      intro f
      refine (Finset.sum_filter_of_ne (p := fun k =>
        (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ∩ E).Nonempty) fun k _ hk => ?_).symm
      have hmem := mem_of_indicator_ne_zero hk
      exact ⟨y, hmem, hyE⟩
    have hp := strip_pointwise p st π n ν z z0 Pm F V DΨ0 dlam
      (substepScale p n (ν + 1)) u Du y
      (e1 := (1 + 2 ^ d * Cπ) * M) (eR := eR) (c2 := Cπ)
      (c3 := Real.sqrt d * (Cπ1 / p.rShifted (n + 1))) ?_ hRy
      (fun k _ => Q.profile _) (fun k _ hne => ?_)
      (fun k _ => s2b_cgrad_cellWeight_le (Q.weight_grad _ hH _ _))
      (fun k _ hk => s2b_cgrad_cellWeight_zero Q.partition hH hk)
    · rw [hsum (fun k => vecEuclideanNorm (Du k y) ^ 2),
        hsum (fun k => cmpT p st (u k)
          (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2)] at hp
      exact hp
    · have h1 : vecEuclideanNorm (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
            cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ (2 ^ d * Cπ) * M := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
        exact cmp_norm_weighted_sum_le _ _ _ Q.const_nonneg.2.2.1
          (sum_abs_cmpCellWeight_le Q.partition hH Q.profile (latticePoint z) y _)
          fun k hk _ => s2b_slope_le Q hH (hfin.mem_toFinset.mp hk)
      have h2 := vecEuclideanNorm_add_le (F y) (-∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
      rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h2
      refine h2.trans ((add_le_add (Q.field_bound y hyU) h1).trans (le_of_eq ?_))
      ring
    · have h := mem_cube_of_cmpCellWeight_ne_zero Q.partition hH hne
      exact cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h i).trans_le (by linarith only [hH])
  have h := s2b_region_bound D Q hZ J hJc E Bs hEm (fun y hy => (s2b_mem_stripSet hy).2.2.1)
    hEU hBsb hsub _ hXm hpt
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  have hvol : (volume E).toReal ≤ (volume Bs).toReal :=
    ENNReal.toReal_mono hBsb.measure_lt_top.ne (measure_mono hEBs)
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hvol ?_) le_rfl) le_rfl
  positivity

end IsotropicDrift.UpdateStage2b

end

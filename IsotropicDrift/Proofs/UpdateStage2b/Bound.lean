/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.KBounds
public import IsotropicDrift.Proofs.UpdateStage2b.Arithmetic
public import IsotropicDrift.Proofs.UpdateStage2b.Geometry
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SweepCore.DisjointLp
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Proofs.UpdateStage2b.Obstacle

/-!
# `e.upd.local` with explicit constants (Section 11)

`s2b_local_error`: from the data of the comparison at a large base scale (the geometry
`S2bGeom`, the bounds on the test pair, the cells with `e.upd.energy` and `e.upd.H`, the volume
of the strip and the remainder bounds of `e.upd.expand`),

`‖∇(Ψ_# - Ψ⁰)‖_{L²(U ∖ ⋃ 𝒟_n)} ≤ (5 C^{n+1} + 5) C_tot C_F (1 + C_E)(1+n) r^{-0.2τ} N`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

/-- The total constant of the local errors, a function of `d`, the profile constants, the
constant `C_x` of `e.upd.expand` and the strip constant `C_v`. -/
@[expose] noncomputable def s2bCtot (d : ℕ) (Cπ Cπ1 Cx Cv : ℝ) : ℝ :=
  Real.sqrt (s2bKXw d Cπ Cπ1 Cx) + Real.sqrt (s2bKXs d Cπ Cπ1 Cx Cv) +
    s2bKk d Cπ * Real.sqrt (12 ^ d) + 68 * d * Real.sqrt Cv

theorem s2bCtot_nonneg (d : ℕ) {Cπ : ℝ} (hCπ : 0 ≤ Cπ) (Cπ1 Cx Cv : ℝ) :
    0 ≤ s2bCtot d Cπ Cπ1 Cx Cv := by
  unfold s2bCtot s2bKk
  positivity

private theorem s2b_sqrt_le {x K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (h : x ≤ K * a ^ 2) :
    Real.sqrt x ≤ Real.sqrt K * a := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul hK, Real.sqrt_sq ha]

private theorem s2b_vecLpNorm_union_le {A B : Set (Vec d)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {F : Vec d → Vec d}
    (hF : AEMeasurable F (volume.restrict (A ∪ B))) :
    vecLpNorm 2 (A ∪ B) F ≤ vecLpNorm 2 A F + vecLpNorm 2 B F := by
  have hm : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x))
      (volume.restrict (A ∪ B)) :=
    (measurable_vecEuclideanNorm.comp_aemeasurable hF).aestronglyMeasurable
  unfold vecLpNorm
  calc eLpNorm (fun x => vecEuclideanNorm (F x)) 2 (volume.restrict (A ∪ B))
      ≤ eLpNorm (A.indicator (fun x => vecEuclideanNorm (F x)) +
          B.indicator (fun x => vecEuclideanNorm (F x))) 2 (volume.restrict (A ∪ B)) := by
        refine eLpNorm_mono_ae_real hm
          (ae_restrict_of_forall_mem (hA.union hB) fun x hx => ?_)
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply]
        have h0 : ∀ S : Set (Vec d), 0 ≤ S.indicator (fun x => vecEuclideanNorm (F x)) x :=
          fun S => indicator_nonneg (fun _ _ => vecEuclideanNorm_nonneg _) x
        rcases hx with hx | hx
        · rw [indicator_of_mem hx]
          exact le_add_of_nonneg_right (h0 B)
        · rw [indicator_of_mem hx (s := B)]
          exact le_add_of_nonneg_left (h0 A)
    _ ≤ eLpNorm (A.indicator (fun x => vecEuclideanNorm (F x))) 2 (volume.restrict (A ∪ B)) +
        eLpNorm (B.indicator (fun x => vecEuclideanNorm (F x))) 2 (volume.restrict (A ∪ B)) :=
      eLpNorm_add_le (by norm_num)
    _ = _ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, eLpNorm_indicator_eq_eLpNorm_restrict hB,
          Measure.restrict_restrict hA, Measure.restrict_restrict hB,
          inter_eq_left.mpr subset_union_left, inter_eq_left.mpr subset_union_right]

/-- The norm over `U ∖ H` of a field vanishing off `T ⊆ U` is at most its norm over `T ∖ Z`,
when almost every point of `Z` lies in `H`. -/
theorem s2b_vecLpNorm_off_holes {U T Z Hu : Set (Vec d)} (hTm : MeasurableSet T)
    {E : Vec d → Vec d} (h0 : ∀ y, y ∉ T → E y = 0)
    (hZH : ∀ᵐ y ∂volume, y ∈ Z → y ∈ Hu) :
    vecLpNorm 2 (U \ Hu) E ≤ vecLpNorm 2 (T \ Z) E := by
  unfold vecLpNorm
  have e : (fun y => vecEuclideanNorm (E y)) =
      T.indicator (fun y => vecEuclideanNorm (E y)) := by
    funext y
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, h0 y hy, (vecEuclideanNorm_eq_zero_iff).mpr rfl]
  conv_lhs => rw [e]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hTm, Measure.restrict_restrict hTm]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono_ae ?_)
  filter_upwards [hZH] with y hy hyT
  exact ⟨hyT.1, fun h => hyT.2.2 (hy h)⟩

/-- **`e.upd.local` with explicit constants** (Section 11). -/
theorem s2b_local_error {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d}
    {st : State d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)}
    {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d} {π : Vec d → ℝ}
    {u : (Fin d → ℤ) → Vec d → ℝ} {Du : (Fin d → ℤ) → Vec d → Vec d} {A : Vec d → Mat d}
    (D : S2bData p κ kit st n ν z z0 Pm dlam V π u Du A (closure (oldObstacle p st.labels)))
    (G : S2bGeom π p n ν st) {F : Vec d → Vec d} {Cπ Cπ1 CF CE Cx Cv : ℝ}
    (Q : S2bCellBounds p st n ν z z0 Pm π F u Du Cπ Cπ1
      (CF * substepScale p n (ν + 1) ^ (1 - (d : ℝ)))
      (CF * substepScale p n (ν + 1) ^ (1 / 2 - (d : ℝ))) CE
      (p.S.r n ^ (-(0.22 * p.K.tau p.α)))
      (15 / 2 * p.S.r n ^ (1 - 2 * p.K.tau p.α)))
    (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (hV1 : ContDiff ℝ 1 V)
    (hVd : ∀ y j k, |fderiv ℝ V y (basisVec j) k| ≤
      CF * substepScale p n (ν + 1) ^ (-(d : ℝ)))
    (hvol : volume (cmpSigmaHPlus (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
          (p.rShifted (n + 1)) ∩ eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) ≤
      ENNReal.ofReal (Cv * (p.S.capN (n + 8) : ℝ) * p.rShifted (n + 1) *
        substepScale p n (ν + 1) ^ (d - 1)))
    (Ψ0 : H10Function (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))))
    (hRs : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      vecEuclideanNorm (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
        Ψ0.toH1Function.grad y - F y - cmpCellSum p st π n ν z z0 Pm F u Du y) ≤
        Cx * CF * (1 + n) * substepScale p n (ν + 1) ^ (1 - (d : ℝ)))
    (hRw : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
        (p.rShifted (n + 1)) →
      vecEuclideanNorm (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y +
        Ψ0.toH1Function.grad y - F y - cmpCellSum p st π n ν z z0 Pm F u Du y) ≤
        Cx * CF * p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
          substepScale p n (ν + 1) ^ (1 - (d : ℝ))) :
    ∃ (mf : Set (Vec d) → Vec d → ℝ) (DΨs : Vec d → Vec d),
      let U := eBall (latticePoint z0) (6 * substepScale p n (ν + 1))
      let Ψs := s2Psi p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u (s2bRoot U) mf
      IsW10pIn 2 U Ψs DΨs ∧
      IsW10pIn 2 (testHoleSet st U) (fun y => Ψs y - Ψ0.toH1Function.toFun y)
        (fun y => DΨs y - Ψ0.toH1Function.grad y) ∧
      (∀ y, y ∉ testHoleSet st U →
        Ψs y = Ψ0.toH1Function.toFun y ∧ DΨs y = Ψ0.toH1Function.grad y) ∧
      (∀ ψ : H10Function (testHoleSet st U),
        IntegrableOn (fun y => vecDot (matVecMul (A y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
            (ψ.toH1Function.grad y)) (testHoleSet st U) ∧
        ∫ y in testHoleSet st U, vecDot (matVecMul (A y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
            (ψ.toH1Function.grad y) = 0) ∧
      (∀ ψ : H10Function U,
        IntegrableOn (fun y => vecDot (matVecMul (A y)
          (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V y + DΨs y))
            (ψ.toH1Function.grad y)) U) ∧
      (∀ C ∈ s2bComps st U, ∃ Dm DF : Vec d → Vec d,
        IsDirichletSolution (U ∩ C) A (fun y => matVecMul (A y)
          (s2Ki p st π n ν z z0 Pm U dlam (substepScale p n (ν + 1)) V (s2bRoot U C) y +
            DF y)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (mf C) Dm ∧
        IsW10pIn 2 (U ∩ C)
          (fun y => s2Fill p st π n ν z z0 Pm kit.fillComp U Ψ0.toH1Function.toFun V u
              (s2bRoot U C) y -
            s2D p st π n ν z z0 Pm U Ψ0.toH1Function.toFun V u (s2bRoot U C) y)
          (fun y => DF y - s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
            (s2bRoot U C) y) ∧
        (∀ᵐ y ∂volume.restrict (U ∩ C),
          (y ∈ fillBalls st.labels 3.20 → DF y = 0) ∧
            (y ∈ closure (oldObstacle p st.labels) → DF y = 0))) ∧
      vecLpNorm 2 U (vecIndicator (holeUnion p st)ᶜ
          (fun y => DΨs y - Ψ0.toH1Function.grad y)) ≤
        ENNReal.ofReal ((5 * κ.C ^ (n + 1) + 5) *
          (s2bCtot d Cπ Cπ1 Cx Cv * (CF * (1 + CE) * (1 + n) *
            p.S.r n ^ (-(0.2 * p.K.tau p.α)) *
              substepScale p n (ν + 1) ^ (1 - (d : ℝ) / 2)))) := by
  have hd0 : 0 < d := by
    have := D.dim
    omega
  let S := substepScale p n (ν + 1)
  set H := p.rShifted (n + 1) with hHdef
  set r := p.S.r n with hrdef
  set τ := p.K.tau p.α with hτdef
  have hr1 : 1 ≤ r := G.one_le_r
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hτ : 0 < τ := G.tau_pos
  have hH : 0 < H := G.side_pos
  have hS : 0 < S := by
    have h : 1000 * H ≤ S := G.side_le
    linarith only [h, hH]
  set t := r ^ (-(0.2 * τ)) with htdef
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hτ])
  have ht2 : t ^ 2 = r ^ (-(0.4 * τ)) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  have hHS : H / S ≤ t ^ 2 := ht2 ▸ G.side_ratio
  have hNN : (p.S.capN (n + 8) : ℝ) * H / S ≤ t ^ 2 := ht2 ▸ G.count_ratio
  -- the exponents
  have hrt : r ^ (1 - 2 * τ) ≤ t * H := by
    have e : r ^ (1 - 2 * τ) = r ^ (1 - τ) * r ^ (-τ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have h1 : r ^ (-τ) ≤ t := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
    rw [e, mul_comm t]
    exact mul_le_mul G.side_large h1 (Real.rpow_nonneg hr0.le _) hH.le
  set b := 15 / 2 * r ^ (1 - 2 * τ) with hbdef
  have hb0 : 0 ≤ b := mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _)
  have hbt : b ≤ 15 / 2 * t * H := by
    rw [hbdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrt (by norm_num)
  have hbH : b ≤ 15 / 2 * H := hbt.trans (by
    have h := mul_le_mul_of_nonneg_right ht1 hH.le
    rw [mul_assoc]
    linarith only [h])
  set diam := 24 * r ^ (1 - 2 * τ) with hdiamdef
  have hdiam0 : 0 ≤ diam := mul_nonneg (by norm_num) (Real.rpow_nonneg hr0.le _)
  have hdiamt : diam ≤ 24 * t * H := by
    rw [hdiamdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrt (by norm_num)
  set κ' := r ^ (-(0.22 * τ)) with hκdef
  have hκ0 : 0 ≤ κ' := Real.rpow_nonneg hr0.le _
  have hκt : κ' ≤ t := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  -- the powers of `S`
  set s := S ^ (1 - (d : ℝ)) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg hS.le _
  set N := S ^ (1 - (d : ℝ) / 2) with hNdef
  have hN0 : 0 ≤ N := Real.rpow_nonneg hS.le _
  have hN : s ^ 2 * S ^ d = N ^ 2 := by
    rw [hsdef, hNdef, ← Real.rpow_natCast S d, ← Real.rpow_natCast (S ^ (1 - (d : ℝ))),
      ← Real.rpow_natCast (S ^ (1 - (d : ℝ) / 2)), ← Real.rpow_mul hS.le,
      ← Real.rpow_mul hS.le, ← Real.rpow_add hS]
    congr 1
    push_cast
    ring
  have hL : (CF * S ^ (1 / 2 - (d : ℝ))) ^ 2 = CF ^ 2 * (s ^ 2 / S) := by
    have e : (S ^ (1 / 2 - (d : ℝ))) ^ 2 = s ^ 2 / S := by
      rw [eq_div_iff hS.ne', hsdef, ← Real.rpow_natCast (S ^ (1 / 2 - (d : ℝ))),
        ← Real.rpow_natCast (S ^ (1 - (d : ℝ))), ← Real.rpow_mul hS.le,
        ← Real.rpow_mul hS.le]
      conv_lhs => arg 2; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
  let U := eBall (latticePoint z0) (6 * S)
  have hUb : Bornology.IsBounded U := s2b_isBounded_window _ _
  have hvolU : (volume U).toReal ≤ 12 ^ d * S ^ d := by
    have hsub : U ⊆ cube (latticePoint z0) (12 * S) := by
      intro y hy
      refine cmp_mem_cube.mpr fun i => ?_
      have h := (abs_apply_le_vecEuclideanNorm (y - latticePoint z0) i).trans_lt
        (show vecEuclideanNorm (y - latticePoint z0) < 6 * S from hy)
      rw [Pi.sub_apply] at h
      linarith only [h]
    have hv : volume (cube (latticePoint z0) (12 * S)) = ENNReal.ofReal ((12 * S) ^ d) :=
      Foundations.PoincareForms.volume_cube _ (by positivity)
    have h := measure_mono (μ := volume) hsub
    rw [hv] at h
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity), mul_pow] at h2
    exact h2
  set Bs := cmpSigmaHPlus U Pm H ∩ U with hBsdef
  have hvolS : (volume Bs).toReal ≤ Cv * ((p.S.capN (n + 8) : ℝ) * H / S) * S ^ d := by
    have h0 : 0 ≤ Cv * (p.S.capN (n + 8) : ℝ) * H * S ^ (d - 1) := by
      have := hS.le
      have := hH.le
      positivity
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_ofReal h0] at h
    refine h.trans_eq ?_
    have e : S ^ d = S ^ (d - 1) * S := by
      rw [← pow_succ, Nat.sub_add_cancel hd0]
    rw [e]
    field_simp
  -- the test field
  set Bv := CF * S ^ (-(d : ℝ)) with hBvdef
  have hBv0 : 0 ≤ Bv := mul_nonneg hCF (Real.rpow_nonneg hS.le _)
  have hBvS : Bv * S = CF * s := by
    rw [hBvdef, hsdef, show 1 - (d : ℝ) = -d + 1 by ring, Real.rpow_add hS, Real.rpow_one,
      mul_assoc]
  have hMv : ∀ y, vecEuclideanNorm (V y) ≤ 4 * d * Bv * S := fun y =>
    cmp_testField_bound hd0 hV1 hBv0 hS hVd D.field.support y
  have hMv0 : 0 ≤ 4 * d * Bv * S := by
    have := hS.le
    positivity
  -- the solution
  obtain ⟨mf, DΨs, h1, h2, h3, h4, h5, h6, hXm, hKm⟩ := s2b_assembly D Ψ0
  have hflux : ∀ ψ : H10Function U, IntegrableOn (fun y => vecDot (matVecMul (A y)
      (cmpVtilde p st dlam S z0 V y + DΨs y)) (ψ.toH1Function.grad y)) U := by
    intro ψ
    obtain ⟨μ, M, -, hco⟩ := D.coercive U (s2b_isOpen_window _ _) hUb
    obtain ⟨w, -, hw⟩ := Foundations.PatchB.exists_h10_of_isW10pIn h1
    have hDΨ2 : VecMemLp 2 U DΨs := fun i =>
      (w.toH1Function.gradMemL2 i).ae_eq (hw.mono fun y hy => by
        change w.grad y i = DΨs y i
        rw [hy])
    have hsum : MemVectorL2On U (fun y => cmpVtilde p st dlam S z0 V y + DΨs y) := fun i =>
      (s2b_vtilde_memLp D Subset.rfl i).add (hDΨ2 i)
    exact integrableOn_vecDot_of_memVectorL2On (hco.memVectorL2On_matVecMul hsum)
      ψ.toH1Function.gradMemL2
  refine ⟨mf, DΨs, h1, h2, h3, h4, hflux, h5, ?_⟩
  have hHm : MeasurableSet (holeUnion p st) := (s2b_isOpen_holeUnion p st).measurableSet
  have hind : vecLpNorm 2 U (vecIndicator (holeUnion p st)ᶜ
        (fun y => DΨs y - Ψ0.toH1Function.grad y)) =
      vecLpNorm 2 (U \ holeUnion p st) (fun y => DΨs y - Ψ0.toH1Function.grad y) := by
    unfold vecLpNorm
    have e : (fun x => vecEuclideanNorm (vecIndicator (holeUnion p st)ᶜ
          (fun y => DΨs y - Ψ0.toH1Function.grad y) x)) =
        (holeUnion p st)ᶜ.indicator
          (fun y => vecEuclideanNorm (DΨs y - Ψ0.toH1Function.grad y)) := by
      funext y
      by_cases hy : y ∈ (holeUnion p st)ᶜ
      · rw [indicator_of_mem hy, vecIndicator, ite_eq_left hy]
      · rw [indicator_of_notMem hy, vecIndicator, ite_eq_right hy,
          (vecEuclideanNorm_eq_zero_iff).mpr rfl]
    rw [e, eLpNorm_indicator_eq_eLpNorm_restrict hHm.compl, Measure.restrict_restrict hHm.compl,
      inter_comm, ← sdiff_eq]
  rw [hind]
  set Z := closure (oldObstacle p st.labels) with hZdef
  set T := testHoleSet st U with hTdef
  have hTo : IsOpen T := s2b_isOpen_testHoleSet (s2b_isOpen_window _ _)
  set X : Vec d → Vec d := fun y => s2DD p st π n ν z z0 Pm U Ψ0.toH1Function.grad V Du
      (s2bRoot U (comp st y)) y +
    s2Ki p st π n ν z z0 Pm U dlam S V (s2bRoot U (comp st y)) y with hXdef
  set K : Vec d → Vec d := fun y => s2Ki p st π n ν z z0 Pm U dlam S V
    (s2bRoot U (comp st y)) y with hKdef
  set Aw := s2bWholeSet p st n U Pm Z with hAw
  set As := s2bStripSet p st n U Pm Z with hAs
  have hunion : Aw ∪ As = T \ Z := s2b_whole_union_strip U
  have hAwT : Aw ⊆ T := fun y hy => (s2b_mem_wholeSet hy).1
  have hAsT : As ⊆ T := fun y hy => (s2b_mem_stripSet hy).1
  have hm : ∀ {f : Vec d → Vec d} {W : Set (Vec d)}, AEMeasurable f (volume.restrict T) →
      W ⊆ T → AEMeasurable f (volume.restrict W) := fun hf hW =>
    hf.mono_measure (Measure.restrict_mono hW le_rfl)
  have hAm : ∀ Q : Set (Set (Vec d)), Q ⊆ s2bComps st U →
      MeasurableSet ((⋃ C ∈ Q, U ∩ C) \ Z) := fun Q hQ =>
    (isOpen_biUnion fun _ hC => (s2b_isOpen_window _ _).inter
      (s2b_isOpen_of_mem (hQ hC))).measurableSet.diff D.obstacle_meas
  have hAwm : MeasurableSet Aw := hAm _ (sep_subset _ _)
  have hAsm : MeasurableSet As := hAm _ (sep_subset _ _)
  have hstrip : ∀ C ∈ s2bComps st U, ¬Disjoint (U ∩ C) (cmpSigmaH U Pm H) →
      C ⊆ cmpSigmaHPlus U Pm H ∧ ∀ xW : Vec d, (cube xW (2 * H) ∩ C).Nonempty →
        cube xW (2 * H) ⊆ cmpSigmaHPlus U Pm H := by
    intro C hC hnd
    obtain ⟨hx, -, hxc⟩ := s2bRoot_spec hC
    have h := (G.components z z0 Pm _ hx).2
    have hc : connectedComponentIn (fillBalls st.labels 3.6) (s2bRoot U C) = C := hxc
    rw [hc] at h
    exact h (not_disjoint_iff_nonempty_inter.mp hnd)
  have hdiam : ∀ x ∈ fillBalls st.labels 3.6, ∀ y ∈ comp st x, ∀ w ∈ comp st x,
      vecEuclideanNorm (y - w) ≤ diam := G.diam
  -- the four local bounds
  set Y := CF * (1 + CE) * (1 + n) * t * N with hYdef
  have hCE : 0 ≤ CE := Q.const_nonneg.2.2.2.2.1
  have hCπ : 0 ≤ Cπ := Q.const_nonneg.1
  have hCπ1 : 0 ≤ Cπ1 := Q.const_nonneg.2.1
  have hn1 : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hY0 : 0 ≤ Y := by
    rw [hYdef]
    positivity
  have hY1 : CF * (1 + CE) * t * N ≤ Y := by
    have h0 : 0 ≤ CF * (1 + CE) * t * N := by positivity
    refine (le_mul_of_one_le_left h0 hn1).trans_eq ?_
    rw [hYdef]
    ring
  have hY2 : CF * t * N ≤ Y := by
    refine le_trans ?_ hY1
    have h : CF ≤ CF * (1 + CE) := le_mul_of_one_le_right hCF (le_add_of_nonneg_right hCE)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ht0) hN0
  have hY20 : 0 ≤ CF * t * N := by positivity
  have hX1 : vecLpNorm 2 Aw X ≤ ENNReal.ofReal (Real.sqrt (s2bKXw d Cπ Cπ1 Cx) * Y) := by
    have h := s2b_X_whole D Q rfl Ψ0.toH1Function.grad (diam := diam)
      (eR := Cx * CF * t * s) hdiam hRw (hm hXm hAwT)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have ha := s2b_arith_Xw (d := d) (CF := CF) (CE := CE) (Cπ := Cπ) (Cπ1 := Cπ1) (Cx := Cx)
      (H := H) (S := S) (s := s) (Sd := S ^ d) (N := N) (t := t) (b := b) (diam := diam)
      (κ' := κ') (volU := (volume U).toReal) (L := CF * S ^ (1 / 2 - (d : ℝ))) hCE hCπ1 hH
      hHS hN hdiam0 hdiamt hb0 hbt hκ0 hκt hvolU hL
    refine (s2b_sqrt_le (s2bKXw_nonneg _ _ _ _) (by positivity) ha).trans ?_
    exact mul_le_mul_of_nonneg_left hY1 (Real.sqrt_nonneg _)
  have hX2 : vecLpNorm 2 As X ≤
      ENNReal.ofReal (Real.sqrt (s2bKXs d Cπ Cπ1 Cx Cv) * Y) := by
    have h := s2b_X_strip D Q rfl Ψ0.toH1Function.grad
      (eR := Cx * CF * (1 + n) * s) hstrip hRs (hm hXm hAsT)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have ha := s2b_arith_Xs (d := d) (n := n) (CF := CF) (CE := CE) (Cπ := Cπ) (Cπ1 := Cπ1)
      (Cx := Cx) (Cv := Cv) (H := H) (S := S) (s := s) (Sd := S ^ d) (N := N) (t := t) (b := b)
      (κ' := κ') (volS := (volume Bs).toReal) (NN := (p.S.capN (n + 8) : ℝ)) hCE hCv hH ht1
      hNN hN hb0 hbt hκ0 hκt ENNReal.toReal_nonneg hvolS
    exact s2b_sqrt_le (s2bKXs_nonneg _ _ _ _ hCv) hY0 ha
  have hK1 : vecLpNorm 2 Aw K ≤
      ENNReal.ofReal (s2bKk d Cπ * Real.sqrt (12 ^ d) * Y) := by
    have h := s2b_K_whole D (Cπ := Cπ) (Bv := Bv) (b := b) Q.partition Q.profile hBv0 hb0 hV1
      hVd G.root_radius (hm hKm hAwT)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    set k := 17 * (2 ^ d * Cπ * (d * Bv * (Real.sqrt d * (1.5 * H)))) +
      16 * (d * Bv * (1.6 * b)) with hkdef
    have hk0 : 0 ≤ k := by
      have := Real.sqrt_nonneg (d : ℝ)
      have := hH.le
      rw [hkdef]
      positivity
    have hkk0 : 0 ≤ s2bKk d Cπ := by
      unfold s2bKk
      positivity
    have hBvH : Bv * H = CF * s * (H / S) := by
      rw [← hBvS]
      field_simp
    have hk : k ≤ s2bKk d Cπ * (CF * s * (H / S)) := by
      have h1 : d * Bv * (1.6 * b) ≤ d * Bv * (1.6 * (15 / 2 * H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbH (by norm_num)) (by positivity)
      have e : s2bKk d Cπ * (Bv * H) =
          17 * (2 ^ d * Cπ * (d * Bv * (Real.sqrt d * (1.5 * H)))) +
            16 * (d * Bv * (1.6 * (15 / 2 * H))) := by
        unfold s2bKk
        ring
      rw [← hBvH, e, hkdef]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have ha := s2b_arith_Kw (d := d) (CF := CF) (Cπ := Cπ) (H := H) (S := S) (s := s)
      (Sd := S ^ d) (N := N) (t := t) (volU := (volume U).toReal) (k := k) hH hS ht0 ht1 hHS
      (by positivity) hN hvolU hk0 hk
    have ha' : (volume U).toReal * k ^ 2 ≤
        (s2bKk d Cπ ^ 2 * 12 ^ d) * (CF * t * N) ^ 2 := ha
    refine (s2b_sqrt_le (mul_nonneg (sq_nonneg _) (by positivity)) hY20 ha').trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkk0]
    exact mul_le_mul_of_nonneg_left hY2 (mul_nonneg hkk0 (Real.sqrt_nonneg _))
  have hK2 : vecLpNorm 2 As K ≤ ENNReal.ofReal (68 * d * Real.sqrt Cv * Y) := by
    have h := s2b_K_strip D (Mv := 4 * d * Bv * S) hMv0 hMv (hm hKm hAsT)
      (fun C hC hnd => (hstrip C hC hnd).1)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have ha := s2b_arith_Ks (d := d) (CF := CF) (Cv := Cv) (H := H) (S := S) (s := s)
      (Sd := S ^ d) (N := N) (t := t) (volS := (volume Bs).toReal)
      (NN := (p.S.capN (n + 8) : ℝ)) (k := 17 * (4 * d * Bv * S)) hCv (by positivity) hN hNN
      hvolS (by positivity) (le_of_eq (by
        rw [← hBvS]
        ring))
    have ha' : (volume Bs).toReal * (17 * (4 * d * Bv * S)) ^ 2 ≤
        ((68 * d) ^ 2 * Cv) * (CF * t * N) ^ 2 := ha
    refine (s2b_sqrt_le (mul_nonneg (sq_nonneg _) hCv) hY20 ha').trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left hY2 (by positivity)
  -- the sum
  have hsum : vecLpNorm 2 (T \ Z) X + vecLpNorm 2 (T \ Z) K ≤
      ENNReal.ofReal (s2bCtot d Cπ Cπ1 Cx Cv * Y) := by
    have hu : Aw ∪ As ⊆ T := union_subset hAwT hAsT
    have a := s2b_vecLpNorm_union_le hAwm hAsm (F := X) (hm hXm hu)
    have b' := s2b_vecLpNorm_union_le hAwm hAsm (F := K) (hm hKm hu)
    rw [hunion] at a b'
    refine (add_le_add (a.trans (add_le_add hX1 hX2)) (b'.trans (add_le_add hK1 hK2))).trans
      (le_of_eq ?_)
    have hkk0 : 0 ≤ s2bKk d Cπ := by
      unfold s2bKk
      positivity
    have p1 : 0 ≤ Real.sqrt (s2bKXw d Cπ Cπ1 Cx) * Y := mul_nonneg (Real.sqrt_nonneg _) hY0
    have p2 : 0 ≤ Real.sqrt (s2bKXs d Cπ Cπ1 Cx Cv) * Y :=
      mul_nonneg (Real.sqrt_nonneg _) hY0
    have p3 : 0 ≤ s2bKk d Cπ * Real.sqrt (12 ^ d) * Y :=
      mul_nonneg (mul_nonneg hkk0 (Real.sqrt_nonneg _)) hY0
    have p4 : 0 ≤ 68 * d * Real.sqrt Cv * Y :=
      mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hY0
    rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add p3 p4,
      ← ENNReal.ofReal_add (add_nonneg p1 p2) (add_nonneg p3 p4)]
    congr 1
    unfold s2bCtot
    ring
  have hCf : 0 ≤ 5 * κ.C ^ (n + 1) + 5 := by
    have : 0 ≤ κ.C ^ (n + 1) := pow_nonneg (zero_le_one.trans κ.one_le_C) _
    linarith only [this]
  refine (s2b_vecLpNorm_off_holes (U := U) (T := T) (Z := Z) (Hu := holeUnion p st)
    hTo.measurableSet (fun y hy => by rw [(h3 y hy).2, sub_self])
    (G.obstacle.1.mono fun y hy hyZ => (hy hyZ).1)).trans ?_
  refine (h6.trans (mul_le_mul_right hsum _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hCf]

end IsotropicDrift.UpdateStage2b

end

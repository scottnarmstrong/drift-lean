/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Relation

/-!
# The update relation is covariant (Section 11)

`UpdateRel` at a stage state and realization implies `UpdateRel` at the moved state and
realization, for the moved output pair and residuals.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-- The moved pair with its weak gradients: each gradient is moved by `O`, and the entries of the
skew field are conjugated. -/
noncomputable def pair (F : FieldPair d) : FieldPair d :=
  ⟨actScalar g.O g.z F.rho, actVec g.O g.z F.drho, actMat g.O g.z F.h,
    fun a b => actVec g.O g.z (fun y => ∑ k : Fin d, ∑ l : Fin d,
      (g.O a k * g.O b l) • F.dh k l y)⟩

theorem sum_entries_perm (Dh : Fin d → Fin d → Vec d) (i j : Fin d) :
    (∑ k : Fin d, ∑ l : Fin d, (g.O (g.perm i) k * g.O (g.perm j) l) • Dh k l) =
      (g.sgn i * g.sgn j) • Dh i j := by
  have h0 (i k : Fin d) (h : k ≠ i) : g.O (g.perm i) k = 0 := by
    rw [g.entry, ite_eq_right (fun e => h (g.perm.injective e).symm)]
  have h1 (i : Fin d) : g.O (g.perm i) i = g.sgn i := by rw [g.entry, ite_eq_left rfl]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j, h1, h1]
  · intro l _ hl
    rw [h0 j l hl, mul_zero, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [h0 i k hk, zero_mul, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem hasWeakGradientOn_const_mul {U : Set (Vec d)} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (c : ℝ) (h : HasWeakGradientOn U u Du) :
    HasWeakGradientOn U (fun y => c * u y) (fun y => c • Du y) := by
  intro i φ hφ hc hs
  have e1 : (∫ x in U, c * u x * fderiv ℝ φ x (basisVec i)) =
      c * ∫ x in U, u x * fderiv ℝ φ x (basisVec i) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_assoc _ _ _)
  have e2 : (∫ x in U, (c • Du x) i * φ x) = c * ∫ x in U, Du x i * φ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_assoc _ _ _)
  rw [e1, e2, h i φ hφ hc hs, mul_neg]

theorem continuous_actScalar {f : Vec d → ℝ} (hf : Continuous f) :
    Continuous (actScalar g.O g.z f) := by
  have h : actScalar g.O g.z f = fun x => f (g.T.symm x) := by
    refine g.funext_T fun y => ?_
    rw [g.actScalar_T, g.T.symm_apply_apply]
  rw [h]
  exact hf.comp g.T.symm.continuous

theorem continuous_actMat {f : Vec d → Mat d} (hf : Continuous f) :
    Continuous (actMat g.O g.z f) := by
  have h : actMat g.O g.z f = fun x => g.O * f (g.T.symm x) * g.O.transpose := by
    refine g.funext_T fun y => ?_
    rw [g.actMat_T, g.T.symm_apply_apply]
  rw [h]
  exact ((continuous_const.matrix_mul (hf.comp g.T.symm.continuous)).matrix_mul
    continuous_const)

/-- The moved pair of a representative is a representative. -/
theorem isRepresentative_pair {F : FieldPair d} (hF : F.IsRepresentative) :
    (g.pair F).IsRepresentative := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have huniv : g.T '' (univ : Set (Vec d)) = univ := g.image_univ
  have hrho (y : Vec d) : (g.pair F).rho (g.T y) = F.rho y := g.actScalar_T _ _
  have hdrho (y : Vec d) : (g.pair F).drho (g.T y) = matVecMul g.O (F.drho y) := g.actVec_T _ _
  have hh (i j : Fin d) (y : Vec d) :
      (g.pair F).h (g.T y) (g.perm i) (g.perm j) = (g.sgn i * g.sgn j) * F.h y i j := by
    change actMat g.O g.z F.h (g.T y) (g.perm i) (g.perm j) = _
    rw [g.actMat_T, g.coord_conj]
  have hdh (i j : Fin d) (y : Vec d) :
      (g.pair F).dh (g.perm i) (g.perm j) (g.T y) =
        matVecMul g.O ((g.sgn i * g.sgn j) • F.dh i j y) := by
    have e : (g.pair F).dh (g.perm i) (g.perm j) =
        actVec g.O g.z (fun y => ∑ k : Fin d, ∑ l : Fin d,
          (g.O (g.perm i) k * g.O (g.perm j) l) • F.dh k l y) := rfl
    rw [e, g.actVec_T, g.sum_entries_perm (fun k l => F.dh k l y)]
  refine ⟨g.continuous_actScalar h1, g.continuous_actMat h2, ?_, fun a b => ?_, fun K hK => ?_⟩
  · have h := g.hasWeakGradientOn_move hrho hdrho h3
    rwa [huniv] at h
  · obtain ⟨i, rfl⟩ := g.perm.surjective a
    obtain ⟨j, rfl⟩ := g.perm.surjective b
    have h := g.hasWeakGradientOn_move
      (u' := fun x => (g.pair F).h x (g.perm i) (g.perm j)) (hh i j) (hdh i j)
      (hasWeakGradientOn_const_mul (g.sgn i * g.sgn j) (h4 i j))
    rwa [huniv] at h
  · have hK₀ : Bornology.IsBounded (g.T.symm '' K) := by
      have hc : IsCompact (g.T.symm '' closure K) :=
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hK.closure).image
          g.T.symm.continuous
      exact hc.isBounded.subset (image_mono subset_closure)
    have e : g.T '' (g.T.symm '' K) = K := g.T.toEquiv.image_symm_image K
    obtain ⟨m1, m2⟩ := h5 _ hK₀
    refine ⟨fun k => ?_, fun a b k => ?_⟩
    · have h := g.vecMemLp_move hdrho m1 k
      rwa [e] at h
    · obtain ⟨i, rfl⟩ := g.perm.surjective a
      obtain ⟨j, rfl⟩ := g.perm.surjective b
      have hm : VecMemLp (2 * d : ℕ) (g.T.symm '' K)
          (fun y => (g.sgn i * g.sgn j) • F.dh i j y) :=
        fun l => (m2 i j l).const_mul _
      have h := g.vecMemLp_move (hdh i j) hm k
      rwa [e] at h

variable {st st' : State d} {ω ω' : Realization d} (hM : g.Moved st st' ω ω')
  {p : ConstructionParams d} {n : ℕ} (hn : ∀ β ∈ st.labels, β.generation ≤ n)
  (Pm : Set (Vec d)) (hres : ∀ᵐ y ∂(volume : Measure (Vec d)),
    st'.residual ω' (p.S.m n) (g.T y) = matVecMul g.O (st.residual ω (p.S.m n) y))
  (σ : ℝ) {kit : Kit d} {κ : KitConstants d}
  (hL : LiftSpec κ p kit.lift) (hs : κ.Standing p)
  (hfix : IsFixedObstacleBalls p n (oldBalls p st.labels))
  (hcount : ∀ (S : ℝ) (z : Fin d → ℤ), (annIndex p st S z).Countable)
  (hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
    kit.mollifier x = kit.mollifier y)
  (hG : ∀ D ∈ holes p st.labels, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
    PatchGeom κ p n (g.lab '' st.labels) tr (g.hole D))

include hM hn hres hL hs hfix hcount hΦ hG

/-- **`UpdateRel` is covariant** (Section 11), provided every run of `d.update` at `(st, ω)` stays in
the domains of the operators of Section 8: the lift data lie in the domain of `p.clearing`(i),
and every hole at which a compact correction is taken carries the setting of `l.patch`. -/
theorem updateRel_move
    (hdom : ∀ dat : UpdateData d, IsUpdateData p kit dat n σ Pm st ω →
      (∀ k ≤ n - 8, Continuous (dat.rhoSeq k) ∧ Continuous (dat.hSeq k)) →
      (∀ ν < nSub d, ∀ z : Fin d → ℤ,
        ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
          ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
          ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
            (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y))) ∧
      (∀ D ∈ selectedHoles p n Pm st ω, PatchCtx κ p kit n st.labels 0 D (st.coeff ω)) ∧
      (∀ k < n - 8, ∀ D, IsPassingHole p n Pm st ω D → holeGen p st.labels D = n - k →
        PatchCtx κ p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq k) (dat.hSeq k))))
    {upd : FieldPair d} {f : ℕ → Vec d → Vec d} (h : UpdateRel p kit n σ Pm st ω upd f) :
    UpdateRel p kit n σ (g.T '' Pm) st' ω' (g.pair upd) (fun ν => actVec g.O g.z (f ν)) := by
  obtain ⟨hrep, dat, hdat, hf, hrho, hh, hcont⟩ := h
  obtain ⟨hlift, hlin, hnl⟩ := hdom dat hdat hcont
  refine ⟨g.isRepresentative_pair hrep, g.data dat,
    g.isUpdateData_move hM hn Pm hres σ dat hL hs hfix hlift hcount hΦ hG hlin hnl hdat,
    fun ν hν => ?_, ?_, ?_, fun k hk => ?_⟩
  · refine g.ae_eq_of_T ?_
    filter_upwards [hf ν hν] with y hy
    rw [g.actVec_T, g.data_f, hy]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hrho] with y hy
    change actScalar g.O g.z upd.rho (g.T y) = _
    rw [g.actScalar_T, g.data_rhoSeq, hy]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hh] with y hy
    change actMat g.O g.z upd.h (g.T y) = _
    rw [g.actMat_T, g.data_hSeq, hy]
  · exact ⟨g.continuous_actScalar (hcont k hk).1, g.continuous_actMat (hcont k hk).2⟩

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

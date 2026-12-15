/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateResidual.Substep
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# The residual of the linear pair

`p.update`, Step 1, `e.upd.lin` (Section 11): telescoping the substep identities and applying
the change of gauge from `(ρ_n, h_n, b_{m_n})` to the linear pair at truncation `m_{n+1}`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem updRes_h1_one : UpdResH1 (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
  refine ⟨fun K hK _ => ?_, fun _ _ _ _ => MemLp.zero, ?_⟩
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact memLp_const _
  · have h := HasWeakGradientOn.of_contDiff (U := (univ : Set (Vec d)))
      (f := fun _ : Vec d => (1 : ℝ)) contDiff_const
    refine SobolevAdapt.hasWeakGradientOn_congr_ae h EventuallyEq.rfl
      (Eventually.of_forall fun x => ?_)
    funext j
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

private theorem updRes_h1_of_representative (hd : 0 < d) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn univ f Df)
    (hDf : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => Df x i) (2 * d : ℕ) (volume.restrict K)) :
    UpdResH1 f Df := by
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  refine ⟨fun K hK _ => ?_, fun i K hK _ => ?_, hw⟩
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hK.measurableSet).mono hC)
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hDf K hK.isBounded i).mono_exponent h2

private theorem updRes_locallyIntegrable_mul {a u : Vec d → ℝ} {Da Du : Vec d → Vec d}
    (ha : UpdResH1 a Da) (hu : UpdResH1 u Du) :
    LocallyIntegrable (fun x => a x * u x) volume :=
  locallyIntegrable_iff.mpr fun K hK => memLp_one_iff_integrable.mp
    ((ha.1 K hK (subset_univ _)).fun_mul (hu.1 K hK (subset_univ _)))

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- **`p.update`, Step 1, `e.upd.lin`** (Section 11). The product-rule gradients of the
linear pair exist, and with them the residual of the linear pair for `b_{m_{n+1}}` is
`f_{n_sub} + (χ_lin - 1) e_n + χ_lin ρ_n Δb_n` off the mask and the holes and
`χ_lin ρ_n Δb_n` on every selected hole. -/
theorem updRes_linear_formula (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st)
    (hA : ∀ ν < nSub d, UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) (hrep : st.fields.IsRepresentative)
    (hpatch : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∃ (Dw : Vec d → Vec d) (DP : Fin d → Fin d → Vec d → Vec d),
      MemLp (dat.lin ν D).w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) univ Dw ∧
      HasWeakGradientOn univ (dat.lin ν D).w Dw ∧
      IsW1pMat (2 * d : ℕ) univ (dat.lin ν D).P DP ∧
      (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) →
        (dat.lin ν D).w x = 0) ∧
      (∀ᵐ x ∂volume, matTVec (st.coeff ω x) (Dw x) - colDiv DP x =
        -(vecIndicator D.carrier (gNu p kit dat n σ Pm st ω ν) x) -
          xiLin p kit dat n σ Pm st ω ν D x + (dat.lin ν D).E x) ∧
      ∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
          ⋃ D' ∈ holes p st.labels, D'.carrier) ∨ (dat.lin ν D).E x = 0) :
    ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
      (HasWeakGradientOn univ (rhoLin p dat n σ Pm st ω) Dρ ∧
        (∀ k, LocallyIntegrable (fun x => Dρ x k) volume)) ∧
      (∀ i j, HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j) ∧
        ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume) ∧
      (∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
        gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
          dat.f (nSub d) x +
            (chiLin p dat n σ Pm st ω x - 1) • st.residual ω (p.S.m n) x +
            (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x) ∧
      ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
        gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
          (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x := by
  have hd0 : 0 < d := by omega
  choose! Dw DP hP using hpatch
  have hjex (ν : ℕ) (hν : ν < nSub d) :=
    updRes_exists_grad_jj hd hΦ hG hdat hν
  choose! Dj hj using hjex
  let Dc (ν : ℕ) (x : Vec d) := updResGradPsi p dat n σ Pm st ω ν x +
    ∑ᶠ D ∈ selectedHoles p n Pm st ω, Dw ν D x
  let DH (ν : ℕ) (i j : Fin d) (x : Vec d) := Dj ν i j x +
    ∑ᶠ D ∈ selectedHoles p n Pm st ω, DP ν D i j x
  have hdelta (ν : ℕ) (hν : ν < nSub d) :=
    updRes_delta_h1 hd0 hG (hA ν hν) hdat hν (hj ν hν) (Dw := Dw ν) (DP := DP ν)
      fun D hD => ⟨(hP ν hν D hD).1, (hP ν hν D hD).2.1, (hP ν hν D hD).2.2.1,
        (hP ν hν D hD).2.2.2.1, (hP ν hν D hD).2.2.2.2.1⟩
  have hsub (ν : ℕ) (hν : ν < nSub d) :=
    updRes_substep_formula hd hΦ hG (hA ν hν) hdat hν (hj ν hν) (Dw := Dw ν) (DP := DP ν)
      (hP ν hν)
  let Dχ (x : Vec d) := ∑ ν ∈ Finset.range (nSub d), Dc ν x
  let DJ (i j : Fin d) (x : Vec d) := ∑ ν ∈ Finset.range (nSub d), DH ν i j x
  have hχ : UpdResH1 (chiLin p dat n σ Pm st ω) Dχ := by
    have h := updRes_h1_one.add (UpdResH1.finset_sum (Finset.range (nSub d))
      (f := updResDeltaChi p dat n σ Pm st ω) (Df := Dc)
      fun ν hν => (hdelta ν (Finset.mem_range.mp hν)).1)
    simp only [zero_add] at h
    exact h
  have hJ (i j : Fin d) : UpdResH1
      (fun x => ∑ ν ∈ Finset.range (nSub d), updResDeltaH p kit dat n σ Pm st ω ν x i j)
      (DJ i j) :=
    UpdResH1.finset_sum _ fun ν hν => (hdelta ν (Finset.mem_range.mp hν)).2 i j
  obtain ⟨hρc, hhc, hρw, hhw, hLp⟩ := hrep
  have hρ : UpdResH1 st.fields.rho st.fields.drho :=
    updRes_h1_of_representative hd0 hρc hρw fun K hK => (hLp K hK).1
  have hh (i j : Fin d) : UpdResH1 (fun x => st.fields.h x i j) (st.fields.dh i j) :=
    updRes_h1_of_representative hd0
      ((continuous_apply j).comp ((continuous_apply i).comp hhc)) (hhw i j)
      fun K hK => (hLp K hK).2 i j
  let Dρ (x : Vec d) := chiLin p dat n σ Pm st ω x • st.fields.drho x +
    st.fields.rho x • Dχ x
  let Dh (i j : Fin d) (x : Vec d) :=
    DJ i j x + chiLin p dat n σ Pm st ω x • st.fields.dh i j x + st.fields.h x i j • Dχ x
  have hρlin := hχ.mul hρ
  have hhlin (i j : Fin d) :
      HasWeakGradientOn univ (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j) ∧
        ∀ k, LocallyIntegrable (fun x => Dh i j x k) volume := by
    have hprod := hχ.mul (hh i j)
    have hl {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
        LocallyIntegrable f (volumeOn univ) := by
      rwa [volumeOn, Measure.restrict_univ]
    have hval : (fun x => hLin p kit dat n σ Pm st ω x i j) =
        (fun x => chiLin p dat n σ Pm st ω x * st.fields.h x i j) +
          fun x => ∑ ν ∈ Finset.range (nSub d),
            updResDeltaH p kit dat n σ Pm st ω ν x i j := by
      funext x
      rw [updRes_hLin_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Pi.add_apply]
    have hgrad : Dh i j = (fun x => chiLin p dat n σ Pm st ω x • st.fields.dh i j x +
        st.fields.h x i j • Dχ x) + DJ i j := by
      funext x
      simp only [Dh, Pi.add_apply]
      abel
    refine ⟨?_, fun k => ?_⟩
    · intro k
      rw [hval, hgrad]
      exact HasWeakPartialDerivOn.add (hprod.1 k) ((hJ i j).weak k)
        (hl (updRes_locallyIntegrable_mul hχ (hh i j))) (hl (hJ i j).locallyIntegrable)
        (hl (hprod.2 k)) (hl ((hJ i j).locallyIntegrable_grad k))
    · rw [hgrad]
      exact (hprod.2 k).add ((hJ i j).locallyIntegrable_grad k)
  -- the change of gauge at a point
  have hgauge (x : Vec d) :
      gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
        chiLin p dat n σ Pm st ω x • st.residual ω (p.S.m n) x +
          (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x +
          ∑ ν ∈ Finset.range (nSub d),
            (matTVec (st.coeff ω x) (Dc ν x) - colDiv (DH ν) x) := by
    have h := gaugedDrift_update_at (x := x) (a := ω.a) (b₀ := ω.b (p.S.m n))
      (b₁ := ω.b (p.S.m (n + 1))) (F := st.fields) (χ := chiLin p dat n σ Pm st ω)
      (Dχ := Dχ) (DJ := DJ)
    have hcol : colDiv DJ x = ∑ ν ∈ Finset.range (nSub d), colDiv (DH ν) x := by
      funext j
      simp only [colDiv, DJ, Finset.sum_apply]
      rw [Finset.sum_comm]
    rw [Finset.sum_sub_distrib, ← updRes_matTVec_sum, ← hcol]
    exact h
  refine ⟨Dρ, Dh, hρlin, hhlin, ?_, fun D hD => ?_⟩
  · have hall : ∀ᵐ x ∂volume, ∀ ν ∈ Finset.range (nSub d), x ∉ Pm ∪ holeUnion p st →
        matTVec (st.coeff ω x) (Dc ν x) - colDiv (DH ν) x =
          dat.f (ν + 1) x - dat.f ν x :=
      (eventually_all_finset _).mpr fun ν hν => (hsub ν (Finset.mem_range.mp hν)).1
    filter_upwards [hall, hdat.1] with x hx hf0 hxE
    have hsum : (∑ ν ∈ Finset.range (nSub d),
        (matTVec (st.coeff ω x) (Dc ν x) - colDiv (DH ν) x)) =
        dat.f (nSub d) x - dat.f 0 x := by
      rw [Finset.sum_congr rfl fun ν hν => hx ν hν hxE]
      exact sum_update_residual_differences (nSub d) fun ν => dat.f ν x
    have h0 : dat.f 0 x = st.residual ω (p.S.m n) x := by
      rw [hf0]
      unfold vecIndicator
      simp only [mem_compl_iff, hxE, not_false_eq_true, ↓reduceIte]
    rw [hgauge, hsum, h0, sub_smul, one_smul]
    abel
  · have hall : ∀ᵐ x ∂volume.restrict D.carrier, ∀ ν ∈ Finset.range (nSub d),
        matTVec (st.coeff ω x) (Dc ν x) - colDiv (DH ν) x = 0 :=
      (eventually_all_finset _).mpr fun ν hν => (hsub ν (Finset.mem_range.mp hν)).2 D hD
    filter_upwards [hall, hD.2.2.1] with x hx he
    rw [hgauge, Finset.sum_eq_zero hx, he, smul_zero, zero_add, add_zero]

end IsotropicDrift.Construction

end

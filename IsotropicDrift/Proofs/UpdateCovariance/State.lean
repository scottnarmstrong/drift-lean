/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Output

/-!
# The residual and the mask of a moved stage state (Section 11)

The stage state of the moved realization agrees with the moved state on the values `(ρ, h)`; its
weak gradients are determined almost everywhere, so the residual `e_n` moves almost everywhere.
The mask `𝒫_n^-` is open.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ}

/-- Two locally `L^q`, `q ≥ 1`, weak gradients of one function on `ℝ^d` agree a.e. -/
theorem updCov_weakGradient_ae_unique {q : ℝ≥0∞} (hq : 1 ≤ q) {u : Vec d → ℝ}
    {D D' : Vec d → Vec d}
    (hD : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => D x i) q (volume.restrict K))
    (hD' : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => D' x i) q (volume.restrict K))
    (h : HasWeakGradientOn univ u D) (h' : HasWeakGradientOn univ u D') :
    D =ᵐ[volume] D' := by
  have hloc {E : Vec d → Vec d} (hE : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => E x i) q (volume.restrict K)) (i : Fin d) :
      LocallyIntegrable (fun x => E x i) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hE K hK.isBounded i).integrable hq
  have hi : ∀ i, ∀ᵐ x ∂(volume : Measure (Vec d)), D x i = D' x i := by
    intro i
    refine ae_eq_of_integral_contDiff_smul_eq (hloc hD i) (hloc hD' i) fun φ hφ hc => ?_
    have e1 := h i φ hφ hc (subset_univ _)
    have e2 := h' i φ hφ hc (subset_univ _)
    rw [Measure.restrict_univ] at e1 e2
    simp only [smul_eq_mul]
    have e : ∫ x, D x i * φ x = ∫ x, D' x i * φ x := by linarith only [e1, e2]
    simpa only [mul_comm] using e
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

namespace UpdCovMotion

variable (g : UpdCovMotion d)

/-- The gauged drift of the moved pair, for the moved realization, is the moved gauged drift. -/
theorem gaugedDrift_pair {ω ω' : Realization d}
    (ha : ∀ y, ω'.a (g.T y) = g.O * ω.a y * g.O.transpose)
    (hb : ∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y)) (F : FieldPair d) (m : ℕ)
    (y : Vec d) :
    gaugedDrift ω'.a (ω'.b m) (g.pair F).rho (g.pair F).drho (g.pair F).dh (g.T y) =
      matVecMul g.O (gaugedDrift ω.a (ω.b m) F.rho F.drho F.dh y) := by
  funext k
  obtain ⟨j, rfl⟩ := g.perm.surjective k
  rw [g.coord_O]
  have h1 : matVecMul (ω'.a (g.T y)).transpose ((g.pair F).drho (g.T y)) (g.perm j) =
      g.sgn j * matVecMul (ω.a y).transpose (F.drho y) j := by
    have e : (g.pair F).drho (g.T y) = matVecMul g.O (F.drho y) := g.actVec_T _ _
    rw [ha, e, g.transpose_conj, g.matVecMul_conj, g.coord_O]
  have h2 : (g.pair F).rho (g.T y) * ω'.b m (g.T y) (g.perm j) =
      g.sgn j * (F.rho y * ω.b m y j) := by
    have e : (g.pair F).rho (g.T y) = F.rho y := g.actScalar_T _ _
    rw [e, hb, g.coord_O]
    ring
  have h3 : (∑ i, (g.pair F).dh i (g.perm j) (g.T y) i) =
      g.sgn j * ∑ i, F.dh i j y i := by
    rw [← Equiv.sum_comp g.perm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (g.pair F).dh (g.perm i) (g.perm j) =
        actVec g.O g.z (fun y => ∑ k : Fin d, ∑ l : Fin d,
          (g.O (g.perm i) k * g.O (g.perm j) l) • F.dh k l y) := rfl
    rw [e, g.actVec_T, g.sum_entries_perm (fun k l => F.dh k l y), g.coord_O]
    change g.sgn i * (g.sgn i * g.sgn j * F.dh i j y i) = g.sgn j * F.dh i j y i
    linear_combination (g.sgn j * F.dh i j y i) * g.sgn_mul_self i
  unfold gaugedDrift
  rw [h1, h2, h3]
  ring

/-- **The residual of the moved stage state** is the moved residual, a.e. -/
theorem residual_move (hd : 1 ≤ d) {st st' : State d} {ω ω' : Realization d}
    (hM : g.Moved st st' ω ω') (hF : st.fields.IsRepresentative)
    (hF' : st'.fields.IsRepresentative) (m : ℕ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      st'.residual ω' m (g.T y) = matVecMul g.O (st.residual ω m y) := by
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hG := g.isRepresentative_pair hF
  have hrho : (g.pair st.fields).rho = st'.fields.rho := g.funext_T fun y => by
    rw [hM.rho]
    exact g.actScalar_T _ _
  have hh : (g.pair st.fields).h = st'.fields.h := g.funext_T fun y => by
    rw [hM.h]
    exact g.actMat_T _ _
  have h1 : (g.pair st.fields).drho =ᵐ[volume] st'.fields.drho :=
    updCov_weakGradient_ae_unique hq (fun K hK => (hG.2.2.2.2 K hK).1)
      (fun K hK => (hF'.2.2.2.2 K hK).1) (hrho ▸ hG.2.2.1) hF'.2.2.1
  have h2 (i j : Fin d) : (g.pair st.fields).dh i j =ᵐ[volume] st'.fields.dh i j :=
    updCov_weakGradient_ae_unique hq (fun K hK => (hG.2.2.2.2 K hK).2 i j)
      (fun K hK => (hF'.2.2.2.2 K hK).2 i j) (hh ▸ hG.2.2.2.1 i j) (hF'.2.2.2.1 i j)
  have h2' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j,
      (g.pair st.fields).dh i j x = st'.fields.dh i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h2 i j
  filter_upwards [(g.ae_iff _).mp h1, (g.ae_iff _).mp h2'] with y e1 e2
  change gaugedDrift ω'.a (ω'.b m) st'.fields.rho st'.fields.drho st'.fields.dh (g.T y) =
    matVecMul g.O (gaugedDrift ω.a (ω.b m) st.fields.rho st.fields.drho st.fields.dh y)
  rw [← g.gaugedDrift_pair hM.a hM.b st.fields m y, hrho]
  unfold gaugedDrift
  simp only [e1, e2]

end UpdCovMotion

/-- The mask `𝒫_n^-` is open when the holes of stage `n` are. -/
theorem updCov_isOpen_mask (c : RepairCtx d) (n : ℕ)
    (h : ∀ D ∈ c.holes n, IsOpen D.carrier) : IsOpen (c.mask n) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨q, hq, B, hB, hxB⟩ := hx
  refine ⟨c.regionAt n B, fun y hy => ⟨q, hq, B, hB, hy⟩, ?_, hxB⟩
  obtain ⟨z, r, -, rfl⟩ := hB
  refine IsOpen.union ?_ (isOpen_biUnion fun D hD => isOpen_iUnion fun _ => h D hD)
  have hc : Continuous fun y : Vec d => vecEuclideanNorm (y - z) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  exact isOpen_lt hc continuous_const

end IsotropicDrift.UpdateCovariance

end

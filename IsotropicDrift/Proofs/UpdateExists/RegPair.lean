/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegDeltaLp
public import IsotropicDrift.Proofs.UpdateExists.RegCalc

/-!
# The linear pair has a continuous `W^{1,2d}_loc` representative (Section 11)

For data satisfying the linear block, `ρ = χ_lin ρ_n` and `h = χ_lin h_n + Σ_ν(𝕛_ν + Σ_D P_{ν,D})`
agree a.e. with a representative field pair (`FieldPair.IsRepresentative`): continuous, with weak
gradients in `L^{2d}` on bounded sets.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

theorem linb_linW2d_of_rep (hd : 0 < d) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn univ f Df)
    (hDf : ∀ K : Set (Vec d), Bornology.IsBounded K → ∀ i,
      MemLp (fun x => Df x i) (2 * d : ℕ) (volume.restrict K)) : LinW2d f Df := by
  have h2 : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hD : ∀ k, MemLpLocOn univ (2 * d : ℕ) (fun x => Df x k) := fun k K hK _ =>
    hDf K hK.isBounded k
  exact ⟨⟨linb_memLpLocOn_two_of h2 (linb_memLpLocOn_of_cont hf),
    fun k => linb_memLpLocOn_two_of h2 (hD k), hw⟩, linb_memLpLocOn_of_cont hf, hD⟩

/-- **The linear pair has a continuous `W^{1,2d}_loc` representative** (Section 11). -/
theorem linb_pair_regular (hd : 3 ≤ d) (hΦ : MollifierSpec kit.mollifier)
    (hG : UpdResGeom p n st) (hA : ∀ ν < nSub d, UpdResAE p kit dat n σ Pm st ω ν)
    (hdat : UpdateLinearBlock p kit dat n σ Pm st ω)
    (hcl : LinPatchClauses p kit dat n σ Pm st ω) {B : ℝ}
    (hpsi : ∀ ν < nSub d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      |psiNu p dat n σ Pm st ω ν x| ≤ B) (hrep : st.fields.IsRepresentative) :
    ∃ F : FieldPair d, F.IsRepresentative ∧ F.rho =ᵐ[volume] rhoLin p dat n σ Pm st ω ∧
      F.h =ᵐ[volume] hLin p kit dat n σ Pm st ω := by
  classical
  have hd0 : 0 < d := by omega
  choose! Dc DH hD using fun ν (hν : ν ∈ Finset.range (nSub d)) =>
    linb_delta_regular hd hΦ hG hA hdat hcl hpsi ν (Finset.mem_range.mp hν)
  -- `χ_lin` and the entries of `Σ_ν Δh_ν`
  have hχ : LinW2d (chiLin p dat n σ Pm st ω) (fun x => ∑ ν ∈ Finset.range (nSub d), Dc ν x) := by
    have h := (LinW2d.one (d := d)).add (LinW2d.finset_sum (Finset.range (nSub d))
      (f := updResDeltaChi p dat n σ Pm st ω) (Df := Dc)
      fun ν hν => ⟨(hD ν hν).1, (hD ν hν).2.1, (hD ν hν).2.2.1⟩)
    simp only [zero_add] at h
    exact h
  have hJ (i j : Fin d) : LinW2d (fun x => ∑ ν ∈ Finset.range (nSub d),
      updResDeltaH p kit dat n σ Pm st ω ν x i j) (fun x => ∑ ν ∈ Finset.range (nSub d), DH ν i j x) :=
    LinW2d.finset_sum (Finset.range (nSub d)) fun ν hν =>
      ⟨(hD ν hν).2.2.2 i j |>.1, (hD ν hν).2.2.2 i j |>.2.1, (hD ν hν).2.2.2 i j |>.2.2⟩
  -- continuous representatives
  obtain ⟨χt, hχt, hχae, hχW⟩ := hχ.exists_continuous hd
  choose! Jt hJt hJae hJW using fun i j => (hJ i j).exists_continuous hd
  set Dχ : Vec d → Vec d := fun x => ∑ ν ∈ Finset.range (nSub d), Dc ν x with hDχ
  set DJ : Fin d → Fin d → Vec d → Vec d := fun i j x =>
    ∑ ν ∈ Finset.range (nSub d), DH ν i j x with hDJ
  -- the stage fields
  obtain ⟨hρc, hhc, hρw, hhw, hLp⟩ := hrep
  have hρ : LinW2d st.fields.rho st.fields.drho :=
    linb_linW2d_of_rep hd0 hρc hρw fun K hK => (hLp K hK).1
  have hhij (i j : Fin d) : LinW2d (fun x => st.fields.h x i j) (st.fields.dh i j) :=
    linb_linW2d_of_rep hd0 ((continuous_apply j).comp ((continuous_apply i).comp hhc)) (hhw i j)
      fun K hK => (hLp K hK).2 i j
  have hρprod := LinW2d.mul hd0 hχW hρ hχt hρc
  have hhprod (i j : Fin d) := (LinW2d.mul hd0 hχW (hhij i j) hχt
    ((continuous_apply j).comp ((continuous_apply i).comp hhc))).add (hJW i j)
  let F : FieldPair d :=
    ⟨fun x => χt x * st.fields.rho x, fun x => χt x • st.fields.drho x + st.fields.rho x • Dχ x,
      fun x => Matrix.of fun i j => χt x * st.fields.h x i j + Jt i j x,
      fun i j x => (χt x • st.fields.dh i j x + st.fields.h x i j • Dχ x) + DJ i j x⟩
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hχt.mul hρc
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (hχt.mul ((continuous_apply j).comp ((continuous_apply i).comp hhc))).add (hJt i j)
  · exact hρprod.1.2.2
  · intro i j
    exact (hhprod i j).1.2.2
  · intro K hK
    refine ⟨fun k => ?_, fun i j k => ?_⟩
    · exact (hρprod.2.2 k (closure K) hK.isCompact_closure (subset_univ _)).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    · exact ((hhprod i j).2.2 k (closure K) hK.isCompact_closure (subset_univ _)).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
  · filter_upwards [hχae] with x hx
    change χt x * st.fields.rho x = chiLin p dat n σ Pm st ω x * st.fields.rho x
    rw [hx]
  · have hJall : ∀ᵐ x ∂volume, ∀ i j : Fin d, Jt i j x = ∑ ν ∈ Finset.range (nSub d),
        updResDeltaH p kit dat n σ Pm st ω ν x i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hJae i j
    filter_upwards [hχae, hJall] with x hx hJx
    ext i j
    change χt x * st.fields.h x i j + Jt i j x = hLin p kit dat n σ Pm st ω x i j
    rw [hJx i j, hx, updRes_hLin_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegPair
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateBounds.HoleCount

/-!
# The linear pair is skew (Section 11)

`h_n` is skew, `𝕛_ν` is skew entrywise by construction, and `P_{ν,D}` is skew a.e.
(`l.patch`(a)); so the continuous representative of `h = h_lin` is skew everywhere.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- **`P_{ν,D}` is skew** (`l.patch`(a), Section 11), for data satisfying the linear block. -/
theorem linb_patch_skew (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
        ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew ((dat.lin ν D).P x) := by
  refine trialClose_forParamsK_of_hierarchy (patch_a hd)
    (Ψ₂ := fun _ K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun _ => updRes_geometry hd) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hpatch hgeo dat n σ Pm st ω hH hω hrep hρ hskew hH3
    hdat ν hν D hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨hDo, -, hR, -⟩ := (hgeo E η Lam n st hH).hole D hD.1
  have hlin := (hdat.2.2.2.2 ν hν).2.2.2.1 D hD
  have hPH := patchHyp_of_state (p := p) hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hR
    (fun x hx => (hD.2.2.2 x hx).1)
  obtain ⟨-, hrest⟩ := hpatch n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho
    st.fields.drho st.fields.h st.fields.dh hPH
  obtain ⟨-, hmain⟩ := hrest _ _ _ _ hlin.1
  have hall := hmain _ hlin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h8, _⟩ := hall
  exact h8

/-- A finite-support sum of skew matrices is skew. -/
theorem linb_finsum_skew {ι : Type*} {s : Set ι} {f : ι → Mat d}
    (h : ∀ i ∈ s, (f i).transpose = -f i) :
    (∑ᶠ i ∈ s, f i).transpose = -∑ᶠ i ∈ s, f i := by
  classical
  by_cases hfin : (s ∩ Function.support f).Finite
  · rw [← finsum_mem_inter_support f s, finsum_mem_eq_finite_toFinset_sum f hfin,
      Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => h i (hfin.mem_toFinset.mp hi).1
  · have hinf : (s ∩ Function.support f).Infinite := hfin
    rw [finsum_mem_eq_zero_of_infinite hinf]
    simp

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

theorem linb_jjNu_skew (ν : ℕ) (x : Vec d) :
    (jjNu p kit dat n σ Pm st ω ν x).transpose = -jjNu p kit dat n σ Pm st ω ν x := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, jjNu, Matrix.of_apply]
  ring

/-- `h_lin` is skew a.e. -/
theorem linb_hLin_skew_ae (hG : UpdResGeom p n st)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hP : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew ((dat.lin ν D).P x)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      (hLin p kit dat n σ Pm st ω x).transpose = -hLin p kit dat n σ Pm st ω x := by
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hall : ∀ ν ∈ Finset.range (nSub d), ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∀ D ∈ selectedHoles p n Pm st ω, ((dat.lin ν D).P x).transpose = -(dat.lin ν D).P x :=
    fun ν hν => (ae_ball_iff hcount).mpr fun D hD => hP ν (Finset.mem_range.mp hν) D hD
  filter_upwards [(Filter.eventually_all_finset _).mpr hall] with x hx
  unfold hLin
  rw [Matrix.transpose_add, Matrix.transpose_smul, hskew x, Matrix.transpose_sum, smul_neg,
    neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Matrix.transpose_add, linb_jjNu_skew, linb_finsum_skew (hx ν hν), neg_add]

end IsotropicDrift.Construction

end

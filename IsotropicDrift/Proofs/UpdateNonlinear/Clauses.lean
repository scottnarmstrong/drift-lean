/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.NlData
public import IsotropicDrift.Proofs.UpdateGauge.Final
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.UpdateGauge.PatchUnique
import IsotropicDrift.Proofs.UpdateNonlinear.SkewFinsum

/-!
# The clauses of `l.patch`(a) that the generation loop uses

`PatchAUsed p kit C` is the part of the conclusion of `l.patch`(a) (Section 11; the theorem
`patch_a_strong`) which Step 1 and Step 2 of `p.update` use: the Dirichlet part `d_F`, `w = v + d_F`
on `D`, `w = 0` off `B_{1.45 r_D}`, `P` skew and `W^{1,2d}`, `w ∈ W^{1,2d}`, the equation with the
error and the position of the error. `nlClauses_of_used` and `linClauses_of_used` read off
`NlPatchClauses`, `LinPatchClauses` and the skewness of the corrections.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The conclusion of `l.patch`(a) which the loop uses, at the parameters `p`, `kit`, `C`. -/
@[expose] def PatchAUsed (p : ConstructionParams d) (kit : Kit d) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
    ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
      (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p C n H tr D a ρ Dρ h Dh →
    ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
      PatchData D (gaugedCoeff a ρ h) F v Dv ξ →
    ∀ out : PatchOut d,
      IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F v Dv ξ out →
      ∃ (dF : Vec d → ℝ) (DdF Dw : Vec d → Vec d) (DP : Fin d → Fin d → Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
        (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → out.w x = 0) ∧
        (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
        IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
        MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
        PDE.HasWeakGradientOn Set.univ out.w Dw ∧
        (∀ᵐ x ∂volume, matTVec (gaugedCoeff a ρ h x) (Dw x) - colDiv DP x =
          -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
        (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
            ⋃ D' ∈ holes p H, D'.carrier) ∨ out.E x = 0)

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {C : ℝ}

/-- **The nonlinear clauses** (Section 11) and the skewness of `P'_D`, at a hole `D` of the
hierarchy with `PatchHyp` for `(a, ρ_g, h_g)` at `tr = 2`. -/
theorem nlClauses_of_used (hd : 3 ≤ d) (hA : PatchAUsed p kit C)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {D : Hole d} (hDh : D ∈ holes p st.labels)
    (hDo : IsOpen D.carrier) (hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius))
    {g : ℕ} {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hPH : PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh) :
    NlPatchClauses p kit dat n st ω g D ∧ ∀ u Du,
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
        (vecIndicator D.carrier (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du →
      IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
        (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (dat.nl g D) → ∀ᵐ x ∂volume, IsSkew ((dat.nl g D).P x) := by
  refine ⟨fun u Du hdir hpo => ?_, fun u Du hdir hpo => ?_⟩
  · obtain ⟨dF, DdF, Dw, DP, hdF, hw3, h5, -, h9, h10, h11, h12, h13, h14⟩ :=
      hA n st.labels hH D 2 hDh (Or.inr rfl) ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh hPH _ _ _ _
        hpo.1 (dat.nl g D) hpo
    refine ⟨Dw, DP, h10, h11, h12, h9, h5, ?_, h14, ?_⟩
    · filter_upwards [h13] with x hx
      simpa only [sub_zero] using hx
    · have hsub := patch_sub_one_ae_eq hd hDo hPH hpo.1.1 hdF hdir
      filter_upwards [hw3, ae_restrict_of_ae_restrict_of_subset hDB hsub] with x h1 h2
      rw [h1]
      simp only [zero_add]
      linarith only [h2]
  · obtain ⟨dF, DdF, Dw, DP, hdF, hw3, h5, h8, -⟩ :=
      hA n st.labels hH D 2 hDh (Or.inr rfl) ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh hPH _ _ _ _
        hpo.1 (dat.nl g D) hpo
    exact h8

/-- **The linear clauses** (Section 11) and the skewness of `P_{ν,D}`, at a selected hole, with
`PatchHyp` for `(a, ρ_n, h_n)` at `tr = 0`. -/
theorem linClauses_of_used (hA : PatchAUsed p kit C)
    (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hPH : ∀ D ∈ selectedHoles p n Pm st ω, ∃ (Dρ : Vec d → Vec d)
      (Dh : Fin d → Fin d → Vec d → Vec d),
      PatchHyp p C n st.labels 0 D ω.a st.fields.rho Dρ st.fields.h Dh) :
    LinPatchClauses p kit dat n σ Pm st ω ∧
      ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume, IsSkew ((dat.lin ν D).P x) := by
  refine ⟨fun ν hν D hD => ?_, fun ν hν D hD => ?_⟩
  · obtain ⟨Dρ, Dh, hPHv⟩ := hPH D hD
    have hpo := ((hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD)
    obtain ⟨dF, DdF, Dw, DP, -, -, h5, -, h9, h10, h11, h12, h13, h14⟩ :=
      hA n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho Dρ st.fields.h Dh hPHv _ _ _ _
        hpo.1 (dat.lin ν D) hpo
    exact ⟨Dw, DP, h10, h11, h12, h9, h5, h13, h14⟩
  · obtain ⟨Dρ, Dh, hPHv⟩ := hPH D hD
    have hpo := ((hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD)
    obtain ⟨dF, DdF, Dw, DP, -, -, -, h8, -⟩ :=
      hA n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho Dρ st.fields.h Dh hPHv _ _ _ _
        hpo.1 (dat.lin ν D) hpo
    exact h8

end IsotropicDrift.Construction

end

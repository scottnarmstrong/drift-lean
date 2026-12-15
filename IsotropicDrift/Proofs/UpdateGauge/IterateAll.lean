/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.IterateStep
public import IsotropicDrift.Proofs.UpdateResidual.Statements

/-!
# The invariant for all generations (Section 11)

The invariant holds for the linear pair, by (e.upd.lin) (`nlInv_zero`), and passes from one
generation to the next (`nlInv_succ`), so it holds after every generation `g ≤ n - 8`
(`nlInv_all`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- Two weak gradients of the same function which agree a.e. give a.e. equal drifts. -/
theorem gaugedDrift_congr_grad_ae {a : Vec d → Mat d} {b : Vec d → Vec d} {ρ : Vec d → ℝ}
    {Dρ Dρ' : Vec d → Vec d} {Dh Dh' : Fin d → Fin d → Vec d → Vec d}
    (hρ : Dρ =ᵐ[volume] Dρ') (hh : ∀ i j, Dh i j =ᵐ[volume] Dh' i j) :
    gaugedDrift a b ρ Dρ Dh =ᵐ[volume] gaugedDrift a b ρ Dρ' Dh' := by
  filter_upwards [hρ, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hh i j] with x hx hy
  funext j
  simp only [gaugedDrift, hx, hy]

/-- **The invariant for the linear pair** (Section 11, from (e.upd.lin)): nothing is treated
yet, and on the selected holes the residual is `ρ_lin Δb_n`. -/
theorem nlInv_zero (hgen : ∀ D ∈ holes p st.labels, holeGen p st.labels D ≤ n)
    (hdat : IsUpdateData p kit dat n σ Pm st ω) {Dρ : Vec d → Vec d}
    {Dh : Fin d → Fin d → Vec d → Vec d}
    (hreg : UpdResBdd (rhoLin p dat n σ Pm st ω) Dρ)
    (hregh : ∀ i j, UpdResBdd (fun x => hLin p kit dat n σ Pm st ω x i j) (Dh i j))
    (hon : ∀ D ∈ selectedHoles p n Pm st ω, ∀ᵐ x ∂volume.restrict D.carrier,
      gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh x =
        (chiLin p dat n σ Pm st ω x * st.fields.rho x) • deltaB p n ω x) :
    NlInv p kit dat n Pm st ω 0 Dρ Dh
      (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (rhoLin p dat n σ Pm st ω) Dρ Dh) := by
  have hρ0 : dat.rhoSeq 0 =ᵐ[volume] rhoLin p dat n σ Pm st ω := hdat.2.2.2.2.2.1
  have hh0 : dat.hSeq 0 =ᵐ[volume] hLin p kit dat n σ Pm st ω := hdat.2.2.2.2.2.2.1
  have hcongr := gaugedDrift_congr_ae (a := ω.a) (b := ω.b (p.S.m (n + 1))) (Dρ := Dρ)
    (Dh := Dh) hρ0
  refine ⟨hreg.congr_ae (EventuallyEq.symm hρ0), fun i j => (hregh i j).congr_ae ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh0] with x hx
    rw [hx]
  · rintro D hD ⟨-, hlt⟩
    exact absurd hlt (not_lt.mpr (by rw [Nat.sub_zero]; exact hgen D hD.1))
  · intro D hD _
    filter_upwards [ae_restrict_of_ae hcongr, hon D hD, ae_restrict_of_ae hρ0] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  · filter_upwards [hcongr] with x hx _
    rw [hx]
    rfl

/-- **The invariant after every generation** `g ≤ n - 8` (Section 11). -/
theorem nlInv_all (hd : 3 ≤ d) (hG : UpdResGeom p n st)
    (hdisj : ∀ g, ∀ D ∈ nlPG p n Pm st ω g, ∀ D' ∈ nlPG p n Pm st ω g, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)))
    (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hcl : ∀ g, g < n - 8 → ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D)
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d} {e₀ : Vec d → Vec d}
    (h0 : NlInv p kit dat n Pm st ω 0 Dρ Dh e₀) :
    ∀ g, g ≤ n - 8 → ∃ (Dρ' : Vec d → Vec d) (Dh' : Fin d → Fin d → Vec d → Vec d),
      NlInv p kit dat n Pm st ω g Dρ' Dh' e₀ := by
  intro g
  induction g with
  | zero => exact fun _ => ⟨Dρ, Dh, h0⟩
  | succ g ih =>
    intro hg
    obtain ⟨Dρ', Dh', h⟩ := ih (by omega)
    exact nlInv_succ hd hG (hdisj g) hdat (by omega) (hcl g (by omega)) h

end IsotropicDrift.Construction

end

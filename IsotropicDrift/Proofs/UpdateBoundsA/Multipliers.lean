/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateBoundsA.Chain
public import IsotropicDrift.Proofs.UpdateBoundsA.Collapse

/-!
# The multipliers and skew terms of one generation (Section 11)

For the generation `g` of the nonlinear step, `m_g = ∏_{D ∈ PG g} (1 + w_D)` and
`Q_g = ∑_{D ∈ PG g} P'_D`; `χ_g = ρ_g/ρ_n` and `J_g = h_g - χ_g h_n` satisfy the recursions of
`Chain.lean`.
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
  (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)

/-- The passing holes of the generation step `g` (Section 11, `IsUpdateData`). -/
def passSet (g : ℕ) : Set (Hole d) :=
  {D | IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = n - g}

/-- `m_g(x) = ∏_{D ∈ PG g} (1 + w_D(x))`. -/
noncomputable def multG (g : ℕ) (x : PDE.Vec d) : ℝ :=
  ∏ᶠ D ∈ passSet p n Pm st ω g, (1 + (dat.nl g D).w x)

/-- `Q_g(x) = ∑_{D ∈ PG g} P'_D(x)`. -/
noncomputable def skewG (g : ℕ) (x : PDE.Vec d) : PDE.Mat d :=
  ∑ᶠ D ∈ passSet p n Pm st ω g, (dat.nl g D).P x

/-- `χ_g = ρ_g/ρ_n`. -/
noncomputable def chiG (g : ℕ) (x : PDE.Vec d) : ℝ := dat.rhoSeq g x / st.fields.rho x

/-- `J_g = h_g - χ_g h_n`. -/
noncomputable def jjG (g : ℕ) (x : PDE.Vec d) : PDE.Mat d :=
  dat.hSeq g x - chiG dat st g x • st.fields.h x

/-- The recursion of `χ_g` and `J_g` from that of `(ρ_g, h_g)`. -/
theorem chi_jj_succ {g : ℕ} {x : PDE.Vec d} (hρ : st.fields.rho x ≠ 0)
    (h1 : dat.rhoSeq (g + 1) x = multG p dat n Pm st ω g x * dat.rhoSeq g x)
    (h2 : dat.hSeq (g + 1) x = multG p dat n Pm st ω g x • dat.hSeq g x + skewG p dat n Pm st ω g x) :
    chiG dat st (g + 1) x = multG p dat n Pm st ω g x * chiG dat st g x ∧
      jjG dat st (g + 1) x = multG p dat n Pm st ω g x • jjG dat st g x + skewG p dat n Pm st ω g x := by
  have hc : chiG dat st (g + 1) x = multG p dat n Pm st ω g x * chiG dat st g x := by
    unfold chiG
    rw [h1]; field_simp
  refine ⟨hc, ?_⟩
  unfold jjG
  rw [h2, hc, mul_smul, smul_sub]
  abel

end IsotropicDrift.Construction

end

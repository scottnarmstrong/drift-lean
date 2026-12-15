/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Induction
public import IsotropicDrift.Proofs.UpdateBoundsA.Pointwise

/-!
# The bounds of "Bounds in (a)" for one realization (Section 11)

From an `NlSetup`, the facts of Lemma `l.patch`(b) at the passing holes (`hstep`) and the
continuity of the fields, the bounds on the final pair `(ρ', h')`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- **Step 2, bounds in (a)** at one realization, almost everywhere form: `‖χ - 1‖ ≤ B/2` (everywhere,
by continuity), and off `𝒲₄`: `|𝕛'| ≤ B/2`, `|ρ' - ρ_n| + |h' - h_n| ≤ c_eff 2^{-(n+4)}`,
`|ρ' a - h' - Id| ≤ 2 c_eff`. -/
theorem NlSetup.bounds_det (S : NlSetup p dat n Pm st ω B e)
    (hstep : ∀ g < n - 8, ∀ D ∈ passSet p n Pm st ω g, Q1 dat st g D → Q2 p dat n st ω g D →
      HoleFacts p dat n st e g D)
    {upd : FieldPair d} (hrho : upd.rho =ᵐ[volume] dat.rhoSeq (n - 8))
    (hh : upd.h =ᵐ[volume] dat.hSeq (n - 8))
    (hcr : Continuous upd.rho) (hcrn : Continuous st.fields.rho) :
    (∀ x, |upd.rho x / st.fields.rho x - 1| ≤ B / 2) ∧
    (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n st.labels 4 →
      OpNormLe (upd.h x - (upd.rho x / st.fields.rho x) • st.fields.h x) (B / 2)) ∧
    (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n st.labels 4 →
      (|upd.rho x - st.fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
        OpNormLe (upd.h x - st.fields.h x)
          (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) - |upd.rho x - st.fields.rho x|)) ∧
      OpNormLe (gaugedCoeff ω.a upd.rho upd.h x - 1) (2 * p.K.cEff)) := by
  have hF := S.factsUpTo hstep (n - 8) le_rfl
  have hfin := S.final hF
  have hcont : Continuous fun x => |upd.rho x / st.fields.rho x - 1| := by
    refine (Continuous.abs ((hcr.div hcrn fun x => (S.rho_pos x).ne').sub continuous_const))
  refine ⟨?_, ?_, ?_⟩
  · refine forall_of_ae_closed (T := {x | |upd.rho x / st.fields.rho x - 1| ≤ B / 2})
      (isClosed_le hcont continuous_const) ?_
    filter_upwards [hfin, hrho] with x hx hr
    show |upd.rho x / st.fields.rho x - 1| ≤ B / 2
    rw [hr]; exact hx.1
  · filter_upwards [hfin, hrho, hh] with x hx hr hh' hx4
    have := (hx.2 hx4).1
    rw [hr, hh']; exact this
  · filter_upwards [hfin, hrho, hh] with x hx hr hh' hx4
    have h1 := (hx.2 hx4).2.1
    have h2 : OpNormLe (dat.rhoSeq (n - 8) x • ω.a x - dat.hSeq (n - 8) x - 1) (2 * p.K.cEff) :=
      (hx.2 hx4).2.2
    refine ⟨?_, ?_⟩
    · rw [hr, hh']; exact h1
    · change OpNormLe (upd.rho x • ω.a x - upd.h x - 1) _
      rw [hr, hh']; exact h2

end IsotropicDrift.Construction

end

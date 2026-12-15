/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Moved
public import IsotropicDrift.Proofs.RecordsEquivariant.FieldShift

/-!
# The incoming residual under a translation (`p.records`(v), Section 13)

If the updated pair at `ω(· + z)` has the translated values and both pairs are representatives,
their weak gradients agree almost everywhere, and the incoming residual of step `n` at `ω(· + z)`
is the translate of the incoming residual at `ω`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The weak gradients of a translated representative are the translated gradients, a.e. -/
theorem fieldPair_shift_gradients (hd : 1 ≤ d) (z : Fin d → ℤ) {F Fz : FieldPair d}
    (hF : F.IsRepresentative) (hFz : Fz.IsRepresentative) (hρ : Fz.rho = shiftField z F.rho)
    (hh : Fz.h = shiftField z F.h) :
    Fz.drho =ᵐ[volume] shiftField z F.drho ∧
      ∀ i j, Fz.dh i j =ᵐ[volume] shiftField z (F.dh i j) := by
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  refine ⟨?_, fun i j => ?_⟩
  · refine hasWeakGradient_ae_unique_loc (u := Fz.rho) (fun i => ?_) (fun i => ?_) hFz.2.2.1 ?_
    · exact locallyIntegrable_of_memLp_bounded hq fun K hK => (hFz.2.2.2.2 K hK).1 i
    · exact locallyIntegrable_of_memLp_bounded hq
        (memLp_shiftField_bounded z (f := fun x => F.drho x i) fun K hK => (hF.2.2.2.2 K hK).1 i)
    · rw [hρ]
      exact hasWeakGradientOn_shiftField hF.2.2.1 z
  · refine hasWeakGradient_ae_unique_loc (u := fun x => Fz.h x i j) (fun k => ?_) (fun k => ?_)
      (hFz.2.2.2.1 i j) ?_
    · exact locallyIntegrable_of_memLp_bounded hq fun K hK => (hFz.2.2.2.2 K hK).2 i j k
    · exact locallyIntegrable_of_memLp_bounded hq
        (memLp_shiftField_bounded z (f := fun x => F.dh i j x k)
          fun K hK => (hF.2.2.2.2 K hK).2 i j k)
    · have : (fun x => Fz.h x i j) = shiftField z (fun x => F.h x i j) := by
        funext x
        rw [hh]
        rfl
      rw [this]
      exact hasWeakGradientOn_shiftField (hF.2.2.2.1 i j) z

theorem shiftField_apply_neg {E : Type*} (z : Fin d → ℤ) (g : Vec d → E) (x : Vec d) :
    shiftField z g (x + -latticePoint z) = g x := by
  simp [shiftField]

/-- The incoming residual of the updated pair at `ω(· + z)` is the translate of that at `ω`. -/
theorem normMoved_shift (hd : 1 ≤ d) {p : ConstructionParams d}
    {good : ℕ → (Fin d → ℤ) → Realization d → Prop} {run : Run d} {ω : Realization d}
    (z : Fin d → ℤ) (h : ℕ)
    (hF : (run.upd h ω).IsRepresentative) (hFz : (run.upd h (ω.shift z)).IsRepresentative)
    (hρ : (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho)
    (hh : (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h) :
    RepairCtx.NormMoved (Motion.shift z) (RepairCtx.ofRun p good run ω)
      (RepairCtx.ofRun p good run (ω.shift z)) h := by
  obtain ⟨hdr, hdh⟩ := fieldPair_shift_gradients hd z hF hFz hρ hh
  have hmp := (measurePreserving_add_right volume (-latticePoint z) :
    MeasurePreserving (fun x : Vec d => x + -latticePoint z) volume volume).quasiMeasurePreserving
  have h1 := hmp.ae hdr
  have h2 := hmp.ae (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hdh i j)
  filter_upwards [h1, h2] with x hx1 hx2
  congr 1
  funext j
  have ha : (ω.shift z).a = shiftField z ω.a := rfl
  have hb : ∀ m, (ω.shift z).b m = shiftField z (ω.b m) := fun _ => rfl
  simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift, RepairCtx.ofRun, Motion.shift_apply,
    ha, hb, hx1, hx2, hρ, shiftField_apply_neg]

end IsotropicDrift.Construction

end

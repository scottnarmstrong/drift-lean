/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous field representatives and uniqueness of weak gradients
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The initial pair has continuous values and zero weak gradients. -/
theorem FieldPair.one_isRepresentative : (FieldPair.one : FieldPair d).IsRepresentative := by
  refine ⟨continuous_const, continuous_const, ?_, ?_, ?_⟩
  · simpa only [FieldPair.one, fderiv_const_apply, zero_apply, Pi.zero_def] using
      (PDE.HasWeakGradientOn.of_contDiff (U := (Set.univ : Set (PDE.Vec d)))
        (f := fun _ => (1 : ℝ)) contDiff_const)
  · intro i j
    simpa only [FieldPair.one, Matrix.zero_apply, fderiv_const_apply, zero_apply, Pi.zero_def] using
      (PDE.HasWeakGradientOn.of_contDiff (U := (Set.univ : Set (PDE.Vec d)))
        (f := fun _ => (0 : ℝ)) contDiff_const)
  · exact fun _ _ => ⟨fun _ => MemLp.zero, fun _ _ _ => MemLp.zero⟩

private theorem weakGradient_ae_eq {u v : PDE.Vec d → ℝ} {Du Dv : PDE.Vec d → PDE.Vec d}
    (hd : 3 ≤ d) (hu : Continuous u) (hv : Continuous v) (huv : u =ᵐ[volume] v)
    (hDu : PDE.HasWeakGradientOn Set.univ u Du) (hDv : PDE.HasWeakGradientOn Set.univ v Dv)
    (hLu : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => Du x i) (2 * d : ℕ) (volume.restrict K))
    (hLv : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => Dv x i) (2 * d : ℕ) (volume.restrict K)) :
    Du =ᵐ[volume] Dv := by
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hLoc {D : PDE.Vec d → PDE.Vec d}
      (hL : ∀ K : Set (PDE.Vec d), Bornology.IsBounded K →
        ∀ i, MemLp (fun x => D x i) (2 * d : ℕ) (volume.restrict K)) (i : Fin d) :
      LocallyIntegrableOn (fun x => D x i) Set.univ volume := by
    apply locallyIntegrableOn_univ.mpr
    apply locallyIntegrable_iff.mpr
    intro K hK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hL K hK.isBounded i).integrable hp
  have hi (i : Fin d) : (fun x => Du x i) =ᵐ[volume] fun x => Dv x i := by
    simpa only [Measure.restrict_univ] using
      PDE.HasWeakPartialDerivOn.ae_eq_of_ae_eq_value (i := i) isOpen_univ
        (hu.locallyIntegrable.locallyIntegrableOn _) (hv.locallyIntegrable.locallyIntegrableOn _)
        (hLoc hLu i) (hLoc hLv i) (by simpa only [Measure.restrict_univ] using huv)
        (hDu i) (hDv i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- Two representatives with equal field values a.e. agree everywhere in their values and a.e.
in their weak gradients (Section 13). -/
theorem FieldPair.IsRepresentative.eq_of_ae_eq {F G : FieldPair d}
    (hF : F.IsRepresentative) (hG : G.IsRepresentative) (hd : 3 ≤ d)
    (hρ : F.rho =ᵐ[volume] G.rho) (hh : F.h =ᵐ[volume] G.h) :
    F.rho = G.rho ∧ F.h = G.h ∧ F.drho =ᵐ[volume] G.drho ∧
      ∀ i j, F.dh i j =ᵐ[volume] G.dh i j := by
  obtain ⟨hFρ, hFh, hFDρ, hFDh, hFL⟩ := hF
  obtain ⟨hGρ, hGh, hGDρ, hGDh, hGL⟩ := hG
  refine ⟨Measure.eq_of_ae_eq hρ hFρ hGρ, Measure.eq_of_ae_eq hh hFh hGh,
    weakGradient_ae_eq hd hFρ hGρ hρ hFDρ hGDρ
      (fun K hK => (hFL K hK).1) (fun K hK => (hGL K hK).1), ?_⟩
  intro i j
  exact weakGradient_ae_eq hd
    ((continuous_apply j).comp ((continuous_apply i).comp hFh))
    ((continuous_apply j).comp ((continuous_apply i).comp hGh))
    (hh.mono fun x hx => congrFun (congrFun hx i) j) (hFDh i j) (hGDh i j)
    (fun K hK => (hFL K hK).2 i j) (fun K hK => (hGL K hK).2 i j)

end IsotropicDrift.Construction

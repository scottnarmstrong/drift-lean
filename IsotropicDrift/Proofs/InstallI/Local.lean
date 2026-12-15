/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.Gauge.LocalAlgebra
import PDEFoundation.Sobolev.W1p.Algebra
import PDEFoundation.Sobolev.WeakDerivative.Congruence
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
import PDEFoundation.Sobolev.W1p.Mean
import IsotropicDrift.Foundations.RunObligations.InstallSobolev
public import IsotropicDrift.Construction.Install

/-!
# Local Sobolev calculus on an open set for the installation identity (Section 13)

`LocSob V f Df` records `f ∈ W^{1,2d}_loc(V)` with weak gradient `Df`, locally `L^{2d}`. It is
closed under sums, differences and products (`localSobolev_mul`), contains constants, and
the weak gradient is unique a.e. on `V`.
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set IsotropicDrift.Foundations
open scoped ENNReal

variable {d : ℕ}

/-- `f ∈ W^{1,2d}_loc(V)` with weak gradient `Df`, each component locally in `L^{2d}`. -/
def LocSob (V : Set (Vec d)) (f : Vec d → ℝ) (Df : Vec d → Vec d) : Prop :=
  W1pLoc V (ENNReal.ofReal (2 * d)) f ∧ HasWeakGradientOn V f Df ∧
    ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Df x i)

theorem ofReal_two_mul_eq (d : ℕ) : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ENNReal.ofReal_natCast]

theorem one_le_ofReal_two_mul {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
  have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hr])

namespace LocSob

theorem mul (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V) {f g : Vec d → ℝ}
    {Df Dg : Vec d → Vec d} (hf : LocSob V f Df) (hg : LocSob V g Dg) :
    LocSob V (fun x => f x * g x) (fun x i => f x * Dg x i + g x * Df x i) :=
  localSobolev_mul hd hV hf.1 hg.1 hf.2.1 hg.2.1 hf.2.2 hg.2.2

theorem add (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V) {f g : Vec d → ℝ}
    {Df Dg : Vec d → Vec d} (hf : LocSob V f Df) (hg : LocSob V g Dg) :
    LocSob V (fun x => f x + g x) (fun x i => Df x i + Dg x i) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d)) := ⟨one_le_ofReal_two_mul hd⟩
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  obtain ⟨v, hv, hdv⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hf.1 hf.2.1 hf.2.2
  obtain ⟨w, hw, hdw⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hg.1 hg.2.1 hg.2.2
  exact ⟨v + w, by rw [W1pFunction.add_toFun, hv, hw],
    by rw [W1pFunction.add_grad, hdv, hdw]; rfl⟩

theorem const (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V) (c : ℝ) :
    LocSob V (fun _ => c) (fun _ => 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d)) := ⟨one_le_ofReal_two_mul hd⟩
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  have hfin : IsFiniteMeasure (volumeOn U) :=
    ⟨by rw [volumeOn, Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  exact ⟨W1pFunction.const (U := U) c, rfl, rfl⟩

theorem sub (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V) {f g : Vec d → ℝ}
    {Df Dg : Vec d → Vec d} (hf : LocSob V f Df) (hg : LocSob V g Dg) :
    LocSob V (fun x => f x - g x) (fun x i => Df x i - Dg x i) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d)) := ⟨one_le_ofReal_two_mul hd⟩
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  obtain ⟨v, hv, hdv⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hf.1 hf.2.1 hf.2.2
  obtain ⟨w, hw, hdw⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hg.1 hg.2.1 hg.2.2
  exact ⟨v - w, by rw [W1pFunction.sub_toFun, hv, hw],
    by rw [W1pFunction.sub_grad, hdv, hdw]; rfl⟩

/-- Conversion from the `ℕ`-exponent form used by the witnesses. -/
theorem of_isW1pLocOn {V : Set (Vec d)} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW1pLocOnWithGrad V (2 * d : ℕ) f Df) : LocSob V f Df := by
  unfold LocSob
  rw [ofReal_two_mul_eq]
  exact ⟨h.1, h.2.1, fun i K hK hKV => h.2.2 K hK hKV i⟩

/-- A.e. changes of the value and the gradient on `V`. -/
theorem congr_ae {V : Set (Vec d)} {f g : Vec d → ℝ} {Df Dg : Vec d → Vec d}
    (h : LocSob V f Df) (hfg : f =ᵐ[volumeOn V] g) (hD : Df =ᵐ[volumeOn V] Dg) :
    LocSob V g Dg := by
  refine ⟨h.1.congr_ae hfg, SobolevAdapt.hasWeakGradientOn_congr_ae h.2.1 hfg hD, fun i K hK hKV => ?_⟩
  refine (memLp_congr_ae ?_).mp (h.2.2 i K hK hKV)
  have hD' : Df =ᵐ[volumeOn K] Dg := ae_mono (Measure.restrict_mono_set _ hKV) hD
  filter_upwards [hD'] with x hx
  rw [hx]

/-- Restriction to an open subset. -/
theorem mono {V O : Set (Vec d)} (hO : IsOpen O) (hOV : O ⊆ V) {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (h : LocSob V f Df) : LocSob O f Df :=
  ⟨h.1.mono hOV, h.2.1.restrict hO hOV, fun i K hK hKO => h.2.2 i K hK (hKO.trans hOV)⟩

/-- A continuous function with a weak gradient in `L^{2d}` on compact sets, on an open set. -/
theorem of_continuous {V : Set (Vec d)} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn V f Df)
    (hD : ∀ K : Set (Vec d), IsCompact K → K ⊆ V → ∀ i,
      MemLp (fun x => Df x i) (ENNReal.ofReal (2 * d)) (volume.restrict K)) : LocSob V f Df := by
  refine ⟨?_, hw, fun i K hK hKV => hD K hK hKV i⟩
  intro U hU hUc hUV
  let u := installSobolevOn (p := ENNReal.ofReal (2 * d)) hUc hf.continuousOn
    (hw.restrict hU (subset_closure.trans hUV)) (fun i =>
      (hD (closure U) hUc hUV i).mono_measure (Measure.restrict_mono_set _ subset_closure))
  exact ⟨u, Filter.Eventually.of_forall (congrFun (installSobolevOn_toFun ..))⟩

end LocSob

end IsotropicDrift.Construction

end

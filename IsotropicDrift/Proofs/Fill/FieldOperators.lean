/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.CutoffSupported
public import IsotropicDrift.Proofs.Fill.ScalarOperators
public import IsotropicDrift.Proofs.Fill.FieldUniqueness
public import IsotropicDrift.Proofs.Fill.HierarchyL2
public import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
public import IsotropicDrift.Construction.KitFill

/-!
# The field fills `ℒ` and `ℒ*` as operators of a label set

The explicit square-integrable formulas are fixed by the label set. The operators of p.fill are
the extensions of these formulas to fields of the conjugate exponent: a pair of linear maps with a
bound in that norm that agrees with the formulas on square-integrable fields. Such a pair is
unique on the conjugate-exponent fields, so the operators are determined without choices
beyond the existence of one pair.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The explicit square-integrable formula for `ℒ`: the annular steps composed in increasing
generation through the occupied generations. -/
@[expose] noncomputable def fillForwardForm (hd : 3 ≤ d) (I : Set (Label d))
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) (fillFinset I)
    (by norm_num) (by norm_num) 7.8 8 (fillStage I) (fun _ => none) Y

/-- The explicit square-integrable formula for `ℒ*`: the adjoint steps in reverse order. -/
@[expose] noncomputable def fillReverseForm (I : Set (Label d)) (Z : Vec d → Vec d) : Vec d → Vec d :=
  fillAdjointThrough (fillFinset I) (hierarchyFillAdjointStep (fillFinset I) 7 7.8 8 9)
    (fillStage I + 1) Z

/-- A pair of operators realizing `ℒ`, `ℒ*` on the domain `Ω`: the cutoffs of the labels are
supported, and the operators agree with the explicit formulas on square-integrable fields and are
linear and bounded on fields of the conjugate exponent `(4d)'`. -/
@[expose] def FillFieldPair (hd : 3 ≤ d) (I : Set (Label d)) (Ω : Set (Vec d))
    (F A : (Vec d → Vec d) → Vec d → Vec d) : Prop :=
  FillCutoffSupported I 7 7.8 8 9 ∧
  (∀ Y, VecMemLp 2 Ω Y → F Y =ᵐ[volumeOn Ω] fillForwardForm hd I Y ∧
    A Y =ᵐ[volumeOn Ω] fillReverseForm I Y) ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ Y, VecMemLp (conjExp (4 * d)) Ω Y →
    (VecMemLp (conjExp (4 * d)) Ω (F Y) ∧
      vecLpNorm (conjExp (4 * d)) Ω (F Y) ≤ ENNReal.ofReal K * vecLpNorm (conjExp (4 * d)) Ω Y) ∧
    (VecMemLp (conjExp (4 * d)) Ω (A Y) ∧
      vecLpNorm (conjExp (4 * d)) Ω (A Y) ≤ ENNReal.ofReal K * vecLpNorm (conjExp (4 * d)) Ω Y)) ∧
  ∀ Y Z, VecMemLp (conjExp (4 * d)) Ω Y → VecMemLp (conjExp (4 * d)) Ω Z → ∀ c : ℝ,
    F (Y + c • Z) =ᵐ[volumeOn Ω] F Y + c • F Z ∧ A (Y + c • Z) =ᵐ[volumeOn Ω] A Y + c • A Z

theorem conjExp_four_mul_ne_top : conjExp (4 * d) ≠ ⊤ := ENNReal.ofReal_ne_top

theorem conjExp_four_mul_le_two (hd : 3 ≤ d) : conjExp (4 * d) ≤ 2 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [conjExp, ← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < 4 * (d : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hp]
  linarith

theorem one_le_conjExp_four_mul (hd : 3 ≤ d) : 1 ≤ conjExp (4 * d) := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [conjExp]
  apply ENNReal.one_le_ofReal.mpr
  have hp : 0 < 4 * (d : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hp]
  linarith

/-- Two pairs realizing the same formulas agree on all fields of the conjugate exponent. -/
theorem fillFieldPair_unique (hd : 3 ≤ d) {I : Set (Label d)} {Ω : Set (Vec d)}
    (hfin : volume Ω ≠ ⊤) {F A F' A' : (Vec d → Vec d) → Vec d → Vec d}
    (h : FillFieldPair hd I Ω F A) (h' : FillFieldPair hd I Ω F' A')
    {Y : Vec d → Vec d} (hY : VecMemLp (conjExp (4 * d)) Ω Y) :
    F Y =ᵐ[volumeOn Ω] F' Y ∧ A Y =ᵐ[volumeOn Ω] A' Y := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
  have : Fact (1 ≤ conjExp (4 * d)) := ⟨one_le_conjExp_four_mul hd⟩
  obtain ⟨-, hag, ⟨K, hK, hb⟩, hl⟩ := h
  obtain ⟨-, hag', ⟨K', hK', hb'⟩, hl'⟩ := h'
  have hKK : ∀ Y, VecMemLp (conjExp (4 * d)) Ω Y →
      (VecMemLp (conjExp (4 * d)) Ω (F Y) ∧
        vecLpNorm (conjExp (4 * d)) Ω (F Y) ≤ ENNReal.ofReal (max K K') * vecLpNorm (conjExp (4 * d)) Ω Y) ∧
      (VecMemLp (conjExp (4 * d)) Ω (A Y) ∧
        vecLpNorm (conjExp (4 * d)) Ω (A Y) ≤ ENNReal.ofReal (max K K') * vecLpNorm (conjExp (4 * d)) Ω Y) := by
    intro Y hY
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := hb Y hY
    exact ⟨⟨a₁, a₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩,
      ⟨b₁, b₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)⟩⟩
  have hKK' : ∀ Y, VecMemLp (conjExp (4 * d)) Ω Y →
      (VecMemLp (conjExp (4 * d)) Ω (F' Y) ∧
        vecLpNorm (conjExp (4 * d)) Ω (F' Y) ≤ ENNReal.ofReal (max K K') * vecLpNorm (conjExp (4 * d)) Ω Y) ∧
      (VecMemLp (conjExp (4 * d)) Ω (A' Y) ∧
        vecLpNorm (conjExp (4 * d)) Ω (A' Y) ≤ ENNReal.ofReal (max K K') * vecLpNorm (conjExp (4 * d)) Ω Y) := by
    intro Y hY
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := hb' Y hY
    exact ⟨⟨a₁, a₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩,
      ⟨b₁, b₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩⟩
  have hKm : 0 ≤ max K K' := (hK.trans (le_max_left _ _))
  refine ⟨?_, ?_⟩
  · refine fill_op_unique (conjExp_four_mul_ne_top) (conjExp_four_mul_le_two hd) F F' hKm
      (fun Y Z hY hZ c => (hl Y Z hY hZ c).1) (fun Y Z hY hZ c => (hl' Y Z hY hZ c).1)
      (fun Y hY => (hKK Y hY).1) (fun Y hY => (hKK' Y hY).1) ?_ hY
    intro Y hY2
    exact ((hag Y hY2).1).trans ((hag' Y hY2).1.symm)
  · refine fill_op_unique (conjExp_four_mul_ne_top) (conjExp_four_mul_le_two hd) A A' hKm
      (fun Y Z hY hZ c => (hl Y Z hY hZ c).2) (fun Y Z hY hZ c => (hl' Y Z hY hZ c).2)
      (fun Y hY => (hKK Y hY).2) (fun Y hY => (hKK' Y hY).2) ?_ hY
    intro Y hY2
    exact ((hag Y hY2).2).trans ((hag' Y hY2).2.symm)

open scoped Classical in
/-- Some pair realizing the formulas on the domain, and the identity otherwise. -/
noncomputable def fillFieldChoice (hd : 3 ≤ d) (I : Set (Label d)) (Ω : Set (Vec d)) :
    ((Vec d → Vec d) → Vec d → Vec d) × ((Vec d → Vec d) → Vec d → Vec d) :=
  if h : ∃ F A, FillFieldPair hd I Ω F A then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (fun Y => Y, fun Y => Y)

open scoped Classical in
/-- The operator `ℒ` of p.fill(i): a realizing pair on `Ω`, and the identity off `Ω`. -/
@[expose] noncomputable def fillL (hd : 3 ≤ d) (I : Set (Label d)) (Ω : Set (Vec d))
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  fun x => if x ∈ Ω then (fillFieldChoice hd I Ω).1 Y x else Y x

open scoped Classical in
/-- The operator `ℒ*` of p.fill(i): a realizing pair on `Ω`, and the identity off `Ω`. -/
@[expose] noncomputable def fillLs (hd : 3 ≤ d) (I : Set (Label d)) (Ω : Set (Vec d))
    (Y : Vec d → Vec d) : Vec d → Vec d :=
  fun x => if x ∈ Ω then (fillFieldChoice hd I Ω).2 Y x else Y x

/-- Realizing pairs are stable under almost-everywhere changes of the outputs. -/
theorem FillFieldPair.congr_ae {hd : 3 ≤ d} {I : Set (Label d)} {Ω : Set (Vec d)}
    (hfin : volume Ω ≠ ⊤) {F A F' A' : (Vec d → Vec d) → Vec d → Vec d}
    (h : FillFieldPair hd I Ω F A)
    (hF : ∀ Y, VecMemLp (conjExp (4 * d)) Ω Y → F' Y =ᵐ[volumeOn Ω] F Y)
    (hA : ∀ Y, VecMemLp (conjExp (4 * d)) Ω Y → A' Y =ᵐ[volumeOn Ω] A Y) :
    FillFieldPair hd I Ω F' A' := by
  obtain ⟨hsupp, hag, ⟨K, hK, hb⟩, hl⟩ := h
  have hmem {B C : Vec d → Vec d} {t : ℝ≥0∞} (hB : VecMemLp t Ω B) (e : C =ᵐ[volumeOn Ω] B) :
      VecMemLp t Ω C := fun i => (hB i).ae_eq (e.mono fun x hx => by simp [hx])
  have hnorm {B C : Vec d → Vec d} {t : ℝ≥0∞} (e : C =ᵐ[volumeOn Ω] B) :
      vecLpNorm t Ω C = vecLpNorm t Ω B :=
    eLpNorm_congr_ae (e.mono fun _ hx => congrArg vecEuclideanNorm hx)
  have hmono (Y : Vec d → Vec d) (hY : VecMemLp 2 Ω Y) : VecMemLp (conjExp (4 * d)) Ω Y := by
    have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
    exact fun i => (hY i).mono_exponent (by
      have := conjExp_four_mul_le_two hd
      simpa using this)
  refine ⟨hsupp, fun Y hY => ⟨(hF Y (hmono Y hY)).trans (hag Y hY).1,
    (hA Y (hmono Y hY)).trans (hag Y hY).2⟩, ⟨K, hK, fun Y hY => ?_⟩, fun Y Z hY hZ c => ?_⟩
  · obtain ⟨⟨m₁, n₁⟩, ⟨m₂, n₂⟩⟩ := hb Y hY
    exact ⟨⟨hmem m₁ (hF Y hY), by rw [hnorm (hF Y hY)]; exact n₁⟩,
      ⟨hmem m₂ (hA Y hY), by rw [hnorm (hA Y hY)]; exact n₂⟩⟩
  · obtain ⟨l₁, l₂⟩ := hl Y Z hY hZ c
    have hYZ : VecMemLp (conjExp (4 * d)) Ω (Y + c • Z) := fun i => (hY i).add ((hZ i).const_mul c)
    refine ⟨(hF _ hYZ).trans (l₁.trans ?_), (hA _ hYZ).trans (l₂.trans ?_)⟩
    · filter_upwards [hF Y hY, hF Z hZ] with x e₁ e₂
      simp [e₁, e₂]
    · filter_upwards [hA Y hY, hA Z hZ] with x e₁ e₂
      simp [e₁, e₂]

theorem fillFieldPair_choice (hd : 3 ≤ d) {I : Set (Label d)} {Ω : Set (Vec d)}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤)
    {F A : (Vec d → Vec d) → Vec d → Vec d} (h : FillFieldPair hd I Ω F A) :
    FillFieldPair hd I Ω (fillL hd I Ω) (fillLs hd I Ω) := by
  classical
  have hex : ∃ F A, FillFieldPair hd I Ω F A := ⟨F, A, h⟩
  have hraw : FillFieldPair hd I Ω (fillFieldChoice hd I Ω).1 (fillFieldChoice hd I Ω).2 := by
    unfold fillFieldChoice
    rw [dite_eq_left hex]
    exact Classical.choose_spec (Classical.choose_spec hex)
  refine hraw.congr_ae hfin (fun Y _ => ?_) (fun Y _ => ?_)
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [fillL, hx]
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [fillLs, hx]

/-- The operators agree with every realizing pair on the conjugate-exponent fields. -/
theorem fillL_ae_eq (hd : 3 ≤ d) {I : Set (Label d)} {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤)
    {F A : (Vec d → Vec d) → Vec d → Vec d} (h : FillFieldPair hd I Ω F A)
    {Y : Vec d → Vec d} (hY : VecMemLp (conjExp (4 * d)) Ω Y) :
    fillL hd I Ω Y =ᵐ[volumeOn Ω] F Y ∧ fillLs hd I Ω Y =ᵐ[volumeOn Ω] A Y :=
  fillFieldPair_unique hd hfin (fillFieldPair_choice hd hΩ hfin h) h hY

/-- On a family of labels with unsupported cutoffs both operators are the identity. -/
theorem fillL_eq_of_not_supported (hd : 3 ≤ d) {I : Set (Label d)} (Ω : Set (Vec d))
    (h : ¬ FillCutoffSupported I 7 7.8 8 9) (Y : Vec d → Vec d) :
    fillL hd I Ω Y = Y ∧ fillLs hd I Ω Y = Y := by
  classical
  have hex : ¬ ∃ F A, FillFieldPair hd I Ω F A := fun ⟨_, _, hp⟩ => h hp.1
  have he : fillFieldChoice hd I Ω = (fun Y => Y, fun Y => Y) := by
    unfold fillFieldChoice
    rw [dite_eq_right hex]
  constructor
  · funext x
    simp only [fillL, he, ite_self]
  · funext x
    simp only [fillLs, he, ite_self]

/-- The operators are the identity off the domain. -/
theorem fillL_apply_of_notMem (hd : 3 ≤ d) (I : Set (Label d)) {Ω : Set (Vec d)}
    (Y : Vec d → Vec d) {x : Vec d} (hx : x ∉ Ω) : fillL hd I Ω Y x = Y x := by
  simp [fillL, hx]

theorem fillLs_apply_of_notMem (hd : 3 ≤ d) (I : Set (Label d)) {Ω : Set (Vec d)}
    (Y : Vec d → Vec d) {x : Vec d} (hx : x ∉ Ω) : fillLs hd I Ω Y x = Y x := by
  simp [fillLs, hx]

end IsotropicDrift.Construction

end

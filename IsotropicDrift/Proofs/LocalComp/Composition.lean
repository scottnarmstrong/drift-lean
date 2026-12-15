/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.LocalComp
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Bornology.Constructions

/-!
# Composition and promotion of local rules (Section 6)

The joint restriction of the inputs is measurable on the enlarged realization window.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d k l : ℕ}

private theorem realSigmaOn_le {Lam : ℝ} {m n : ℕ} {U V : Set (PDE.Vec d)}
    (hm : m ≤ n) (hUV : U ⊆ V) : realSigmaOn Lam m U ≤ realSigmaOn Lam n V := by
  apply MeasurableSpace.comap_mono
  apply MeasurableSpace.comap_le_comap_of_eq_comp
    (fun q E => ((q (⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hUV⟩ : BoundedBorel V)).1,
      fun i : Fin (m + 1) => (q ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hUV⟩).2
        (Fin.castLE (Nat.succ_le_succ hm) i)))
  · apply measurable_pi_iff.mpr
    intro E
    let EV : BoundedBorel V := ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hUV⟩
    have hEV := measurable_pi_apply (X := fun _ => PDE.Mat d × (Fin (n + 1) → PDE.Vec d)) EV
    exact (measurable_fst.comp hEV).prodMk
      (measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (Fin.castLE (Nat.succ_le_succ hm) i)).comp
          (measurable_snd.comp hEV))
  · rfl

private theorem thicken_le {R S : ℝ} (h : R ≤ S) (U : Set (PDE.Vec d)) :
    thicken R U ⊆ thicken S U := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨y, hy, hxy.trans_le h⟩

private theorem cube_le (x : PDE.Vec d) {R S : ℝ} (h : R ≤ S) :
    cube x (2 * R) ⊆ cube x (2 * S) := by
  intro z hz i hi
  have hz' := hz i hi
  change x i - (2 * R) / 2 < z i ∧ z i < x i + (2 * R) / 2 at hz'
  change x i - (2 * S) / 2 < z i ∧ z i < x i + (2 * S) / 2
  exact ⟨by linarith only [hz'.1, h], by linarith only [hz'.2, h]⟩

/-- State rules remain local at larger levels and reaches (Section 6). -/
theorem IsLocalState.mono {Lam R R' : ℝ} {m m' : ℕ} {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hm : m ≤ m') (hR : R ≤ R') :
    IsLocalState Lam m' R' st := by
  intro U ho hb
  obtain ⟨hf, hl, hp⟩ := hst U ho hb
  have h := realSigmaOn_le (Lam := Lam) hm (thicken_le hR U)
  exact ⟨hf.mono h le_rfl, fun A hA => (hl A hA).mono h le_rfl,
    fun A hA => (hp A hA).mono h le_rfl⟩

/-- Event families remain local at larger levels and reaches (Section 6). -/
theorem IsLocalEvents.mono {Lam R R' : ℝ} {m m' : ℕ}
    {E : (Fin d → ℤ) → Realization d → Prop}
    (hE : IsLocalEvents Lam m R E) (hm : m ≤ m') (hR : R ≤ R') :
    IsLocalEvents Lam m' R' E := by
  intro y
  exact realSigmaOn_le (Lam := Lam) hm (cube_le (latticePoint y) hR) _ (hE y)

/-- Field-pair rules remain local at larger levels and reaches (Section 6). -/
theorem IsLocalFieldPair.mono {Lam R R' : ℝ} {m m' : ℕ} {f : Realization d → FieldPair d}
    (hf : IsLocalFieldPair Lam m R f) (hm : m ≤ m') (hR : R ≤ R') :
    IsLocalFieldPair Lam m' R' f := by
  intro U ho hb
  exact (hf U ho hb).mono (realSigmaOn_le hm (thicken_le hR U)) le_rfl

/-- A field input can be included in a tuple of state inputs by giving it empty configurations
(Section 6). -/
theorem IsLocalFieldPair.isLocalState {Lam R : ℝ} {m : ℕ} {f : Realization d → FieldPair d}
    (hf : IsLocalFieldPair Lam m R f) :
    IsLocalState Lam m R (fun ω => ⟨f ω, ∅, ∅⟩) := by
  intro U ho hb
  refine ⟨hf U ho hb, ?_, ?_⟩
  · intro A _
    simpa only [State.labels, labelsMeeting, Set.empty_inter, Set.encard_empty,
      Set.ofPred_false, false_and, Set.mem_empty_iff_false] using
      (measurable_const (a := (0 : ℕ∞)) :
        Measurable[realSigmaOn Lam m (thicken R U)] (fun _ : RealSpace d Lam => (0 : ℕ∞)))
  · intro A _
    simpa only [State.pending, pendingMeeting, Set.empty_inter, Set.encard_empty,
      Set.ofPred_false, false_and, Set.mem_empty_iff_false] using
      (measurable_const (a := (0 : ℕ∞)) :
        Measurable[realSigmaOn Lam m (thicken R U)] (fun _ : RealSpace d Lam => (0 : ℕ∞)))

variable (st : Fin k → Realization d → State d)
variable (E : Fin l → (Fin d → ℤ) → Realization d → Prop)

private theorem thicken_eq_union (R : ℝ) (U : Set (PDE.Vec d)) :
    thicken R U = U ∪ Metric.thickening R U := by
  ext x
  exact or_congr Iff.rfl Metric.mem_thickening_iff.symm

private theorem isOpen_thicken {R : ℝ} {U : Set (PDE.Vec d)} (hU : IsOpen U) :
    IsOpen (thicken R U) := by
  rw [thicken_eq_union]
  exact hU.union Metric.isOpen_thickening

private theorem isBounded_thicken {R : ℝ} {U : Set (PDE.Vec d)}
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (thicken R U) := by
  rw [thicken_eq_union]
  exact hU.union hU.thickening

private theorem thicken_thicken_subset {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (U : Set (PDE.Vec d)) : thicken R (thicken S U) ⊆ thicken (R + S) U := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact thicken_le (le_add_of_nonneg_left hR) U hx
  · rcases hy with hy | ⟨z, hz, hyz⟩
    · exact Or.inr ⟨y, hy, hxy.trans_le (le_add_of_nonneg_right hS)⟩
    · exact Or.inr ⟨z, hz, (dist_triangle x y z).trans_lt (add_lt_add hxy hyz)⟩

private theorem cube_subset_thicken {R : ℝ} (hR : 0 ≤ R)
    {V : Set (PDE.Vec d)} {y : PDE.Vec d} (hy : y ∈ V) :
    cube y (2 * R) ⊆ thicken R V := by
  intro x hx
  obtain rfl | hpos := hR.eq_or_lt
  · have hxy : x = y := by
      funext i
      have hi : y i - (2 * (0 : ℝ)) / 2 < x i ∧ x i < y i + (2 * (0 : ℝ)) / 2 :=
        hx i (mem_univ i)
      exfalso
      linarith only [hi.1, hi.2]
    exact Or.inl (hxy.symm ▸ hy)
  · refine Or.inr ⟨y, hy, (dist_pi_lt_iff hpos).mpr fun i => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hi : y i - (2 * R) / 2 < x i ∧ x i < y i + (2 * R) / 2 := hx i (mem_univ i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

private theorem measurable_stateSigma_iff {α : Type*} {M : MeasurableSpace α}
    {U : Set (PDE.Vec d)} {f : α → State d} :
    Measurable[M, stateSigma U] f ↔
      Measurable[M] (fun a => localIntegrals U (f a).fields.values) ∧
      (∀ A : Set (Label d), MeasurableSet A →
        Measurable[M] (fun a => (labelsMeeting U (f a).labels ∩ A).encard)) ∧
      (∀ A : Set (PendingEntry d), MeasurableSet A →
        Measurable[M] (fun a => (pendingMeeting U (f a).pending ∩ A).encard)) := by
  unfold stateSigma fieldPairSigma
  simp only [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, sup_le_iff, iSup_le_iff, Function.comp_def, and_assoc]
  rfl

private theorem measurable_localInputs {Lam R : ℝ} {m : ℕ} {V W : Set (PDE.Vec d)}
    (ho : IsOpen V) (hb : Bornology.IsBounded V) (hR : 0 ≤ R)
    {ms : Fin k → ℕ} {Rs : Fin k → ℝ} {me : Fin l → ℕ} {Re : Fin l → ℝ}
    (hst : ∀ i, IsLocalState Lam (ms i) (Rs i) (st i))
    (hE : ∀ j, IsLocalEvents Lam (me j) (Re j) (E j))
    (hms : ∀ i, ms i ≤ m) (hRs : ∀ i, Rs i ≤ R)
    (hme : ∀ j, me j ≤ m) (hRe : ∀ j, Re j ≤ R)
    (hW : thicken R V ⊆ W) :
    Measurable[realSigmaOn Lam m W, localInputSigma Lam m k l V]
      (fun ω => ((fun i => st i ω.1), (fun j y => E j y ω.1), ω)) := by
  let M := realSigmaOn Lam m W
  have hstates : Measurable[M, @MeasurableSpace.pi (Fin k) (fun _ => State d)
      (fun _ => stateSigma V)] (fun ω => fun i => st i ω.1) :=
    (@measurable_pi_iff _ _ _ M (fun _ => stateSigma V) _).mpr fun i =>
      (measurable_stateSigma_iff.mpr ((hst i).mono (hms i) (hRs i) V ho hb)).mono
        (realSigmaOn_le le_rfl hW) le_rfl
  have hevents : Measurable[M, @MeasurableSpace.pi (Fin l) (fun _ => (Fin d → ℤ) → Prop)
      (fun _ => eventSigma V)] (fun ω => fun j y => E j y ω.1) := by
    apply (@measurable_pi_iff _ _ _ M (fun _ => eventSigma V) _).mpr
    intro j
    unfold eventSigma
    simp only [measurable_iff_comap_le, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, iSup_le_iff]
    intro y hy
    have hEy := (hE j).mono (hme j) (hRe j) y
    have hmeas : MeasurableSet[M] {ω : RealSpace d Lam | E j y ω.1} :=
      realSigmaOn_le (Lam := Lam) (m := m) le_rfl ((cube_subset_thicken hR hy).trans hW) _ hEy
    exact (measurable_to_prop (f := fun ω : RealSpace d Lam => E j y ω.1)
      (by
        convert hmeas using 1
        ext ω
        exact ⟨fun h => of_eq_true h, fun h => eq_true h⟩)).comap_le
  exact hstates.prodMk (hevents.prodMk (measurable_id'' (realSigmaOn_le le_rfl
    (subset_union_left.trans hW))))

/-- The (Loc) half of composition for state-valued outputs (Section 6). The inputs can have
different levels and reaches, bounded by `m` and `R`. The operator reads the event indicators at
lattice points in the enlarged window, along with the states and realization there. -/
theorem isLocalState_comp {Lam R R' : ℝ} {m : ℕ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    {ms : Fin k → ℕ} {Rs : Fin k → ℝ} {me : Fin l → ℕ} {Re : Fin l → ℝ}
    (F : (Fin k → State d) → (Fin l → (Fin d → ℤ) → Prop) → Realization d → State d)
    (hst : ∀ i, IsLocalState Lam (ms i) (Rs i) (st i))
    (hE : ∀ j, IsLocalEvents Lam (me j) (Re j) (E j))
    (hms : ∀ i, ms i ≤ m) (hRs : ∀ i, Rs i ≤ R)
    (hme : ∀ j, me j ≤ m) (hRe : ∀ j, Re j ≤ R)
    (hF : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      @Measurable _ _ (localInputSigma Lam m k l (thicken R' U))
        (stateSigma U) (fun q => F q.1 q.2.1 q.2.2.1)) :
    IsLocalState Lam m (R + R') (fun ω => F (fun i => st i ω) (fun j y => E j y ω) ω) := by
  intro U ho hb
  apply measurable_stateSigma_iff.mp
  exact (hF U ho hb).comp
    (measurable_localInputs st E (isOpen_thicken ho) (isBounded_thicken hb)
      hR hst hE hms hRs hme hRe (thicken_thicken_subset hR hR' U))

/-- The (Loc) half of composition for field-pair-valued outputs (Section 6). -/
theorem isLocalFieldPair_comp {Lam R R' : ℝ} {m : ℕ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    {ms : Fin k → ℕ} {Rs : Fin k → ℝ} {me : Fin l → ℕ} {Re : Fin l → ℝ}
    (F : (Fin k → State d) → (Fin l → (Fin d → ℤ) → Prop) → Realization d → FieldPair d)
    (hst : ∀ i, IsLocalState Lam (ms i) (Rs i) (st i))
    (hE : ∀ j, IsLocalEvents Lam (me j) (Re j) (E j))
    (hms : ∀ i, ms i ≤ m) (hRs : ∀ i, Rs i ≤ R)
    (hme : ∀ j, me j ≤ m) (hRe : ∀ j, Re j ≤ R)
    (hF : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      @Measurable _ _ (localInputSigma Lam m k l (thicken R' U))
        (fieldPairSigma U) (fun q => F q.1 q.2.1 q.2.2.1)) :
    IsLocalFieldPair Lam m (R + R') (fun ω => F (fun i => st i ω) (fun j y => E j y ω) ω) := by
  intro U ho hb
  apply (measurable_comap_iff (g := fun f : FieldPair d => localIntegrals U f.values)).mp
  exact (hF U ho hb).comp
    (measurable_localInputs st E (isOpen_thicken ho) (isBounded_thicken hb)
      hR hst hE hms hRs hme hRe (thicken_thicken_subset hR hR' U))

/-- The (Eqv) half of composition (Section 6). The operator commutes with the actions
on state values and event indicators, including when the weak gradients are represented by
different functions. -/
theorem isLocalState_comp_equivariant
    (F : (Fin k → State d) → (Fin l → (Fin d → ℤ) → Prop) → Realization d → State d)
    (hshift : ∀ i, IsShiftCovariantState (st i)) (hperm : ∀ i, IsPermCovariantState (st i))
    (hE : ∀ j, IsCovariantEvents (E j))
    (hFshift : ∀ (z : Fin d → ℤ) (ω : Realization d) s s' e e',
      (∀ i, (s' i).SameValues ((s i).shift z)) →
      (∀ j y, e' j y ↔ e j (y + z)) →
      (F s' e' (ω.shift z)).SameValues ((F s e ω).shift z))
    (hFperm : ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
      ∀ (ω : Realization d) s s' e e', (∀ i, (s' i).SameValues ((s i).perm R)) →
      (∀ j (y y' : Fin d → ℤ), latticePoint y' = PDE.matVecMul R (latticePoint y) →
        (e' j y ↔ e j y')) →
      (F s' e' (ω.perm R)).SameValues ((F s e ω).perm R)) :
    IsShiftCovariantState (fun ω => F (fun i => st i ω) (fun j y => E j y ω) ω) ∧
      IsPermCovariantState (fun ω => F (fun i => st i ω) (fun j y => E j y ω) ω) := by
  constructor
  · intro z ω
    exact hFshift z ω _ _ _ _ (fun i => hshift i z ω) (fun j y => (hE j).1 z y ω)
  · intro R hR ω
    exact hFperm R hR ω _ _ _ _ (fun i => hperm i R hR ω)
      (fun j y y' hy => (hE j).2 R hR y y' hy ω)

private theorem thicken_cube_subset (x : PDE.Vec d) {R S : ℝ} (hR : 0 ≤ R) :
    thicken R (cube x (2 * S)) ⊆ cube x (2 * (R + S)) := by
  rintro z (hz | ⟨y, hy, hzy⟩)
  · exact cube_le x (le_add_of_nonneg_left hR) hz
  · intro i hi
    have hyi : x i - (2 * S) / 2 < y i ∧ y i < x i + (2 * S) / 2 := hy i hi
    have hdist := (dist_pi_le_iff dist_nonneg).mp (le_rfl : dist z y ≤ dist z y) i
    have habs := hdist.trans_lt hzy
    rw [Real.dist_eq, abs_lt] at habs
    change x i - (2 * (R + S)) / 2 < z i ∧ z i < x i + (2 * (R + S)) / 2
    exact ⟨by linarith only [hyi.1, habs.1], by linarith only [hyi.2, habs.2]⟩

/-- The (Loc) half of composition for event outputs, with the operator measurable on the
cube window of each output event. -/
theorem isLocalEvents_comp {Lam R R' : ℝ} {m : ℕ} (hR : 0 ≤ R) (_hR' : 0 ≤ R')
    {ms : Fin k → ℕ} {Rs : Fin k → ℝ} {me : Fin l → ℕ} {Re : Fin l → ℝ}
    (F : (Fin k → State d) → (Fin l → (Fin d → ℤ) → Prop) → Realization d → (Fin d → ℤ) → Prop)
    (hst : ∀ i, IsLocalState Lam (ms i) (Rs i) (st i))
    (hE : ∀ j, IsLocalEvents Lam (me j) (Re j) (E j))
    (hms : ∀ i, ms i ≤ m) (hRs : ∀ i, Rs i ≤ R)
    (hme : ∀ j, me j ≤ m) (hRe : ∀ j, Re j ≤ R)
    (hF : ∀ y : Fin d → ℤ, MeasurableSet[localInputSigma Lam m k l (cube (latticePoint y) (2 * R'))]
      {q | F q.1 q.2.1 q.2.2.1 y}) :
    IsLocalEvents Lam m (R + R') (fun y ω => F (fun i => st i ω) (fun j z => E j z ω) ω y) := by
  intro y
  have ho : IsOpen (cube (latticePoint y) (2 * R')) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hb : Bornology.IsBounded (cube (latticePoint y) (2 * R')) :=
    Bornology.isBounded_pi.mpr (Or.inr fun _ => Metric.isBounded_Ioo _ _)
  have hwindow := thicken_cube_subset (latticePoint y) hR (S := R')
  exact (measurable_localInputs st E ho hb hR hst hE hms hRs hme hRe
    hwindow) (hF y)

/-- The (Eqv) half of composition for event outputs. -/
theorem isCovariantEvents_comp
    (F : (Fin k → State d) → (Fin l → (Fin d → ℤ) → Prop) → Realization d → (Fin d → ℤ) → Prop)
    (hshift : ∀ i, IsShiftCovariantState (st i)) (hperm : ∀ i, IsPermCovariantState (st i))
    (hE : ∀ j, IsCovariantEvents (E j))
    (hFshift : ∀ (z : Fin d → ℤ) (ω : Realization d) s s' e e',
      (∀ i, (s' i).SameValues ((s i).shift z)) → (∀ j y, e' j y ↔ e j (y + z)) →
      ∀ y, F s' e' (ω.shift z) y ↔ F s e ω (y + z))
    (hFperm : ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
      ∀ (ω : Realization d) s s' e e', (∀ i, (s' i).SameValues ((s i).perm R)) →
      (∀ j (y y' : Fin d → ℤ), latticePoint y' = PDE.matVecMul R (latticePoint y) → (e' j y ↔ e j y')) →
      ∀ (y y' : Fin d → ℤ), latticePoint y' = PDE.matVecMul R (latticePoint y) →
        (F s' e' (ω.perm R) y ↔ F s e ω y')) :
    IsCovariantEvents (fun y ω => F (fun i => st i ω) (fun j z => E j z ω) ω y) := by
  constructor
  · intro z y ω
    exact hFshift z ω _ _ _ _ (fun i => hshift i z ω) (fun j w => (hE j).1 z w ω) y
  · intro R hR y y' hy ω
    exact hFperm R hR ω _ _ _ _ (fun i => hperm i R hR ω)
      (fun j w w' hw => (hE j).2 R hR w w' hw ω) y y' hy

end IsotropicDrift.Construction

end

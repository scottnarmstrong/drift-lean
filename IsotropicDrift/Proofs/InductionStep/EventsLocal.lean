/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
import IsotropicDrift.Proofs.InductionStep.Increment
import IsotropicDrift.Proofs.InductionStep.Sigma

/-!
# Locality of the increment event and the cap (Section 5)

The increment event on the cubes of side `r_n` meeting `z + 59.5 T □₀` and the cap, which reads
the failure events `F_j(w)`, `w ∈ z + 59 T □₀`, each on `w + 60 r_j □₀` (`l.separated`(i)), are
`F_{m_{n+1}}(z + 60T □₀)`-measurable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem realSigmaOn_mono' {Lam : ℝ} {m n : ℕ} {U V : Set (PDE.Vec d)}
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

theorem isOpen_cube' (x : PDE.Vec d) (R : ℝ) : IsOpen (cube x R) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isBounded_cube' (x : PDE.Vec d) (R : ℝ) : Bornology.IsBounded (cube x R) :=
  Bornology.isBounded_pi.mpr (Or.inr fun _ => Metric.isBounded_Ioo _ _)

theorem cube_subset_cube_of_le (x : PDE.Vec d) {R S : ℝ} (h : R ≤ S) : cube x R ⊆ cube x S := by
  intro z hz i hi
  have hz' := hz i hi
  change x i - R / 2 < z i ∧ z i < x i + R / 2 at hz'
  change x i - S / 2 < z i ∧ z i < x i + S / 2
  exact ⟨by linarith only [hz'.1, h], by linarith only [hz'.2, h]⟩

/-- A cube of side `r` meeting a cube of side `a` lies in the concentric cube of side `a + 2r`. -/
theorem cube_subset_of_meets {y z : PDE.Vec d} {r a : ℝ}
    (hne : (cube y r ∩ cube z a).Nonempty) : cube y r ⊆ cube z (a + 2 * r) := by
  obtain ⟨w, hw1, hw2⟩ := hne
  intro x hx i hi
  have h1 := hx i hi
  have h2 := hw1 i hi
  have h3 := hw2 i hi
  change y i - r / 2 < x i ∧ x i < y i + r / 2 at h1
  change y i - r / 2 < w i ∧ w i < y i + r / 2 at h2
  change z i - a / 2 < w i ∧ w i < z i + a / 2 at h3
  change z i - (a + 2 * r) / 2 < x i ∧ x i < z i + (a + 2 * r) / 2
  exact ⟨by linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2],
    by linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]⟩

/-- A cube about a point of `z + a □₀` lies in `z + (a + s) □₀` when the sides are `s`. -/
theorem cube_subset_of_mem {z w : PDE.Vec d} {a s : ℝ} (hw : w ∈ cube z a) :
    cube w s ⊆ cube z (a + s) := by
  intro x hx i hi
  have h1 := hx i hi
  have h2 := hw i hi
  change w i - s / 2 < x i ∧ x i < w i + s / 2 at h1
  change z i - a / 2 < w i ∧ w i < z i + a / 2 at h2
  change z i - (a + s) / 2 < x i ∧ x i < z i + (a + s) / 2
  exact ⟨by linarith only [h1.1, h1.2, h2.1, h2.2], by linarith only [h1.1, h1.2, h2.1, h2.2]⟩

/-- The increment event `ℐ_n(z)` is `F_{m_{n+1}}(z + 60T □₀)`-measurable when `60 r_n ≤ T`. -/
theorem measurableSet_incrementEvent (hd : 0 < d) (p : ConstructionParams d) (n : ℕ)
    (z : Fin d → ℤ) (hmm : p.S.m n ≤ p.S.m (n + 1)) (hr : 0 < p.S.r n)
    (hT : 60 * p.S.r n ≤ p.S.r (n + 1)) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1))
        (cube (latticePoint z) (60 * p.S.r (n + 1)))]
      {ω : RealSpace d p.Lam | incrementEvent p n z ω.1} := by
  let _ : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m (n + 1)) (cube (latticePoint z) (60 * p.S.r (n + 1)))
  have : {ω : RealSpace d p.Lam | incrementEvent p n z ω.1} =
      ⋂ k : Fin d → ℤ, {ω : RealSpace d p.Lam |
        (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ∩
          cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty →
        avgLpNorm (2 * d : ℕ) (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n))
          (fun x => PDE.vecEuclideanNorm (ω.1.b (p.S.m (n + 1)) x - ω.1.b (p.S.m n) x)) ≤
        ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, incrementEvent]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hne : (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ∩
      cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty
  · have hsub := (cube_subset_of_meets hne).trans
      (cube_subset_cube_of_le (latticePoint z) (show 59.5 * p.S.r (n + 1) + 2 * p.S.r n ≤
        60 * p.S.r (n + 1) by norm_num; linarith only [hT, hr]))
    have := measurableSet_increment_avg hd (Lam := p.Lam) hmm
      (isOpen_cube' _ _) (isBounded_cube' _ _) hsub
      (ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α)))
    convert this using 2
    simp only [hne, forall_const]
  · convert MeasurableSet.univ using 1
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro h
    exact absurd h hne

/-- The cap `𝒞_{n+1}(z)` is measurable on `z + 60T □₀` when each failure event `F_j(w)` with
`w ∈ z + 59T □₀` is (Section 6, Section 14). -/
theorem measurableSet_capEvent (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (G : ∀ j, j < n + 1 → (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ)
    (hfail : ∀ (j : ℕ) (hj : j < n + 1) (w : Fin d → ℤ),
      latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1)) →
      MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1))
          (cube (latticePoint z) (60 * p.S.r (n + 1)))]
        {ω : RealSpace d p.Lam | failure p run j (G j hj) w ω.1}) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m (n + 1))
        (cube (latticePoint z) (60 * p.S.r (n + 1)))]
      {ω : RealSpace d p.Lam | capEvent p run (n + 1) G z ω.1} := by
  let _ : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m (n + 1)) (cube (latticePoint z) (60 * p.S.r (n + 1)))
  have : {ω : RealSpace d p.Lam | capEvent p run (n + 1) G z ω.1} =
      ⋂ (j : ℕ) (hj : j < n + 1) (_ : n + 1 ≤ j + 9),
        (⋃ W : Finset (Fin d → ℤ), ⋃ (_ : W.card = p.S.capN (j + 8) ∧
          (∀ w ∈ W, latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1))) ∧
          (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
            65 * p.S.r j ≤ dist (latticePoint w) (latticePoint w'))),
          ⋂ w ∈ W, {ω : RealSpace d p.Lam | failure p run j (G j hj) w ω.1})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_iUnion, capEvent]
    constructor
    · intro h j hj hj9 hex
      obtain ⟨W, hW, hmem⟩ := hex
      exact h j hj hj9 ⟨W, hW.1, hW.2.1, hW.2.2, fun w hw => hmem w hw⟩
    · intro h j hj hj9 hex
      obtain ⟨W, h1, h2, h3, h4⟩ := hex
      exact h j hj hj9 ⟨W, ⟨h1, h2, h3⟩, fun w hw => h4 w hw⟩
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
    MeasurableSet.iInter fun _ => (MeasurableSet.iUnion fun W => MeasurableSet.iUnion fun hW => ?_).compl
  exact Finset.measurableSet_biInter W fun w hw => hfail j hj w (hW.2.1 w hw)

end IsotropicDrift.Construction

end

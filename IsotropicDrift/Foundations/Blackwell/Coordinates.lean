/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization

/-!
# The coordinates of the restriction σ-algebras on realizations

* `measurable_realSigmaOn_integral_a`, `measurable_realSigmaOn_integral_b`: the local integrals
  over bounded Borel subsets of `U` are `F_m(U)`-measurable.
* `blackwell_exists_countable_testSets`: every event of `F_m(ℝ^d)` is decided by the local
  integrals over countably many test sets.
* `measurable_realSigmaOn_of_integrals`, `mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn`:
  measurability into `F_m(U)`, and invariance of `F_m(U)`-events under a.e. equality on `U`.
* `localIntegrals_congr_of_ae`.
* `realSigmaOn_le_realSigmaOn`: `F_m(U) ≤ F_n(V)` for `m ≤ n` and `U ⊆ V`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {Lam : ℝ} {m : ℕ} {U : Set (PDE.Vec d)}

/-- The local integrals of `a` over a bounded Borel subset of `U` are `F_m(U)`-measurable. -/
theorem measurable_realSigmaOn_integral_a (E : BoundedBorel U) (i j : Fin d) :
    Measurable[realSigmaOn Lam m U]
      (fun ω : RealSpace d Lam => ∫ x in E.1, ω.1.a x i j) := by
  have h : Measurable
      (fun g : BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d) => (g E).1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_pi_apply E)))
  intro s hs
  exact ⟨_, ⟨_, h hs, rfl⟩, rfl⟩

/-- The local integrals of `b_k`, `k ≤ m`, over a bounded Borel subset of `U` are
`F_m(U)`-measurable. -/
theorem measurable_realSigmaOn_integral_b (E : BoundedBorel U) {k : ℕ} (hk : k ≤ m)
    (i : Fin d) :
    Measurable[realSigmaOn Lam m U]
      (fun ω : RealSpace d Lam => ∫ x in E.1, ω.1.b k x i) := by
  have h : Measurable
      (fun g : BoundedBorel U → PDE.Mat d × (Fin (m + 1) → PDE.Vec d) =>
        (g E).2 ⟨k, Nat.lt_succ_of_le hk⟩ i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply _).comp
      (measurable_snd.comp (measurable_pi_apply E)))
  intro s hs
  exact ⟨_, ⟨_, h hs, rfl⟩, rfl⟩

/-- A map into the realization space is `F_m(U)`-measurable if all its local integrals over
bounded Borel subsets of `U` are measurable. -/
theorem measurable_realSigmaOn_of_integrals {α : Type*} {M : MeasurableSpace α}
    {g : α → RealSpace d Lam}
    (ha : ∀ E : BoundedBorel U, ∀ i j, Measurable[M] fun ω => ∫ x in E.1, (g ω).1.a x i j)
    (hb : ∀ E : BoundedBorel U, ∀ k ≤ m, ∀ i,
      Measurable[M] fun ω => ∫ x in E.1, (g ω).1.b k x i) :
    Measurable[M, realSigmaOn Lam m U] g := by
  have h : Measurable[M] (fun (ω : α) (E : BoundedBorel U) =>
      ((restrictField U (g ω).1.a (g ω).1.b E).1,
        fun k : Fin (m + 1) => (restrictField U (g ω).1.a (g ω).1.b E).2 k)) := by
    refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun i => Measurable.of_eval fun j => ha E i j
    · exact Measurable.of_eval fun k => Measurable.of_eval fun i =>
        hb E k (Nat.le_of_lt_succ k.2) i
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨u, hu, rfl⟩ := ht
  exact h hu

/-- Realizations whose data through level `m` agree a.e. on `U` belong to the same
`F_m(U)`-events. -/
theorem mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn {ω ω' : RealSpace d Lam}
    (ha : ω.1.a =ᵐ[volume.restrict U] ω'.1.a)
    (hb : ∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict U] ω'.1.b k)
    {s : Set (RealSpace d Lam)} (hs : MeasurableSet[realSigmaOn Lam m U] s) :
    ω ∈ s ↔ ω' ∈ s := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨u, -, rfl⟩ := ht
  have h : (fun E : BoundedBorel U => ((restrictField U ω.1.a ω.1.b E).1,
        fun k : Fin (m + 1) => (restrictField U ω.1.a ω.1.b E).2 k)) =
      fun E : BoundedBorel U => ((restrictField U ω'.1.a ω'.1.b E).1,
        fun k : Fin (m + 1) => (restrictField U ω'.1.a ω'.1.b E).2 k) := by
    funext E
    refine Prod.ext ?_ ?_
    · ext i j
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset E.2.2.2 ha).mono
        fun x hx => congrFun (congrFun hx i) j)
    · funext k i
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset E.2.2.2
        (hb k (Nat.le_of_lt_succ k.2))).mono fun x hx => congrFun hx i)
  exact iff_of_eq (congrArg (· ∈ u) h)

/-- Fields which agree a.e. on `U` have the same local integrals over `U`. -/
theorem localIntegrals_congr_of_ae {ι : Type*} {U : Set (PDE.Vec d)}
    {F G : PDE.Vec d → ι → ℝ} (h : ∀ᵐ x ∂(volume.restrict U), F x = G x) :
    localIntegrals U F = localIntegrals U G := by
  funext E i
  refine integral_congr_ae ?_
  exact (ae_restrict_of_ae_restrict_of_subset E.2.2.2 h).mono fun x hx => congrFun hx i

/-- A measurable set of a pull-back of a product σ-algebra depends on countably many
coordinates. -/
private theorem blackwell_exists_countable_coords {α ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (Φ : α → ∀ i, β i) {A : Set α}
    (hA : MeasurableSet[MeasurableSpace.comap Φ inferInstance] A) :
    ∃ S : Set ι, S.Countable ∧
      MeasurableSet[⨆ i ∈ S, MeasurableSpace.comap (fun a => Φ a i) inferInstance] A := by
  let M : Set ι → MeasurableSpace α := fun S =>
    ⨆ i ∈ S, MeasurableSpace.comap (fun a => Φ a i) inferInstance
  have hmono : ∀ {S T : Set ι}, S ⊆ T → M S ≤ M T := fun h => biSup_mono fun _ hi => h hi
  let N : MeasurableSpace α :=
    { MeasurableSet' := fun s => ∃ S : Set ι, S.Countable ∧ MeasurableSet[M S] s
      measurableSet_empty := ⟨∅, countable_empty, @MeasurableSet.empty α (M ∅)⟩
      measurableSet_compl := fun s ⟨S, hS, hs⟩ => ⟨S, hS, hs.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose S hS hf using hf
        exact ⟨⋃ n, S n, countable_iUnion hS,
          MeasurableSet.iUnion fun n => hmono (subset_iUnion S n) _ (hf n)⟩ }
  have hle : MeasurableSpace.comap Φ inferInstance ≤ N := by
    change MeasurableSpace.comap Φ MeasurableSpace.pi ≤ N
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    intro s hs
    refine ⟨{i}, countable_singleton i, ?_⟩
    exact (le_biSup (fun j => MeasurableSpace.comap (fun a => Φ a j) inferInstance)
      (mem_singleton i)) s hs
  exact hle A hA

/-- Every event of `F_m(ℝ^d)` on the realization space is decided by countably many test sets:
a map into the realization space pulls it back into a σ-algebra `M` as soon as the local
integrals over these test sets are `M`-measurable. -/
theorem blackwell_exists_countable_testSets {A : Set (RealSpace d Lam)}
    (hA : MeasurableSet[realSigmaOn Lam m univ] A) :
    ∃ S : Set (BoundedBorel (univ : Set (PDE.Vec d))), S.Countable ∧
      ∀ (M : MeasurableSpace (RealSpace d Lam)) (g : RealSpace d Lam → RealSpace d Lam),
        (∀ E ∈ S, ∀ i j, Measurable[M] fun ω => ∫ x in E.1, (g ω).1.a x i j) →
        (∀ E ∈ S, ∀ k ≤ m, ∀ i, Measurable[M] fun ω => ∫ x in E.1, (g ω).1.b k x i) →
        MeasurableSet[M] (g ⁻¹' A) := by
  let Φ : RealSpace d Lam →
      BoundedBorel (univ : Set (PDE.Vec d)) → PDE.Mat d × (Fin (m + 1) → PDE.Vec d) :=
    fun ω E => ((restrictField univ ω.1.a ω.1.b E).1,
      fun k : Fin (m + 1) => (restrictField univ ω.1.a ω.1.b E).2 k)
  have hA' : MeasurableSet[MeasurableSpace.comap Φ inferInstance] A := by
    have h : realSigmaOn Lam m (univ : Set (PDE.Vec d)) =
        MeasurableSpace.comap Φ inferInstance :=
      MeasurableSpace.comap_comp
    rwa [h] at hA
  obtain ⟨S, hS, hAS⟩ := blackwell_exists_countable_coords Φ hA'
  refine ⟨S, hS, fun M g ha hb => ?_⟩
  have hg : Measurable[M, ⨆ E ∈ S, MeasurableSpace.comap (fun ω => Φ ω E) inferInstance] g := by
    rw [measurable_iff_comap_le]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
    intro E hE
    refine measurable_iff_comap_le.mp (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval fun i => Measurable.of_eval fun j => ha E hE i j
    · exact Measurable.of_eval fun k => Measurable.of_eval fun i =>
        hb E hE k (Nat.le_of_lt_succ k.2) i
  exact hg hAS

/-- `F_m(U) ≤ F_n(V)` on the realization space for `m ≤ n` and `U ⊆ V`. -/
theorem realSigmaOn_le_realSigmaOn {n : ℕ} {V : Set (PDE.Vec d)} (hmn : m ≤ n) (hUV : U ⊆ V) :
    realSigmaOn Lam m U ≤ realSigmaOn Lam n V := by
  have h : Measurable[realSigmaOn Lam n V] (fun (ω : RealSpace d Lam) (E : BoundedBorel U) =>
      ((restrictField U ω.1.a ω.1.b E).1,
        fun k : Fin (m + 1) => (restrictField U ω.1.a ω.1.b E).2 k)) := by
    let : MeasurableSpace (RealSpace d Lam) := realSigmaOn Lam n V
    refine Measurable.of_eval fun E => Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
        measurable_realSigmaOn_integral_a ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hUV⟩ i j
    · exact Measurable.of_eval fun k => Measurable.of_eval fun i =>
        measurable_realSigmaOn_integral_b ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.trans hUV⟩
          (by omega : (k : ℕ) ≤ n) i
  have heq : realSigmaOn Lam m U = MeasurableSpace.comap
      (fun (ω : RealSpace d Lam) (E : BoundedBorel U) =>
        ((restrictField U ω.1.a ω.1.b E).1,
          fun k : Fin (m + 1) => (restrictField U ω.1.a ω.1.b E).2 k)) inferInstance :=
    MeasurableSpace.comap_comp
  rw [heq]
  exact h.comap_le

end IsotropicDrift.Construction

end

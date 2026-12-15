/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Module.Connected

/-! # Unicoherence of a real normed space

If `A` and `B` are closed connected sets with `A ∪ B = E`, in a real normed space `E`,
then `A ∩ B` is connected.  This replaces the reduced Mayer–Vietoris sequence of the printed
proof of Section 14 (a): `Ĥ = Σ̂` and `closure (Σ̂ᶜ)` are two closed connected sets
with union `ℝ^d`, and their intersection is `∂Σ̂`.

Proof (Eilenberg): if `A ∩ B = P ⊔ Q` with `P`, `Q` disjoint, closed, nonempty, take a continuous
`a : E → [0,1]` with `a = 0` on `P`, `a = 1` on `Q`.  The map `F = (a/2 mod 1)` on `A` and
`(-a/2 mod 1)` on `B` is well defined (on `Q` both are `1/2 = -1/2` in `ℝ/ℤ`) and continuous, so
it lifts to `Φ : E → ℝ` through the covering `ℝ → ℝ/ℤ` (`E` is simply connected).  On the
connected sets `A`, `B` the integer-valued maps `Φ - a/2`, `Φ + a/2` are constant, with values
`k_A`, `k_B`; `P` forces `k_A = k_B` and `Q` forces `k_A + 1/2 = k_B - 1/2`.
-/

public section

open Set

namespace IsotropicDrift.Foundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem unicoh_const_of_int {S : Set E} (hS : IsPreconnected S) {g : E → ℝ}
    (hg : ContinuousOn g S) (hZ : ∀ x ∈ S, ∃ n : ℤ, g x = n) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    g x = g y := by
  have hm : MapsTo g S (range ((↑) : ℤ → ℝ)) := fun z hz => by
    obtain ⟨n, hn⟩ := hZ z hz
    exact ⟨n, hn.symm⟩
  exact hS.constant_of_mapsTo
    (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range) hg hm hx hy

private theorem unicoh_int_of_coe {t : ℝ} (h : ((t : ℝ) : AddCircle (1 : ℝ)) = 0) :
    ∃ n : ℤ, t = n := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa using hn.symm⟩

private theorem unicoh_half : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-((1 : ℝ) / 2) : ℝ) : AddCircle (1 : ℝ)) := by
  have : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-((1 : ℝ) / 2) + 1 : ℝ) : AddCircle (1 : ℝ)) := by
    congr 1; ring
  rw [this, AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem unicoh_locPathConnected : LocallyPathConnectedSpace E :=
  LocallyPathConnectedSpace.of_bases (p := fun (_ : E) (r : ℝ) => 0 < r) (s := fun x r => Metric.ball x r)
    (fun _ => Metric.nhds_basis_ball) (fun _ _ hr => (Metric.isPathConnected_ball hr))

/-- **Unicoherence.** In a real normed space, two closed preconnected sets whose union is the
whole space have a preconnected intersection. -/
theorem isPreconnected_inter_of_union_eq_univ {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hAB : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub ⟨p, hpS, hpt⟩ ⟨q, hqS, hqt⟩
  by_contra hne
  have hP : IsClosed (A ∩ B ∩ t) := (hA.inter hB).inter ht
  have hQ : IsClosed (A ∩ B ∩ t') := (hA.inter hB).inter ht'
  have hd : Disjoint (A ∩ B ∩ t) (A ∩ B ∩ t') := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hne ⟨x, hx.1, hx.2, hx'.2⟩
  obtain ⟨a, ha0, ha1, -⟩ := exists_continuous_zero_one_of_isClosed hP hQ hd
  classical
  have : LocallyPathConnectedSpace E := unicoh_locPathConnected
  let G₁ : E → AddCircle (1 : ℝ) := fun x => ((a x / 2 : ℝ) : AddCircle (1 : ℝ))
  let G₂ : E → AddCircle (1 : ℝ) := fun x => ((-(a x / 2) : ℝ) : AddCircle (1 : ℝ))
  have hG₁ : Continuous G₁ := (AddCircle.continuous_mk' 1).comp (a.continuous.div_const 2)
  have hG₂ : Continuous G₂ := (AddCircle.continuous_mk' 1).comp (a.continuous.div_const 2).neg
  have hagree : ∀ x ∈ A ∩ B, G₁ x = G₂ x := by
    intro x hx
    rcases hsub hx with h | h
    · have : a x = 0 := ha0 ⟨hx, h⟩
      simp [G₁, G₂, this]
    · have : a x = 1 := ha1 ⟨hx, h⟩
      simp only [G₁, G₂, this]
      exact unicoh_half
  let F : E → AddCircle (1 : ℝ) := fun x => if x ∈ A then G₁ x else G₂ x
  have hFA : ContinuousOn F A := hG₁.continuousOn.congr (fun x hx => by simp [F, hx])
  have hFB : ContinuousOn F B := hG₂.continuousOn.congr (fun x hx => by
    by_cases hxA : x ∈ A
    · simp [F, hxA, hagree x ⟨hxA, hx⟩]
    · simp [F, hxA])
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← hAB]
    exact hFA.union_of_isClosed hFB hA hB
  obtain ⟨e0, he0⟩ := QuotientAddGroup.mk_surjective (F 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (⟨F, hF⟩ : C(E, AddCircle (1 : ℝ))) (0 : E) e0 he0)
  have hΦx : ∀ x, ((Φ x : ℝ) : AddCircle (1 : ℝ)) = F x := fun x => congrFun hΦ x
  have hgA : ∀ x ∈ A, ∃ n : ℤ, Φ x - a x / 2 = n := by
    intro x hx
    apply unicoh_int_of_coe
    rw [AddCircle.coe_sub, hΦx, sub_eq_zero]
    simp [F, hx, G₁]
  have hgB : ∀ x ∈ B, ∃ n : ℤ, Φ x + a x / 2 = n := by
    intro x hx
    apply unicoh_int_of_coe
    rw [AddCircle.coe_add, hΦx]
    by_cases hxA : x ∈ A
    · simp only [F, hxA, ite_true]
      rw [hagree x ⟨hxA, hx⟩]
      simp [G₂]
    · simp [F, hxA, G₂]
  have h1 := unicoh_const_of_int hAc (g := fun x => Φ x - a x / 2)
    ((Φ.continuous.sub (a.continuous.div_const 2)).continuousOn) hgA hpS.1 hqS.1
  have h2 := unicoh_const_of_int hBc (g := fun x => Φ x + a x / 2)
    ((Φ.continuous.add (a.continuous.div_const 2)).continuousOn) hgB hpS.2 hqS.2
  have hp0 : a p = 0 := ha0 ⟨hpS, hpt⟩
  have hq1 : a q = 1 := ha1 ⟨hqS, hqt⟩
  simp only [hp0, hq1] at h1 h2
  linarith

end IsotropicDrift.Foundations

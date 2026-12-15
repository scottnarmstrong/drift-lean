/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
import PDEFoundation.Geometry.ConvexDomain
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Enclosure of components of expanded hierarchy balls

The paper, Section 11 of an earlier version.
(the separation by open parts and the estimate preventing an old component from touching
two new balls). The induction here uses sets of labels, which can be infinite, and the
radius `a (1 + 3g) r̂` at an arbitrary dilation `a`.
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

theorem isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem isPreconnected_eBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (eBall x r) := by
  have h : eBall x r = euclideanBall x r := by
    ext y
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
  rw [h]
  exact (isOpenBoundedConvexDomain_euclideanBall x hr).convex.isPreconnected

theorem norm_sub_le_of_mem_eBall {c x y : Vec d} {r : ℝ}
    (hx : x ∈ eBall c r) (hy : y ∈ eBall c r) :
    vecEuclideanNorm (x - y) ≤ 2 * r := by
  have h := vecEuclideanNorm_add_le (x - c) (c - y)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c y] at h
  exact h.trans (add_le_add hx.le hy.le |>.trans_eq (two_mul r).symm)

theorem connectedComponentIn_subset_of_open_separation {U A V : Set (Vec d)}
    (hA : IsOpen A) (hV : IsOpen V) (hdisj : Disjoint A V)
    (hUV : U ⊆ A ∪ V) {x : Vec d} (hxU : x ∈ U) (hxA : x ∈ A) :
    connectedComponentIn U x ⊆ A := by
  have hC := connectedComponentIn_subset U x
  intro y hy
  by_contra hyn
  have hyV : y ∈ V := (hUV (hC hy)).resolve_left hyn
  obtain ⟨z, _, hzA, hzV⟩ := (isPreconnected_connectedComponentIn (x := x) (F := U))
    A V hA hV (hC.trans hUV)
    ⟨x, mem_connectedComponentIn hxU, hxA⟩ ⟨y, hy, hyV⟩
  exact disjoint_left.mp hdisj hzA hzV

private theorem attached_center_bound {B D : Set (Vec d)}
    {x y : Vec d} {r δ : ℝ} (hB : B = eBall y r)
    (hD : ∀ z ∈ D, ∀ w ∈ D, vecEuclideanNorm (z - w) ≤ δ)
    (hm : (D ∩ B).Nonempty) (hx : x ∈ D) :
    x ∈ eBall y (r + δ) := by
  obtain ⟨w, hwD, hwB⟩ := hm
  rw [hB] at hwB
  have h := vecEuclideanNorm_add_le (x - w) (w - y)
  rw [sub_add_sub_cancel] at h
  exact h.trans_lt (by linarith only [hD x hx w hwD,
    show vecEuclideanNorm (w - y) < r from hwB])

private theorem eq_of_component_meets_two {D : Set (Vec d)} {x y : Vec d} {r s : ℝ}
    (hsep : 2 * (r + s) ≤ vecEuclideanNorm (x - y))
    (hD : ∀ z ∈ D, ∀ w ∈ D, vecEuclideanNorm (z - w) ≤ r + s)
    (hx : (D ∩ eBall x r).Nonempty) (hy : (D ∩ eBall y s).Nonempty) :
    False := by
  obtain ⟨z, hzD, hzB⟩ := hx
  obtain ⟨w, hwD, hwB⟩ := hy
  have h₁ := vecEuclideanNorm_add_le (x - z) (z - w)
  rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm x z] at h₁
  have h₂ := vecEuclideanNorm_add_le (x - w) (w - y)
  rw [sub_add_sub_cancel] at h₂
  linarith only [h₁, h₂, hsep, hD z hzD w hwD,
    show vecEuclideanNorm (z - x) < r from hzB, show vecEuclideanNorm (w - y) < s from hwB]

/-- A connected component of the union of the `a r̂`-balls has a unique label of
maximal generation, and is contained in the ball with the same center and
radius `a (1 + 3g) r̂` (Section 11 of an earlier version). The two pairwise
bounds are the radius gap and same-generation separation of `l.hierarchy(a)`. -/
theorem exists_top_label_enclosing_component {H : Set (Label d)} {N : ℕ} {a g : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hg' : g ≤ 1 / 6)
    (hpos : ∀ β ∈ H, 0 < cRad d * β.radius)
    (hgen : ∀ β ∈ H, β.generation ≤ N)
    (hsep : ∀ β ∈ H, ∀ γ ∈ H, β ≠ γ → β.generation = γ.generation →
      2 * (a * (cRad d * β.radius) + a * (cRad d * γ.radius)) ≤
        vecEuclideanNorm (β.center - γ.center))
    (hgap : ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
      cRad d * β.radius ≤ g * (cRad d * γ.radius))
    {x : Vec d} (hx : x ∈ fillBalls H a) :
    let C := connectedComponentIn (fillBalls H a) x
    ∃ β ∈ H, eBall β.center (a * (cRad d * β.radius)) ⊆ C ∧
      C ⊆ eBall β.center (a * (1 + 3 * g) * (cRad d * β.radius)) ∧
      ∀ γ ∈ H, γ ≠ β → (eBall γ.center (a * (cRad d * γ.radius)) ∩ C).Nonempty →
        γ.generation < β.generation := by
  let r (β : Label d) := cRad d * β.radius
  let B (β : Label d) := eBall β.center (a * r β)
  let I (n : ℕ) := {β ∈ H | β.generation < n}
  let T (n : ℕ) := fillBalls (I n) a
  have hmono (n : ℕ) : T n ⊆ T (n + 1) := by
    intro y hy
    obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨β, ⟨hβ.1, hβ.2.trans (Nat.lt_succ_self n)⟩, hyβ⟩
  have hAll (n : ℕ) : ∀ x ∈ T n,
      let C := connectedComponentIn (T n) x
      ∃ β ∈ I n, B β ⊆ C ∧ C ⊆ eBall β.center (a * (1 + 3 * g) * r β) ∧
        ∀ γ ∈ I n, γ ≠ β → (B γ ∩ C).Nonempty → γ.generation < β.generation := by
    induction n with
    | zero =>
      intro y hy
      obtain ⟨β, hβ, _⟩ := mem_iUnion₂.mp hy
      exact (Nat.not_lt_zero _ hβ.2).elim
    | succ n ih =>
      intro y hy C
      let J := {β ∈ H | β.generation = n}
      let D (z : T n) := connectedComponentIn (T n) z.val
      have hDopen (z : T n) : IsOpen (D z) :=
        (isOpen_biUnion fun β (_ : β ∈ I n) => isOpen_eBall β.center (a * r β)).connectedComponentIn
      have hCover : T (n + 1) ⊆ (⋃ β ∈ J, B β) ∪ T n := by
        intro z hz
        obtain ⟨β, hβ, hzβ⟩ := mem_iUnion₂.mp hz
        by_cases he : β.generation = n
        · exact Or.inl (mem_iUnion₂.mpr ⟨β, ⟨hβ.1, he⟩, hzβ⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨β, ⟨hβ.1, by have := hβ.2; omega⟩, hzβ⟩)
      have hDdiam (z : T n) (β : Label d) (hβ : β ∈ J) :
          ∀ u ∈ D z, ∀ v ∈ D z, vecEuclideanNorm (u - v) ≤ a * (3 * g) * r β := by
        intro u hu v hv
        obtain ⟨γ, hγ, _, hE, _⟩ := ih z.val z.property
        have ht : 0 ≤ r γ := (hpos γ hγ.1).le
        have hgaps : r γ ≤ g * r β := hgap γ hγ.1 β hβ.1 (hβ.2 ▸ hγ.2)
        calc
          _ ≤ 2 * (a * (1 + 3 * g) * r γ) := norm_sub_le_of_mem_eBall (hE hu) (hE hv)
          _ ≤ a * (3 * r γ) := by
            rw [show 2 * (a * (1 + 3 * g) * r γ) = a * (2 * (1 + 3 * g) * r γ) by ring]
            gcongr
            linarith only [hg']
          _ ≤ a * (3 * (g * r β)) := by gcongr
          _ = _ := by ring
      have hBdisj {β γ : Label d} (hβ : β ∈ J) (hγ : γ ∈ J) (hne : β ≠ γ) :
          Disjoint (B β) (B γ) := by
        refine disjoint_left.mpr fun z hzβ hzγ => ?_
        have hpβ : 0 < a * r β := mul_pos ha (hpos β hβ.1)
        have hpγ : 0 < a * r γ := mul_pos ha (hpos γ hγ.1)
        have h := vecEuclideanNorm_add_le (β.center - z) (z - γ.center)
        rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center z] at h
        exact (not_lt_of_ge (hsep β hβ.1 γ hγ.1 hne (hβ.2.trans hγ.2.symm)))
          (h.trans_lt (by linarith only [hpβ, hpγ,
            show vecEuclideanNorm (z - β.center) < a * r β from hzβ,
            show vecEuclideanNorm (z - γ.center) < a * r γ from hzγ]))
      have hAttach (z : T n) {β γ : Label d} (hβ : β ∈ J) (hγ : γ ∈ J) :
          (D z ∩ B β).Nonempty → (D z ∩ B γ).Nonempty → β = γ := by
        intro hb hc
        by_contra hne
        apply eq_of_component_meets_two (hsep β hβ.1 γ hγ.1 hne (hβ.2.trans hγ.2.symm))
          _ hb hc
        intro u hu v hv
        refine (hDdiam z β hβ u hu v hv).trans ?_
        have hsmall : a * (3 * g) * r β ≤ a * r β := by
          rw [show a * (3 * g) * r β = (3 * g) * (a * r β) by ring]
          exact mul_le_of_le_one_left (mul_nonneg ha.le (hpos β hβ.1).le)
            (by linarith only [hg'])
        exact hsmall.trans (le_add_of_nonneg_right (mul_nonneg ha.le (hpos γ hγ.1).le))
      by_cases htop : ∃ β ∈ J, (B β ∩ C).Nonempty
      · obtain ⟨β, hβ, z, hzB, hzC⟩ := htop
        let A := B β ∪ ⋃ w : {w : T n // (D w ∩ B β).Nonempty}, D w.val
        let V := (⋃ γ : {γ : J // γ.val ≠ β}, B γ.val.val) ∪
          ⋃ w : {w : T n // ¬ (D w ∩ B β).Nonempty}, D w.val
        have hA : IsOpen A := (isOpen_eBall _ _).union (isOpen_iUnion fun w => hDopen w.val)
        have hV : IsOpen V := (isOpen_iUnion fun _ => isOpen_eBall _ _).union
          (isOpen_iUnion fun w => hDopen w.val)
        have hdisj : Disjoint A V := by
          refine disjoint_left.mpr fun t ht hv => ?_
          rcases ht with ht | ht
          · rcases hv with hv | hv
            · obtain ⟨γ, hγ⟩ := mem_iUnion.mp hv
              exact disjoint_left.mp (hBdisj hβ γ.val.property (Ne.symm γ.property)) ht hγ
            · obtain ⟨w, hw⟩ := mem_iUnion.mp hv
              exact w.property ⟨t, hw, ht⟩
          · obtain ⟨w, hw⟩ := mem_iUnion.mp ht
            rcases hv with hv | hv
            · obtain ⟨γ, hγ⟩ := mem_iUnion.mp hv
              exact γ.property (hAttach w.val hβ γ.val.property w.property ⟨t, hw, hγ⟩).symm
            · obtain ⟨v, hv⟩ := mem_iUnion.mp hv
              have hEq : D w.val = D v.val :=
                (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hv).symm
              exact v.property (hEq ▸ w.property)
        have hCV : T (n + 1) ⊆ A ∪ V := by
          intro t ht
          rcases hCover ht with ht | ht
          · obtain ⟨γ, hγ, ht⟩ := mem_iUnion₂.mp ht
            by_cases he : γ = β
            · exact Or.inl (Or.inl (he ▸ ht))
            · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨⟨γ, hγ⟩, he⟩, ht⟩))
          · have hm : t ∈ D ⟨t, ht⟩ := mem_connectedComponentIn ht
            by_cases he : (D ⟨t, ht⟩ ∩ B β).Nonempty
            · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨⟨t, ht⟩, he⟩, hm⟩))
            · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨⟨t, ht⟩, he⟩, hm⟩))
        have hzU := connectedComponentIn_subset _ _ hzC
        have hCeq : C = connectedComponentIn (T (n + 1)) z := connectedComponentIn_eq hzC
        have hCA : C ⊆ A := hCeq ▸ connectedComponentIn_subset_of_open_separation hA hV hdisj hCV hzU (Or.inl hzB)
        have hBC : B β ⊆ C := by
          rw [hCeq]
          apply (isPreconnected_eBall _ (mul_pos ha (hpos β hβ.1))).subset_connectedComponentIn hzB
          intro t ht
          exact mem_iUnion₂.mpr ⟨β, ⟨hβ.1, hβ.2 ▸ Nat.lt_succ_self n⟩, ht⟩
        refine ⟨β, ⟨hβ.1, hβ.2 ▸ Nat.lt_succ_self n⟩, hBC, hCA.trans ?_, ?_⟩
        · intro t ht
          have hr : 0 < r β := hpos β hβ.1
          have he : a * (1 + 3 * g) * r β = a * r β + a * (3 * g) * r β := by ring
          rw [he]
          rcases ht with ht | ht
          · change vecEuclideanNorm (t - β.center) < a * r β at ht
            exact lt_of_lt_of_le ht (le_add_of_nonneg_right (by positivity))
          · obtain ⟨w, hw⟩ := mem_iUnion.mp ht
            exact attached_center_bound rfl (hDdiam w.val β hβ) w.property hw
        · intro γ hγ hne hm
          by_contra hlt
          have he : γ.generation = n := by have := hγ.2; have := hβ.2; omega
          obtain ⟨w, hwB, hwC⟩ := hm
          have hwV : w ∈ V := Or.inl (mem_iUnion.mpr ⟨⟨⟨γ, ⟨hγ.1, he⟩⟩, hne⟩, hwB⟩)
          exact disjoint_left.mp hdisj (hCA hwC) hwV
      · have hCold : C ⊆ T n := by
          intro z hz
          rcases hCover (connectedComponentIn_subset _ _ hz) with ht | ht
          · obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp ht
            exact (htop ⟨β, hβ, z, hb, hz⟩).elim
          · exact ht
        have hyOld := hCold (mem_connectedComponentIn hy)
        have hCE : C = connectedComponentIn (T n) y := by
          refine Subset.antisymm ?_ (connectedComponentIn_mono y (hmono n))
          exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hy) hCold
        obtain ⟨β, hβ, hB, hE, htop'⟩ := ih y hyOld
        refine ⟨β, ⟨hβ.1, hβ.2.trans (Nat.lt_succ_self n)⟩, hCE.symm ▸ hB,
          hCE.symm ▸ hE, ?_⟩
        intro γ hγ hne hm
        by_cases he : γ.generation = n
        · exact (htop ⟨γ, ⟨hγ.1, he⟩, hm⟩).elim
        · exact htop' γ ⟨hγ.1, by have := hγ.2; omega⟩ hne (hCE ▸ hm)
  have hI : I (N + 1) = H := by
    ext β
    exact and_iff_left_of_imp fun hβ => Nat.lt_succ_of_le (hgen β hβ)
  have hT : T (N + 1) = fillBalls H a := congrArg (fun I => fillBalls I a) hI
  have h := hAll (N + 1) x (hT.symm ▸ hx)
  rw [hI, hT] at h
  exact h

end IsotropicDrift.Foundations.ConstitutiveCore

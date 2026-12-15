/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import Homogenization.Geometry.SignedPermutation
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflected cubes and the lists in their interiors
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem reflectPoint_involutive (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType) :
    Function.Involutive (reflectPoint y h ε) := by
  intro x
  funext i
  by_cases hi : ε i = 0
  · simp only [reflectPoint, hi, ite_true]
  · simp only [reflectPoint, hi, ite_false]
    ring

theorem reflectPoint_preserves_euclidean_dist (y : PDE.Vec d) (h : ℝ)
    (ε : Fin d → SignType) (a b : PDE.Vec d) :
    PDE.vecEuclideanNorm (reflectPoint y h ε a - reflectPoint y h ε b) =
      PDE.vecEuclideanNorm (a - b) := by
  unfold PDE.vecEuclideanNorm
  rw [PDE.vecNormSq_eq_sum_sq, PDE.vecNormSq_eq_sum_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (reflectPoint y h ε a i - reflectPoint y h ε b i) ^ 2 = (a i - b i) ^ 2
  by_cases hi : ε i = 0
  · simp only [reflectPoint, hi, ite_true]
  · simp only [reflectPoint, hi, ite_false]
    ring

theorem reflectPoint_image_cube (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType)
    {x : PDE.Vec d} (hx : x ∈ cube y h) :
    reflectPoint y h ε x ∈ cube (fun i => y i + (ε i : ℝ) * h) h := by
  intro i _
  obtain ⟨hl, hu⟩ := hx i (mem_univ i)
  change y i + (ε i : ℝ) * h - h / 2 < reflectPoint y h ε x i ∧
    reflectPoint y h ε x i < y i + (ε i : ℝ) * h + h / 2
  by_cases hi : ε i = 0
  · simpa only [reflectPoint, hi, ite_true, SignType.coe_zero, zero_mul, add_zero] using
      And.intro hl hu
  · simp only [reflectPoint, hi, ite_false]
    exact ⟨by linarith only [hu], by linarith only [hl]⟩

theorem reflected_cubes_disjoint (y : PDE.Vec d) {h : ℝ} (hh : 0 < h) :
    Pairwise (fun (ε δ : Fin d → SignType) =>
      Disjoint (cube (fun i => y i + (ε i : ℝ) * h) h)
        (cube (fun i => y i + (δ i : ℝ) * h) h)) := by
  intro ε δ hne
  obtain ⟨i, hi⟩ : ∃ i, ε i ≠ δ i := by
    by_contra! he
    exact hne (funext he)
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hx' := hx i (mem_univ i)
  have hy' := hy i (mem_univ i)
  change y i + (ε i : ℝ) * h - h / 2 < x i ∧ x i < y i + (ε i : ℝ) * h + h / 2 at hx'
  change y i + (δ i : ℝ) * h - h / 2 < x i ∧ x i < y i + (δ i : ℝ) * h + h / 2 at hy'
  generalize ε i = a at hi hx' hy'
  generalize δ i = b at hi hx' hy'
  cases a <;> cases b <;> (norm_num at hi <;> norm_num at hx' hy')
  all_goals linarith only [hh, hx'.1, hx'.2, hy'.1, hy'.2]

private theorem mapLabel_injective {f : PDE.Vec d → PDE.Vec d}
    (hf : Function.Injective f) : Function.Injective (mapLabel f) := by
  rintro ⟨x, r, k⟩ ⟨y, s, l⟩ he
  have hx : x = y := hf (congrArg Label.center he)
  have hr : r = s := congrArg Label.radius he
  have hk : k = l := congrArg Label.generation he
  cases hx
  cases hr
  cases hk
  rfl

theorem mapBall_rescaled {f : PDE.Vec d → PDE.Vec d}
    (hf : Function.Injective f)
    (hdist : ∀ a b, PDE.vecEuclideanNorm (f a - f b) = PDE.vecEuclideanNorm (a - b))
    {H : Set (Label d)} {L : Set (LBall d)} {A : ℝ} (hL : IsRescaledList H A L) :
    IsRescaledList (mapLabel f '' H) A (mapBall f '' L) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    rw [hL.1 ha hb (mapLabel_injective hf he)]
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hm, hl, hu, hc⟩ := hL.2 a ha
    exact ⟨⟨a.label, hm, rfl⟩, hl, hu, (hdist a.center a.label.center).symm ▸ hc⟩

theorem reflectPoint_rescaled {y : PDE.Vec d} {h A : ℝ} {HQ : Set (Label d)}
    {L : Set (LBall d)} (hh : 0 < h)
    (hcenter : ∀ β ∈ HQ, β.center ∈ cube y h) (hL : IsRescaledList HQ A L) :
    IsRescaledList (reflectedLabels y h HQ) A (reflectedList y h L) := by
  constructor
  · intro B hB C hC he
    obtain ⟨ε, b, hb, rfl⟩ := mem_iUnion.mp hB
    obtain ⟨δ, c, hc, rfl⟩ := mem_iUnion.mp hC
    have hm₁ := reflectPoint_image_cube y h ε (hcenter _ (hL.2 b hb).1)
    have hm₂ := reflectPoint_image_cube y h δ (hcenter _ (hL.2 c hc).1)
    have hcEq : reflectPoint y h ε b.label.center = reflectPoint y h δ c.label.center :=
      congrArg Label.center he
    have ht : ε = δ := by
      by_contra hne
      exact Set.disjoint_left.mp (reflected_cubes_disjoint y hh hne) hm₁ (hcEq.symm ▸ hm₂)
    subst δ
    have hf := (mapBall_rescaled (reflectPoint_involutive y h ε).injective
      (reflectPoint_preserves_euclidean_dist y h ε) hL).1
    exact hf ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ he
  · intro B hB
    obtain ⟨ε, b, hb, rfl⟩ := mem_iUnion.mp hB
    obtain ⟨hm, hlo, hup, hd⟩ := hL.2 b hb
    exact ⟨mem_iUnion.mpr ⟨ε, b.label, hm, rfl⟩, hlo, hup,
      (reflectPoint_preserves_euclidean_dist y h ε b.center b.label.center).symm ▸ hd⟩

theorem ballsUnion_mapBall {f : PDE.Vec d → PDE.Vec d}
    (hf : Function.Surjective f)
    (hdist : ∀ a b, PDE.vecEuclideanNorm (f a - f b) = PDE.vecEuclideanNorm (a - b))
    (Bs : Set (LBall d)) : ballsUnion (mapBall f '' Bs) = f '' ballsUnion Bs := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hx⟩ := mem_ballsUnion_iff.mp hx
    obtain ⟨y, rfl⟩ := hf x
    change PDE.vecEuclideanNorm (f y - f B.center) < B.radius at hx
    rw [hdist] at hx
    exact ⟨y, mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨B, hB, hy⟩ := mem_ballsUnion_iff.mp hy
    refine mem_ballsUnion_iff.mpr ⟨mapBall f B, ⟨B, hB, rfl⟩, ?_⟩
    change PDE.vecEuclideanNorm (f y - f B.center) < B.radius
    rw [hdist]
    exact hy

theorem reflectPoint_as_signedPermutation (y : PDE.Vec d) (h : ℝ) (ε : Fin d → SignType) :
    ∃ (R : PDE.Mat d) (v : PDE.Vec d),
      Homogenization.IsSignedPermutationMatrix R ∧
      reflectPoint y h ε = fun x => PDE.matVecMul R x + v := by
  let s (i : Fin d) : ℝ := if ε i = 0 then 1 else -1
  let R : PDE.Mat d := fun i j => if i = j then s j else 0
  let v : PDE.Vec d := fun i => if ε i = 0 then 0 else 2 * y i + (ε i : ℝ) * h
  refine ⟨R, v, ⟨Equiv.refl _, s, ?_, fun _ _ => rfl⟩, ?_⟩
  · intro i
    by_cases hi : ε i = 0
    · exact Or.inl (ite_eq_left hi)
    · exact Or.inr (ite_eq_right hi)
  · funext x i
    have hm : PDE.matVecMul R x i = s i * x i := by
      rw [PDE.matVecMul_apply, Finset.sum_eq_single i]
      · simp only [R, ite_true]
      · intro j _ hj
        simp only [R, hj.symm, ite_false, zero_mul]
      · exact fun hn => (hn (Finset.mem_univ i)).elim
    change reflectPoint y h ε x i = PDE.matVecMul R x i + v i
    rw [hm]
    by_cases hi : ε i = 0
    · simp only [reflectPoint, v, s, hi, ite_true, one_mul, add_zero]
    · simp only [reflectPoint, v, s, hi, ite_false, neg_one_mul]
      ring

end IsotropicDrift.Construction

end

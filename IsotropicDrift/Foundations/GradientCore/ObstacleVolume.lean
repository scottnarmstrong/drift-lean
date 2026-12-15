/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Volume covered by the obstacle dilates

The small radius bound handles a singleton. When there is more than one
ball, separation packs the large dilates into the ball of radius `6s`.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda Construction

variable {d : ℕ}

/-- The top-generation part of the obstacle-volume estimate in
Section 8. All balls belong to one generation and meet
`B_(2s)(x)`. The conclusion bounds the full union of their `1.5`-dilates,
hence also its part in `B_(1.6s)(x)`. -/
private theorem top_generation_dilate_volume_le {ι : Type*} [Fintype ι]
    (x : Vec d) {s η ρ : ℝ} (hs : 0 < s) (hρ : 4 ≤ ρ)
    (c : ι → Vec d) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hsmall : ∀ i, a i ≤ η * s)
    (hmeets : ∀ i, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty)
    (hsep : ∀ i j, i ≠ j → ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j)) :
    volume (⋃ i, eBall (c i) (1.5 * a i)) ≤
      (ENNReal.ofReal ((15 * η / 16) ^ d) + ENNReal.ofReal ((45 / (4 * ρ)) ^ d)) *
        volume (eBall x (1.6 * s)) := by
  classical
  let V := volume (eBall x (1.6 * s))
  let U := fun i => eBall (c i) (1.5 * a i)
  let W := fun i => eBall (c i) (ρ / 2 * a i)
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  have hnear (i : ι) : vecEuclideanNorm (c i - x) < 2 * s + a i := by
    obtain ⟨w, hw, hwx⟩ := hmeets i
    have hw' : vecEuclideanNorm (w - c i) < a i := hw
    have hwx' : vecEuclideanNorm (w - x) < 2 * s := hwx
    have h := norm_sub_triangle (c i) w x
    rw [vecEuclideanNorm_sub_comm (c i) w] at h
    linarith only [h, hw', hwx']
  have hdis : Pairwise (Disjoint on W) := by
    intro i j hij
    change Disjoint (W i) (W j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    change vecEuclideanNorm (z - c i) < ρ / 2 * a i at hzi
    change vecEuclideanNorm (z - c j) < ρ / 2 * a j at hzj
    have h := norm_sub_triangle (c i) z (c j)
    rw [vecEuclideanNorm_sub_comm (c i) z] at h
    have hsep' := hsep i j hij
    rw [mul_add] at hsep'
    linarith only [h, hzi, hzj, hsep', mul_pos hρ₀ (ha i), mul_pos hρ₀ (ha j)]
  by_cases hmany : ∀ i : ι, ∃ j, i ≠ j
  · have hWsub : (⋃ i, W i) ⊆ eBall x (6 * s) := by
      apply iUnion_subset
      intro i
      obtain ⟨j, hij⟩ := hmany i
      have htriangle := norm_sub_triangle (c i) x (c j)
      rw [vecEuclideanNorm_sub_comm x (c j)] at htriangle
      have hab : (ρ - 1) * a i < 4 * s := by
        have h := hsep i j hij
        rw [mul_add] at h
        have hj := mul_le_mul_of_nonneg_right (show 1 ≤ ρ by linarith only [hρ]) (ha j).le
        rw [one_mul] at hj
        linarith only [h, htriangle, hnear i, hnear j, hj]
      apply eBall_subset_of_norm_add_le
      have hi := mul_le_mul_of_nonneg_right hρ (ha i).le
      linarith only [hab, hi, hnear i]
    let D := ENNReal.ofReal ((3 / ρ) ^ d)
    have hv (i : ι) : volume (U i) = D * volume (W i) := by
      have hr : 0 < ρ / 2 * a i := mul_pos (div_pos hρ₀ (by norm_num)) (ha i)
      have h := volume_eBall_dilate (c i) (c i) hr (div_pos (by norm_num : (0 : ℝ) < 3) hρ₀)
      rw [show 3 / ρ * (ρ / 2 * a i) = 1.5 * a i by field_simp [hρ₀.ne']; ring] at h
      exact h
    have hsum : volume (⋃ i, U i) ≤ D * volume (eBall x (6 * s)) := by
      calc
        _ ≤ ∑' i, volume (U i) := measure_iUnion_le _
        _ = D * volume (⋃ i, W i) := by
          simp only [hv, ENNReal.tsum_mul_left]
          rw [measure_iUnion hdis (fun i => (isOpen_eBall (c i) _).measurableSet)]
        _ ≤ _ := mul_le_mul_right (measure_mono hWsub) _
    have hv' : volume (eBall x (6 * s)) = ENNReal.ofReal ((15 / 4 : ℝ) ^ d) * V := by
      have h := volume_eBall_dilate x x (by positivity : 0 < 1.6 * s)
        (by norm_num : (0 : ℝ) < 15 / 4)
      rw [show 15 / 4 * (1.6 * s) = 6 * s by ring] at h
      exact h
    have hDb : D * ENNReal.ofReal ((15 / 4 : ℝ) ^ d) = ENNReal.ofReal ((45 / (4 * ρ)) ^ d) := by
      dsimp only [D]
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2
      field_simp
      all_goals ring
    refine hsum.trans ?_
    rw [hv', ← mul_assoc, hDb]
    exact mul_le_mul_left le_add_self _
  · push Not at hmany
    obtain ⟨i, hi⟩ := hmany
    have hsub : (⋃ j, U j) ⊆ eBall (c i) (1.5 * (η * s)) := by
      apply iUnion_subset
      intro j
      rw [← hi j]
      intro z hz
      exact lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left (hsmall i) (by norm_num))
    have hηs := (ha i).trans_le (hsmall i)
    have hη := pos_of_mul_pos_left hηs hs.le
    have hv := volume_eBall_dilate x (c i) (by positivity : 0 < 1.6 * s)
      (by positivity : 0 < 15 * η / 16)
    rw [show 15 * η / 16 * (1.6 * s) = 1.5 * (η * s) by ring] at hv
    exact (measure_mono hsub).trans (hv.trans_le (mul_le_mul_left le_self_add _))

/-- The obstacle-volume bound of Section 8. The list
consists of the retained balls meeting `B_(2s)(x)`. The retained balls
form a `C_rad C_attach`-rescaled list by Section 7. The last input
is the same-generation estimate of Section 8. The budget on lower
generations is exactly the tail from Section 7 and Section 8. -/
theorem obstacle_dilate_volume_le (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hSep : 0 ≤ K.rSep) (hα : 1 < α) :
    ∃ N : ℕ, ∀ (S : ScaleParameters K α), N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (x : Vec d) (s η ρ vStar : ℝ), 0 < s → η ≤ 1 → 4 ≤ ρ →
      0 ≤ vStar →
      Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) →
      (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ vStar →
      ∀ I : Finset (LBall d), IsRescaledList H (cRad d * cAttach d) (↑I : Set (LBall d)) →
      (∀ A ∈ I, A.radius ≤ η * s ∧ (A.ball ∩ eBall x (2 * s)).Nonempty) →
      (∀ A ∈ I, ∀ B ∈ I, A ≠ B → A.label.generation = B.label.generation →
        ρ * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) →
      volume (eBall x (1.6 * s) ∩ ⋃ A ∈ I, eBall A.center (1.5 * A.radius)) ≤
        (ENNReal.ofReal ((15 * η / 16) ^ d) + ENNReal.ofReal ((45 / (4 * ρ)) ^ d) +
          ENNReal.ofReal vStar) * volume (eBall x (1.6 * s)) := by
  obtain ⟨N, hN⟩ := hierarchy_covered_fraction_threshold hd hSep hα
  refine ⟨N, ?_⟩
  intro S hS n H hH x s η ρ vStar hs hη hρ _hvStar hsum htail I hI hmeet hsep
  classical
  let R := 1.6 * s
  let V := volume (eBall x R)
  let A₀ := ENNReal.ofReal ((15 * η / 16) ^ d) + ENNReal.ofReal ((45 / (4 * ρ)) ^ d)
  let lo := fun (B : LBall d) => B.label.generation
  let k := I.sup lo
  let T := I.filter fun B => lo B = k
  let E := fun (j : ℕ) => eBall x R ∩ ⋃ β ∈ {β ∈ H | β.generation = j},
      eBall β.center (6 * cAttach d * (cRad d * β.radius))
  let W := ⋃ B : T, eBall B.val.center (1.5 * B.val.radius)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨kmax, hmax, _⟩ := kMax_existsUnique_at_scales hd S R hR
  have hcov := (hN S hS n H hH x R hR kmax hmax).1
  have hrad (B : LBall d) (hB : B ∈ I) : 0 < B.radius :=
    (hH.1.1 _ (hI.2 B hB).1).1.trans_le (hI.2 B hB).2.1
  have hCr : 1 ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  have hK (B : LBall d) (hB : B ∈ I) : KMaxCondition S R (lo B) := by
    have hlabel := (hI.2 B hB).1
    have hk := (hH.1.1 _ hlabel).2.1
    have hk' : lo B - 1 + 2 = lo B + 1 := by change 9 ≤ lo B at hk; omega
    unfold KMaxCondition
    have h :=
      (hH.2.2.1 _ hlabel).1.trans ((hI.2 B hB).2.1.trans (hmeet B hB).1)
    change S.r (lo B - 1) ^ (2.1 * K.tau α) * S.r (lo B - 9) ≤ η * s at h
    simp only [ScaleParameters.r, ScaleParameters.m, hk'] at h ⊢
    have hCr' := mul_le_mul_of_nonneg_right hCr hs.le
    have hη' := mul_le_mul_of_nonneg_right hη hs.le
    dsimp only [R]
    linarith only [h, hCr', hη', hs]
  have hkmax : k ≤ kmax := by
    apply Finset.sup_le
    intro B hB
    have hgen := (hH.1.1 _ (hI.2 B hB).1).2.1
    exact hmax.elim (fun hh => hh.2.2 _ hgen (hK B hB)) (fun hh => (hh.2 _ hgen (hK B hB)).elim)
  have hW : volume W ≤ A₀ * V := by
    apply top_generation_dilate_volume_le x hs hρ
    · intro B
      exact hrad B (Finset.mem_filter.mp B.property).1
    · intro B
      exact (hmeet B (Finset.mem_filter.mp B.property).1).1
    · intro B
      exact (hmeet B (Finset.mem_filter.mp B.property).1).2
    · intro B C hne
      have hB := Finset.mem_filter.mp B.property
      have hC := Finset.mem_filter.mp C.property
      exact hsep B hB.1 C hC.1 (fun he => hne (Subtype.ext he)) (hB.2.trans hC.2.symm)
  let J := {j : ℕ // 9 ≤ j ∧ j < kmax}
  have hsub : eBall x R ∩ (⋃ B ∈ I, eBall B.center (1.5 * B.radius)) ⊆ W ∪ ⋃ j : J, E j := by
    rintro w ⟨hw, hwI⟩
    obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.mp hwI
    have hB' := hI.2 B hB
    by_cases hkB : lo B = k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨B, Finset.mem_filter.mpr ⟨hB, hkB⟩⟩, hwB⟩)
    · right
      have hklt := lt_of_le_of_ne (Finset.le_sup (f := lo) hB) hkB
      have hgen := (hH.1.1 _ hB'.1).2.1
      refine mem_iUnion.mpr ⟨⟨lo B, hgen, hklt.trans_le hkmax⟩, hw, ?_⟩
      refine mem_iUnion₂.mpr ⟨B.label, ⟨hB'.1, rfl⟩, ?_⟩
      have htri := norm_sub_triangle w B.center B.label.center
      change vecEuclideanNorm (w - B.center) < 1.5 * B.radius at hwB
      change vecEuclideanNorm (w - B.label.center) < 6 * cAttach d * (cRad d * B.label.radius)
      have hb := hrad B hB
      linarith only [htri, hwB, hB'.2.2.1, hB'.2.2.2, hb]
  let f : ℕ → ℝ := fun j => S.r j ^ (-((d : ℝ) * K.tau α / 8))
  have hf₀ (j : ℕ) : 0 ≤ f j := Real.rpow_nonneg (hierarchy_radius_pos S _).le _
  have hE (j : J) : volume (E j) ≤ ENNReal.ofReal (f (j.val - 9)) * V := by
    have h := hcov j j.property.1 (Or.inl j.property.2)
    unfold coveredFraction at h
    exact (ENNReal.div_le_iff_le_mul (Or.inl (volume_eBall_pos x hR).ne')
      (Or.inl (volume_eBall_ne_top x hR))).mp h
  have hfib : Function.Injective (fun j : J => j.val - 9) := by
    intro i j h
    have hi := i.property.1
    have hj := j.property.1
    apply Subtype.ext
    change i.val - 9 = j.val - 9 at h
    omega
  have hsparse : volume (⋃ j : J, E j) ≤ ENNReal.ofReal vStar * V := by
    calc
      _ ≤ ∑' j : J, volume (E j) := measure_iUnion_le _
      _ ≤ ∑' j : J, ENNReal.ofReal (f (j.val - 9)) * V := ENNReal.tsum_le_tsum hE
      _ = (∑' j : J, ENNReal.ofReal (f (j.val - 9))) * V := ENNReal.tsum_mul_right
      _ ≤ (∑' j, ENNReal.ofReal (f j)) * V := by
        apply mul_le_mul_left
        exact ENNReal.summable.tsum_le_tsum_of_inj (fun j : J => j.val - 9) hfib
          (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable
      _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ hsum]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal htail) _
  calc
    _ ≤ volume W + volume (⋃ j : J, E j) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ A₀ * V + ENNReal.ofReal vStar * V := add_le_add hW hsparse
    _ = _ := by rw [← add_mul]

end IsotropicDrift.Foundations.GradientCore

end

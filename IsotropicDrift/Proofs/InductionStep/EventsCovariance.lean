/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContrLocality.Transport

/-!
# Covariance of the good events `𝒢_{n+1}` (Section 5)

`𝒢_{n+1}(z) = 𝒯_n(z) ∩ ℐ_n(z) ∩ 𝒞_{n+1}(z)`. The increment event moves with the drift increments
under integer translations and signed permutations; the cap moves with the failure events of the
dates `j ≤ n`, that is, with the densities of the states and the good events of those dates, whose
covariance is (H1) at the stages `j`. The covariance of the stage test is a hypothesis here
(`p.update`(d)).
-/

public section

open Set Matrix MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem avgLpNorm_cube_comp (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : MeasurePreserving e volume volume)
    (hg : ∀ u v s, e u ∈ cube (e v) s ↔ u ∈ cube v s)
    (x : PDE.Vec d) (r : ℝ) (q : ℝ≥0∞) (f : PDE.Vec d → ℝ) :
    avgLpNorm q (cube x r) (f ∘ e) = avgLpNorm q (cube (e x) r) f := by
  have hQ : e '' cube x r = cube (e x) r := by
    ext y
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    exact (hg w x r).symm
  have hm := (he.restrict_image_emb e.measurableEmbedding (cube x r)).map_eq
  rw [hQ] at hm
  have hv : volume (cube x r) = volume (cube (e x) r) := by
    rw [← hQ]
    have h := he.measure_preimage_emb e.measurableEmbedding (e '' cube x r)
    rwa [e.injective.preimage_image] at h
  unfold avgLpNorm
  rw [← e.measurableEmbedding.eLpNorm_map_measure, Measure.map_smul _
    e.continuous.measurable.aemeasurable, hm, hv]

/-- The increment event is invariant under a measure preserving change of variables which
preserves cube membership, acts on the tiling centers, and preserves the Euclidean norm of the
drift increment. -/
private theorem incrementEvent_iff_of_transport {p : ConstructionParams d} {n : ℕ}
    {ω ω₂ : Realization d} (e : PDE.Vec d ≃ₜ PDE.Vec d)
    (he : MeasurePreserving e volume volume)
    (hg : ∀ u v s, e u ∈ cube (e v) s ↔ u ∈ cube v s)
    (τ κ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hτ : ∀ y, latticePoint (τ y) = e (latticePoint y))
    (hκ : ∀ y k, e (latticePoint y + p.S.r n • latticePoint k) =
      latticePoint (τ y) + p.S.r n • latticePoint (κ k))
    (hb : ∀ x, PDE.vecEuclideanNorm (ω₂.b (p.S.m (n + 1)) x - ω₂.b (p.S.m n) x) =
      PDE.vecEuclideanNorm (ω.b (p.S.m (n + 1)) (e x) - ω.b (p.S.m n) (e x)))
    (y : Fin d → ℤ) :
    incrementEvent p n y ω₂ ↔ incrementEvent p n (τ y) ω := by
  unfold incrementEvent
  refine Equiv.forall_congr κ fun k => imp_congr ?_ ?_
  · rw [← hκ, hτ]
    constructor
    · rintro ⟨u, hu1, hu2⟩
      exact ⟨e u, (hg _ _ _).mpr hu1, (hg _ _ _).mpr hu2⟩
    · rintro ⟨u, hu1, hu2⟩
      obtain ⟨w, rfl⟩ := e.surjective u
      exact ⟨w, (hg _ _ _).mp hu1, (hg _ _ _).mp hu2⟩
  · have h := avgLpNorm_cube_comp e he hg (latticePoint y + p.S.r n • latticePoint k) (p.S.r n)
      (2 * d : ℕ) (fun x => PDE.vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x))
    rw [hκ] at h
    rw [← h]
    exact Iff.of_eq (congrArg (fun f => avgLpNorm _ _ f ≤ _) (funext hb))

/-- The cap is invariant under a sup-norm isometry which preserves cube membership and moves the
densities and good events of the earlier dates. -/
private theorem capEvent_iff_of_transport {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {G : ∀ j, j < n → (Fin d → ℤ) → Realization d → Prop} {ω ω₂ : Realization d}
    (g : PDE.Vec d ≃ PDE.Vec d) (τ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hτ : ∀ w, latticePoint (τ w) = g (latticePoint w))
    (hg : ∀ u v s, g u ∈ cube (g v) s ↔ u ∈ cube v s)
    (hdist : ∀ u v, dist (g u) (g v) = dist u v)
    (hρ : ∀ j < n, ∀ u, (run.state j ω₂).fields.rho u = (run.state j ω).fields.rho (g u))
    (hG : ∀ j (hj : j < n) w, G j hj w ω₂ ↔ G j hj (τ w) ω) (y : Fin d → ℤ) :
    capEvent p run n G y ω₂ ↔ capEvent p run n G (τ y) ω := by
  unfold capEvent
  refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => not_congr ?_
  have hF := failure_iff_of_transport (p := p) (G := G j hj) g τ hτ hg (hρ j hj) (hG j hj)
  have hd (w w' : Fin d → ℤ) : dist (latticePoint (τ w)) (latticePoint (τ w')) =
      dist (latticePoint w) (latticePoint w') := by
    rw [hτ, hτ, hdist]
  have hm (w : Fin d → ℤ) : latticePoint (τ w) ∈ cube (latticePoint (τ y)) (59 * p.S.r n) ↔
      latticePoint w ∈ cube (latticePoint y) (59 * p.S.r n) := by
    rw [hτ, hτ]
    exact hg _ _ _
  constructor
  · rintro ⟨W, hcard, hmem, hsep, hfail⟩
    refine ⟨W.map τ.toEmbedding, by rwa [Finset.card_map], ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact (hm a).mpr (hmem a ha)
    · intro w hw w' hw' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw'
      change _ ≤ dist (latticePoint (τ a)) (latticePoint (τ b))
      rw [hd]
      exact hsep a ha b hb fun h => hne (congrArg _ h)
    · intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact (hF a).mp (hfail a ha)
  · rintro ⟨W, hcard, hmem, hsep, hfail⟩
    have hmap (w : Fin d → ℤ) (hw : w ∈ W.map τ.symm.toEmbedding) : τ w ∈ W := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      change τ (τ.symm a) ∈ W
      rwa [τ.apply_symm_apply]
    refine ⟨W.map τ.symm.toEmbedding, by rwa [Finset.card_map], ?_, ?_, ?_⟩
    · intro w hw
      exact (hm w).mp (hmem _ (hmap w hw))
    · intro w hw w' hw' hne
      rw [← hd]
      exact hsep _ (hmap w hw) _ (hmap w' hw') fun h => hne (τ.injective h)
    · intro w hw
      exact (hF w).mpr (hfail _ (hmap w hw))

private theorem latticePoint_injective_events :
    Function.Injective (latticePoint (d := d)) := by
  intro y w h
  funext i
  have hi : (y i : ℝ) = (w i : ℝ) := congrFun h i
  exact_mod_cast hi

private theorem signed_apply {R : PDE.Mat d} {π : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hR : ∀ i j, R i j = if i = π j then s j else 0) (x : PDE.Vec d) (i : Fin d) :
    (R *ᵥ x) (π i) = s i * x i := by
  change ∑ j, R (π i) j * x j = s i * x i
  rw [Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (π.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem signed_mem_cube {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u v : PDE.Vec d) (r : ℝ) :
    R *ᵥ u ∈ cube (R *ᵥ v) r ↔ u ∈ cube v r := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (π.surjective.forall (p := fun i =>
    (R *ᵥ v) i - r / 2 < (R *ᵥ u) i ∧ (R *ᵥ u) i < (R *ᵥ v) i + r / 2)).trans ?_
  refine forall_congr' fun i => ?_
  rw [signed_apply hπ, signed_apply hπ]
  rcases hs i with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

private theorem signed_supNorm_le {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u : PDE.Vec d) : ‖R *ᵥ u‖ ≤ ‖u‖ := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
  obtain ⟨k, rfl⟩ := π.surjective i
  rw [signed_apply hπ, norm_mul]
  have h1 : ‖s k‖ = 1 := by
    rcases hs k with h | h <;> simp only [h, norm_neg, norm_one]
  rw [h1, one_mul]
  exact norm_le_pi_norm u k

private theorem signed_supDist {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u v : PDE.Vec d) :
    dist (R *ᵥ u) (R *ᵥ v) = dist u v := by
  have hT : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  refine le_antisymm (signed_supNorm_le hR _) ?_
  have h := signed_supNorm_le hT (R *ᵥ (u - v))
  rwa [Matrix.mulVec_mulVec, show Rᵀ * R = 1 from hR.transpose_mul_self,
    Matrix.one_mulVec] at h

private theorem signed_euclideanNorm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (R *ᵥ x) = PDE.vecEuclideanNorm x := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq]
  congr 1
  calc
    _ = ∑ i, ((R *ᵥ x) (π i)) ^ 2 := (Equiv.sum_comp π _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [signed_apply hπ x i]
      rcases hs i with h | h <;> simp only [h, one_mul, neg_one_mul, neg_sq]

/-- A signed permutation matrix acts on the integer lattice by a bijection. -/
private theorem exists_lattice_action {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) :
    ∃ τ : (Fin d → ℤ) ≃ (Fin d → ℤ), ∀ y, latticePoint (τ y) = R *ᵥ latticePoint y := by
  have hex {M : PDE.Mat d} (hM : Homogenization.IsSignedPermutationMatrix M)
      (y : Fin d → ℤ) : ∃ y' : Fin d → ℤ, latticePoint y' = M *ᵥ latticePoint y := by
    obtain ⟨π, s, hs, hπ⟩ := hM
    refine ⟨fun i => if s (π.symm i) = 1 then y (π.symm i) else -y (π.symm i), ?_⟩
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [signed_apply hπ (latticePoint y) j]
    change ((if s (π.symm (π j)) = 1 then y (π.symm (π j))
      else -y (π.symm (π j)) : ℤ) : ℝ) = s j * (y j : ℝ)
    rw [π.symm_apply_apply]
    rcases hs j with h | h
    · simp only [h, ite_true, one_mul]
    · simp only [h, neg_one_mul]
      norm_num
  choose f hf using hex hR
  have hbij : Function.Bijective f := by
    constructor
    · intro y w h
      apply latticePoint_injective_events
      have h' := congrArg (fun v => Rᵀ *ᵥ latticePoint v) h
      simpa only [hf, Matrix.mulVec_mulVec, show Rᵀ * R = 1 from hR.transpose_mul_self,
        Matrix.one_mulVec] using h'
    · intro y
      obtain ⟨w, hw⟩ := hex (M := Rᵀ) hR.transpose y
      refine ⟨w, latticePoint_injective_events ?_⟩
      rw [hf, hw, Matrix.mulVec_mulVec, show R * Rᵀ = 1 from hR.mul_transpose_self,
        Matrix.one_mulVec]
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-- The good events at stage `n + 1` are covariant, given the covariance of the stage test and
(H1) at the stages `j ≤ n` (Section 5). -/
theorem isCovariantEvents_good_succ {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    (hstage : IsCovariantEvents (stageTest p kit run n)) :
    IsCovariantEvents (good p kit run (n + 1)) := by
  constructor
  · intro z y ω
    rw [good_succ, good_succ]
    let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight (latticePoint z)
    let τ : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight z
    have hτ (w : Fin d → ℤ) : latticePoint (τ w) = e (latticePoint w) := by
      funext i
      change ((w i + z i : ℤ) : ℝ) = (w i : ℝ) + (z i : ℝ)
      exact Int.cast_add _ _
    have hg (u v : PDE.Vec d) (s : ℝ) : e u ∈ cube (e v) s ↔ u ∈ cube v s := by
      change u + latticePoint z ∈ cube (v + latticePoint z) s ↔ _
      simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply]
      exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
        fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
    refine and_congr (hstage.1 z y ω) (and_congr ?_ ?_)
    · refine incrementEvent_iff_of_transport e (measurePreserving_add_right volume _) hg τ
        (Equiv.refl _) hτ (fun w k => ?_) (fun x => rfl) y
      rw [hτ]
      exact add_right_comm _ _ _
    · refine capEvent_iff_of_transport e.toEquiv τ hτ hg (fun u v => dist_add_right u v _)
        (fun j hj u => ?_) (fun j hj w => ?_) y
      · exact congrFun ((hI j (Nat.lt_succ_iff.mp hj)).h1_state.2.1 z ω).1 u
      · exact (hI j (Nat.lt_succ_iff.mp hj)).h1_events.2.1 z w ω
  · intro R hR y y' hy ω
    rw [good_succ, good_succ]
    let e : PDE.Vec d ≃ₜ PDE.Vec d := Homogenization.signedPermutationHomeomorph R hR
    obtain ⟨τ, hτ⟩ := exists_lattice_action hR
    have hy' : y' = τ y := latticePoint_injective_events (hy.trans (hτ y).symm)
    have hg (u v : PDE.Vec d) (s : ℝ) : e u ∈ cube (e v) s ↔ u ∈ cube v s :=
      signed_mem_cube hR u v s
    refine and_congr (hstage.2 R hR y y' hy ω) (and_congr ?_ ?_)
    · rw [hy']
      refine incrementEvent_iff_of_transport e
        (Homogenization.measurePreserving_matVecMul_signedPermutation hR) hg τ τ hτ
        (fun w k => ?_) (fun x => ?_) y
      · rw [hτ, hτ]
        change R *ᵥ (latticePoint w + p.S.r n • latticePoint k) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      · change PDE.vecEuclideanNorm (Rᵀ *ᵥ ω.b (p.S.m (n + 1)) (R *ᵥ x) -
          Rᵀ *ᵥ ω.b (p.S.m n) (R *ᵥ x)) = _
        rw [← Matrix.mulVec_sub]
        exact signed_euclideanNorm (R := Rᵀ) hR.transpose _
    · rw [hy']
      refine capEvent_iff_of_transport e.toEquiv τ hτ hg (signed_supDist hR)
        (fun j hj u => ?_) (fun j hj w => ?_) y
      · exact congrFun ((hI j (Nat.lt_succ_iff.mp hj)).h1_state.2.2 R hR ω).1 u
      · exact (hI j (Nat.lt_succ_iff.mp hj)).h1_events.2.2 R hR w (τ w) (hτ w) ω

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.RunObligations.CubeCoeff
import IsotropicDrift.Foundations.RunObligations.HoleCovariance
import IsotropicDrift.Proofs.ContrLocality.Transport

/-!
# Translation and signed-permutation covariance of the contraction test

Section 10.
-/

public section

open Set Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The cube coefficient reads only the values `(ρ, h, 𝒫, ℋ)` of the state. -/
private theorem cubeCoeff_congr_sameValues (K : DimensionalConstants d) (D : Set (Hole d))
    {st st' : State d} (h : st.SameValues st') (ω : Realization d) (σ : ℝ)
    (Q : Set (PDE.Vec d)) : cubeCoeff K D st ω σ Q = cubeCoeff K D st' ω σ Q := by
  obtain ⟨hρ, hh, hl, hp⟩ := h
  unfold cubeCoeff State.coeff
  rw [hρ, hh, hl, hp]

/-- Under the induction hypothesis every label of every realization has generation at most `n`. -/
private theorem state_generation_le {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (ω : Realization d) : ∀ β ∈ (run.state n ω).labels, β.generation ≤ n := by
  intro β hβ
  by_cases hω : InRealizationSpace p.Lam ω
  · exact ((hInd.h2 ω hω).1.1.1 β hβ).2.2
  · have hinit : run.state n ω = State.initial := by
      cases n with
      | zero => exact hRun.state_zero ω
      | succ m => exact (hRun.off m (Nat.lt_succ_self m) ω hω).1
    rw [hinit] at hβ
    exact (notMem_empty _ hβ).elim

private theorem latticePoint_injective' :
    Function.Injective (latticePoint : (Fin d → ℤ) → PDE.Vec d) := fun _ _ h =>
  funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

private theorem latticePoint_add' (a b : Fin d → ℤ) :
    latticePoint (a + b) = latticePoint a + latticePoint b :=
  funext fun i => Int.cast_add (a i) (b i)

private theorem cube_add_right (v u w : PDE.Vec d) (s : ℝ) :
    u + v ∈ cube (w + v) s ↔ u ∈ cube w s := by
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, Pi.add_apply]
  exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
    fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

/-- Integer translation covariance of the contraction test. -/
theorem contrTest_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    (z y : Fin d → ℤ) (ω : Realization d) :
    contrTest p run n (good p kit run n) y (ω.shift z) ↔
      contrTest p run n (good p kit run n) (y + z) ω := by
  let g : PDE.Vec d ≃ PDE.Vec d := Equiv.addRight (latticePoint z)
  let τ : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight z
  have hτ (w : Fin d → ℤ) : latticePoint (τ w) = g (latticePoint w) := latticePoint_add' w z
  have hg (u v : PDE.Vec d) (s : ℝ) : g u ∈ cube (g v) s ↔ u ∈ cube v s :=
    cube_add_right (latticePoint z) u v s
  have hS := hInd.h1_state.2.1 z ω
  have hρ (u : PDE.Vec d) : (run.state n (ω.shift z)).fields.rho u =
      (run.state n ω).fields.rho (g u) := congrFun hS.1 u
  have hF := failure_iff_of_transport (p := p) (G := good p kit run n) g τ hτ hg hρ
    fun w => hInd.h1_events.2.1 z w ω
  have hx (w j : Fin d → ℤ) :
      latticePoint (τ w) + contrSide p n • latticePoint j =
        g (latticePoint w + contrSide p n • latticePoint j) := by
    rw [hτ]
    exact add_right_comm _ _ _
  refine contrTest_iff_of_transport τ (Equiv.refl _) (fun _ => Iff.rfl) (LinearEquiv.refl ℝ _)
    (fun _ => rfl) (fun _ _ => Iff.rfl) (fun w => ?_) (fun w j => ?_) (fun w j M => ?_)
  · rw [hτ, show latticePoint (y + z) = g (latticePoint y) from latticePoint_add' y z]
    exact (cube_subset_cube_iff_of_equiv hg _ _ _ _).symm
  · rw [Equiv.refl_apply, hx]
    exact isStopped_iff_of_transport g τ hτ hg (fun u v => dist_add_right u v _) hF _
  · intro V V' c c'
    change (IsCGData V c ∧ IsCoarseGrainedMatrix V c M) ↔
      (IsCGData V' c' ∧ IsCoarseGrainedMatrix V' c' M)
    let e : PDE.Vec d ≃ₜ PDE.Vec d := Homeomorph.addRight (-latticePoint z)
    have he (u v : PDE.Vec d) :
        PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) :=
      congrArg PDE.vecEuclideanNorm (add_sub_add_right_eq_sub u v (-latticePoint z))
    have hV' : V' = cube (g (latticePoint w + contrSide p n • latticePoint j))
        (contrSide p n) := by
      rw [← hx]
      rfl
    have himage : (fun u => u - latticePoint z) '' V' = V := by
      rw [hV']
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine (hg _ _ _).mp ?_
        rwa [show g (v - latticePoint z) = v from sub_add_cancel v _]
      · intro hu
        exact ⟨g u, (hg _ _ _).mpr hu, add_sub_cancel_right u _⟩
    have hholes : holes p (run.state n (ω.shift z)).labels =
        (fun h : Hole d => (⟨(· - latticePoint z) '' h.carrier,
          h.rootCenter - latticePoint z, h.rootRadius⟩ : Hole d)) ''
          holes p (run.state n ω).labels := by
      have hl : (run.state n (ω.shift z)).labels =
          mapLabel e '' (run.state n ω).labels := hS.2.2.1
      have heq : (fun u : PDE.Vec d => u - latticePoint z) = e :=
        funext fun u => sub_eq_add_neg _ _
      have hroot (h : Hole d) : h.rootCenter - latticePoint z = e h.rootCenter :=
        sub_eq_add_neg _ _
      unfold holes
      rw [hl, holeSet_image e he _ n (state_generation_le hRun hInd ω), heq]
      simp only [hroot]
    have hc : c = fun u => c' (u - -latticePoint z) := by
      have h := cubeCoeff_shift p.K (holes p (run.state n ω).labels) (run.state n ω) ω
        (run.sigma n) V' z
      rw [← hholes, himage, ← cubeCoeff_congr_sameValues _ _ hS] at h
      refine h.trans (funext fun u => ?_)
      rw [sub_neg_eq_add]
      rfl
    have htrans : PDE.translateSet (-latticePoint z) V' = V := by
      rw [← himage]
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, sub_eq_add_neg _ _⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, sub_eq_add_neg _ _⟩
    constructor
    · intro h
      have h' := cgData_translate (latticePoint z) h
      have hVV : PDE.translateSet (latticePoint z) V = V' := by
        rw [← htrans]
        ext u
        constructor
        · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩
          rwa [neg_add_cancel_right]
        · intro hu
          exact ⟨u + -latticePoint z, ⟨u, hu, rfl⟩, (neg_add_cancel_right u _).symm⟩
      have hcc : (fun u => c (u - latticePoint z)) = c' := by
        funext u
        rw [hc]
        change c' (u - latticePoint z - -latticePoint z) = c' u
        rw [sub_neg_eq_add, sub_add_cancel]
      rwa [hVV, hcc] at h'
    · intro h
      have h' := cgData_translate (-latticePoint z) h
      rwa [htrans, ← hc] at h'

/-- An integer vector moved by a signed permutation matrix. -/
private noncomputable def latticePerm (R : PDE.Mat d) (y : Fin d → ℤ) : Fin d → ℤ :=
  fun i => ∑ j, ⌊R i j⌋ * y j

private theorem latticePoint_latticePerm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (y : Fin d → ℤ) :
    latticePoint (latticePerm R y) = R *ᵥ latticePoint y := by
  obtain ⟨σ, s, hs, hσ⟩ := hR
  have hint (i j : Fin d) : ((⌊R i j⌋ : ℤ) : ℝ) = R i j := by
    rw [hσ]
    split
    · rcases hs j with h | h
      · rw [h, Int.floor_one, Int.cast_one]
      · rw [h, Int.floor_neg, Int.ceil_one, Int.cast_neg, Int.cast_one]
    · rw [Int.floor_zero, Int.cast_zero]
  funext i
  change ((∑ j, ⌊R i j⌋ * y j : ℤ) : ℝ) = ∑ j, R i j * ((y j : ℤ) : ℝ)
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, hint]

private noncomputable def latticePermEquiv (R : PDE.Mat d)
    (hR : Homogenization.IsSignedPermutationMatrix R) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun := latticePerm R
  invFun := latticePerm Rᵀ
  left_inv y := latticePoint_injective' <| by
    rw [latticePoint_latticePerm (show Homogenization.IsSignedPermutationMatrix Rᵀ from
      hR.transpose), latticePoint_latticePerm hR, Matrix.mulVec_mulVec,
      show Rᵀ * R = 1 from hR.transpose_mul_self, Matrix.one_mulVec]
  right_inv y := latticePoint_injective' <| by
    rw [latticePoint_latticePerm hR, latticePoint_latticePerm
      (show Homogenization.IsSignedPermutationMatrix Rᵀ from hR.transpose), Matrix.mulVec_mulVec,
      show R * Rᵀ = 1 from hR.mul_transpose_self, Matrix.one_mulVec]

private theorem signedPerm_mulVec_apply {R : PDE.Mat d} {σ : Equiv.Perm (Fin d)}
    {s : Fin d → ℝ} (hR : ∀ i j, R i j = if i = σ j then s j else 0)
    (x : PDE.Vec d) (i : Fin d) : (R *ᵥ x) (σ i) = s i * x i := by
  change ∑ j, R (σ i) j * x j = s i * x i
  rw [Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (σ.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

private theorem signedPerm_mem_cube {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u v : PDE.Vec d) (r : ℝ) :
    R *ᵥ u ∈ cube (R *ᵥ v) r ↔ u ∈ cube v r := by
  obtain ⟨σ, s, hs, hσ⟩ := hR
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (σ.surjective.forall (p := fun i =>
    (R *ᵥ v) i - r / 2 < (R *ᵥ u) i ∧ (R *ᵥ u) i < (R *ᵥ v) i + r / 2)).trans ?_
  refine forall_congr' fun i => ?_
  rw [signedPerm_mulVec_apply hσ, signedPerm_mulVec_apply hσ]
  rcases hs i with h | h
  · simp only [h, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

private theorem signedPerm_norm_le {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u : PDE.Vec d) : ‖R *ᵥ u‖ ≤ ‖u‖ := by
  obtain ⟨σ, s, hs, hσ⟩ := hR
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
  obtain ⟨k, rfl⟩ := σ.surjective i
  rw [signedPerm_mulVec_apply hσ, norm_mul]
  have h1 : ‖s k‖ = 1 := by
    rcases hs k with h | h <;> simp only [h, norm_neg, norm_one]
  rw [h1, one_mul]
  exact norm_le_pi_norm u k

private theorem signedPerm_dist {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (u v : PDE.Vec d) :
    dist (R *ᵥ u) (R *ᵥ v) = dist u v := by
  have hT : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  refine le_antisymm (signedPerm_norm_le hR _) ?_
  have h := signedPerm_norm_le hT (R *ᵥ (u - v))
  rwa [Matrix.mulVec_mulVec, show Rᵀ * R = 1 from hR.transpose_mul_self,
    Matrix.one_mulVec] at h

private theorem mem_contrTiles_iff (p : ConstructionParams d) (n : ℕ) (j : Fin d → ℤ) :
    j ∈ contrTiles p n ↔ ‖latticePoint j‖ ≤
      (((3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) - 1) / 2 : ℕ) : ℝ) := by
  unfold contrTiles
  rw [Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← abs_le]
  change _ ↔ ‖((j i : ℤ) : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
  exact Int.cast_le.symm

private noncomputable def conjEquiv (R : PDE.Mat d) (hR : Rᵀ * R = 1) : Mat2 d ≃ₗ[ℝ] Mat2 d where
  toFun M := Foundations.diagBlock Rᵀ * M * Foundations.diagBlock R
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  invFun M := Foundations.diagBlock R * M * Foundations.diagBlock Rᵀ
  left_inv M := by
    have h : Foundations.diagBlock R * Foundations.diagBlock Rᵀ = 1 := by
      rw [Foundations.diagBlock_mul, mul_eq_one_comm.1 hR, Foundations.diagBlock_one]
    change Foundations.diagBlock R * (Foundations.diagBlock Rᵀ * M * Foundations.diagBlock R) *
      Foundations.diagBlock Rᵀ = M
    simp only [Matrix.mul_assoc]
    rw [h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]
  right_inv M := by
    have h : Foundations.diagBlock Rᵀ * Foundations.diagBlock R = 1 := by
      rw [Foundations.diagBlock_mul, hR, Foundations.diagBlock_one]
    change Foundations.diagBlock Rᵀ * (Foundations.diagBlock R * M * Foundations.diagBlock Rᵀ) *
      Foundations.diagBlock R = M
    simp only [Matrix.mul_assoc]
    rw [h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem conjEquiv_bSigma (R : PDE.Mat d) (hR : Rᵀ * R = 1) (s : ℝ) :
    conjEquiv R hR (bSigma s) = bSigma s := by
  change Foundations.diagBlock Rᵀ * bSigma s * Foundations.diagBlock R = bSigma s
  simp only [Foundations.diagBlock, bSigma, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR,
    smul_zero]

private theorem quadratic_conj (R : PDE.Mat d) (M : Mat2 d) (v : Vec2 d) :
    v ⬝ᵥ ((Foundations.diagBlock Rᵀ * M * Foundations.diagBlock R) *ᵥ v) =
      (Foundations.diagBlock R *ᵥ v) ⬝ᵥ (M *ᵥ (Foundations.diagBlock R *ᵥ v)) := by
  rw [← Foundations.diagBlock_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem conjEquiv_loewner (R : PDE.Mat d) (hR : Rᵀ * R = 1) (M N : Mat2 d) :
    LoewnerLE (conjEquiv R hR M) (conjEquiv R hR N) ↔ LoewnerLE M N := by
  change (∀ v : Vec2 d, v ⬝ᵥ ((Foundations.diagBlock Rᵀ * M * Foundations.diagBlock R) *ᵥ v) ≤
      v ⬝ᵥ ((Foundations.diagBlock Rᵀ * N * Foundations.diagBlock R) *ᵥ v)) ↔
    ∀ v : Vec2 d, v ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)
  simp only [quadratic_conj]
  constructor
  · intro h v
    have h1 : Foundations.diagBlock R *ᵥ ((Foundations.diagBlock R)ᵀ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Foundations.diagBlock_mul_transpose_self hR, Matrix.one_mulVec]
    simpa only [h1] using h ((Foundations.diagBlock R)ᵀ *ᵥ v)
  · exact fun h v => h _

/-- Signed-permutation covariance of the contraction test. -/
theorem contrTest_perm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
    {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R) (y y' : Fin d → ℤ)
    (hy : latticePoint y' = PDE.matVecMul R (latticePoint y)) (ω : Realization d) :
    contrTest p run n (good p kit run n) y (ω.perm R) ↔
      contrTest p run n (good p kit run n) y' ω := by
  have hRR : Rᵀ * R = 1 := hR.transpose_mul_self
  have hRR' : R * Rᵀ = 1 := hR.mul_transpose_self
  have hRt : Homogenization.IsSignedPermutationMatrix Rᵀ := hR.transpose
  let g : PDE.Vec d ≃ PDE.Vec d := (Homogenization.signedPermutationHomeomorph R hR).toEquiv
  let τ := latticePermEquiv R hR
  have hτ (w : Fin d → ℤ) : latticePoint (τ w) = g (latticePoint w) :=
    latticePoint_latticePerm hR w
  have hg (u v : PDE.Vec d) (s : ℝ) : g u ∈ cube (g v) s ↔ u ∈ cube v s :=
    signedPerm_mem_cube hR u v s
  have hS := hInd.h1_state.2.2 R hR ω
  have hρ (u : PDE.Vec d) : (run.state n (ω.perm R)).fields.rho u =
      (run.state n ω).fields.rho (g u) := congrFun hS.1 u
  have hF := failure_iff_of_transport (p := p) (G := good p kit run n) g τ hτ hg hρ
    fun w => hInd.h1_events.2.2 R hR w (τ w) (hτ w) ω
  have hx (w j : Fin d → ℤ) :
      latticePoint (τ w) + contrSide p n • latticePoint (τ j) =
        g (latticePoint w + contrSide p n • latticePoint j) := by
    rw [hτ, hτ]
    change R *ᵥ latticePoint w + contrSide p n • (R *ᵥ latticePoint j) =
      R *ᵥ (latticePoint w + contrSide p n • latticePoint j)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hy' : y' = τ y := latticePoint_injective' (hy.trans (hτ y).symm)
  have htiles (j : Fin d → ℤ) : τ j ∈ contrTiles p n ↔ j ∈ contrTiles p n := by
    rw [mem_contrTiles_iff, mem_contrTiles_iff, hτ]
    have h := signedPerm_dist hR (latticePoint j) 0
    rw [Matrix.mulVec_zero, dist_zero_right, dist_zero_right] at h
    exact Iff.of_eq (congrArg (· ≤ _) h)
  refine contrTest_iff_of_transport τ τ htiles (conjEquiv R hRR)
    (conjEquiv_bSigma R hRR) (conjEquiv_loewner R hRR) (fun w => ?_) (fun w j => ?_)
    (fun w j M => ?_)
  · rw [hτ, show latticePoint y' = g (latticePoint y) from hy]
    exact (cube_subset_cube_iff_of_equiv hg _ _ _ _).symm
  · rw [hx]
    exact isStopped_iff_of_transport g τ hτ hg (signedPerm_dist hR) hF _
  · intro V V' c c'
    let e := (Homogenization.signedPermutationHomeomorph R hR).symm
    have he (u v : PDE.Vec d) :
        PDE.vecEuclideanNorm (e u - e v) = PDE.vecEuclideanNorm (u - v) := by
      change Real.sqrt (dotProduct (Rᵀ *ᵥ u - Rᵀ *ᵥ v) (Rᵀ *ᵥ u - Rᵀ *ᵥ v)) =
        Real.sqrt (dotProduct (u - v) (u - v))
      rw [← Matrix.mulVec_sub, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
    have hV' : V' = cube (g (latticePoint w + contrSide p n • latticePoint j))
        (contrSide p n) := by
      rw [← hx]
    have hback (u : PDE.Vec d) : g (Rᵀ *ᵥ u) = u := by
      change R *ᵥ (Rᵀ *ᵥ u) = u
      rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
    have hforth (u : PDE.Vec d) : Rᵀ *ᵥ g u = u := by
      change Rᵀ *ᵥ (R *ᵥ u) = u
      rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
    have himage : (fun u => Rᵀ *ᵥ u) '' V' = V := by
      rw [hV']
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine (hg _ _ _).mp ?_
        rwa [hback]
      · intro hu
        exact ⟨g u, (hg _ _ _).mpr hu, hforth u⟩
    have himage' : (fun u => R *ᵥ u) '' V = V' := by
      rw [← himage, image_image]
      conv_rhs => rw [← image_id V']
      exact image_congr fun u _ => hback u
    have hholes : holes p (run.state n (ω.perm R)).labels =
        (fun h : Hole d => (⟨PDE.matVecMul Rᵀ '' h.carrier,
          PDE.matVecMul Rᵀ h.rootCenter, h.rootRadius⟩ : Hole d)) ''
          holes p (run.state n ω).labels := by
      have hl : (run.state n (ω.perm R)).labels =
          mapLabel e '' (run.state n ω).labels := hS.2.2.1
      unfold holes
      rw [hl, holeSet_image e he _ n (state_generation_le hRun hInd ω)]
      rfl
    have hc : c = fun u => Rᵀ * c' (R *ᵥ u) * R := by
      have h := cubeCoeff_perm p.K (holes p (run.state n ω).labels) (run.state n ω) ω
        (run.sigma n) V' R hR
      rw [← hholes, show PDE.matVecMul Rᵀ '' V' = V from himage,
        ← cubeCoeff_congr_sameValues _ _ hS] at h
      exact h
    constructor
    · intro h
      have h' := cgData_orthogonal (R := Rᵀ)
        (by rw [Matrix.transpose_transpose]; exact hRR') h
      have hcc : (fun u => Rᵀᵀ * c (Rᵀ *ᵥ u) * Rᵀ) = c' := by
        funext u
        rw [hc, Matrix.transpose_transpose]
        dsimp only
        rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
        simp only [Matrix.mul_assoc]
        rw [hRR', Matrix.mul_one, ← Matrix.mul_assoc, hRR', Matrix.one_mul]
      have hM : Foundations.diagBlock Rᵀᵀ * conjEquiv R hRR M * Foundations.diagBlock Rᵀ = M := by
        rw [Matrix.transpose_transpose]
        exact (conjEquiv R hRR).symm_apply_apply M
      simp only [hcc, hM] at h'
      rwa [show (fun x => Rᵀᵀ *ᵥ x) '' V = V' by
        rw [Matrix.transpose_transpose]; exact himage'] at h'
    · intro h
      have h' := cgData_orthogonal hRR h
      rw [himage, ← hc] at h'
      exact h'

/-- The covariance clause of the contraction test, with the induction hypothesis at stage `n`. -/
theorem isCovariantEvents_contrTest {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n) :
    IsCovariantEvents (fun z => contrTest p run n (good p kit run n) z) :=
  ⟨fun z y ω => contrTest_shift hRun hInd z y ω,
    fun _ hR y y' hy ω => contrTest_perm hRun hInd hR y y' hy ω⟩

end IsotropicDrift.Construction

end

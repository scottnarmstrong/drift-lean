/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughGradient.Estimate
import IsotropicDrift.Proofs.UpdateSolve.Unique
import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Local `L^{2d}` integrability of the gradient of a Dirichlet solution (Section 11)

Lemma `l.rough`(ii) with `e = 0` and `F = f_ν`, applied on the balls on which the coefficient is
within `c₂ κ` of `κ (Id + k₀)`, and a finite cover of a compact subset of the domain.
-/

public section

open MeasureTheory Filter Set
open PDE IsotropicDrift.Foundations
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `L^p` (`0 < p < ∞`) on the union of two sets from `L^p` on each. -/
theorem memLp_restrict_union {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {s t : Set α}
    (hs : MemLp f p (μ.restrict s)) (ht : MemLp f p (μ.restrict t)) :
    MemLp f p (μ.restrict (s ∪ t)) := by
  refine lt_of_le_of_lt (eLpNorm_mono_measure f (Measure.restrict_union_le s t)) ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hs.aestronglyMeasurable.add_measure ht.aestronglyMeasurable),
    lintegral_add_measure]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hs).ne
  · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt ht).ne

/-- `L^p` on a finite union of sets from `L^p` on each. -/
theorem memLp_restrict_finset_biUnion {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) {s : ι → Set α} [DecidableEq ι]
    (t : Finset ι) (h : ∀ i ∈ t, MemLp f p (μ.restrict (s i))) :
    MemLp f p (μ.restrict (⋃ i ∈ t, s i)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact memLp_restrict_union hp0 hpt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The gradient of a test function vanishes off its support. -/
private theorem grad_eq_zero_of_notMem {V : Set (Vec d)} (φ : WeakTestFunction V) {x : Vec d}
    (hx : x ∉ V) : φ.grad x = 0 := by
  funext i
  have hnt : x ∉ tsupport φ.toFun := fun h => hx (φ.tsupport_subset h)
  have hev : φ.toFun =ᶠ[nhds x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
  change fderiv ℝ φ.toFun x (basisVec i) = 0
  rw [hev.fderiv_eq]
  simp

/-- The weak equation of a Dirichlet solution tested with a smooth function supported in a ball
`V ⊆ B`, for the `H¹` representative `v`. -/
private theorem weak_eq_ball {B V : Set (Vec d)} (hB : IsOpen B) (hVB : V ⊆ B)
    {A : Vec d → Mat d} {F : Vec d → Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hsol : IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du)
    (hF2 : MemVectorL2On B F) (v : H1Function B) (hv : v.grad =ᵐ[volume.restrict B] Du)
    (φ : WeakTestFunction V) :
    (∫ y in V, vecDot (matVecMul (A y) (v.grad y)) (φ.grad y)) =
      -∫ y in V, vecDot (F y) (φ.grad y) := by
  obtain ⟨-, -, -, -, -, -, -, htest⟩ := hsol
  let ψ := H10Function.ofContDiff hB φ.contDiff φ.hasCompactSupport
    (φ.tsupport_subset.trans hVB)
  have hψ : ψ.grad = φ.grad := rfl
  obtain ⟨hint, -, heq⟩ := htest ψ
  rw [hψ] at hint heq
  have hFg : IntegrableOn (fun x => vecDot (F x) (φ.grad x)) B :=
    integrableOn_vecDot_of_memVectorL2On hF2 ψ.toH1Function.gradMemL2
  have hpt : ∀ᵐ x ∂volume.restrict B, vecDot (matVecMul (A x) (Du x) + F x) (φ.grad x) =
      vecDot (matVecMul (A x) (v.grad x)) (φ.grad x) + vecDot (F x) (φ.grad x) := by
    filter_upwards [hv] with x hx
    rw [← hx]
    simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hG : IntegrableOn (fun x => vecDot (matVecMul (A x) (v.grad x)) (φ.grad x)) B := by
    have := (hint.congr_fun_ae hpt).sub hFg
    refine this.congr_fun (fun x => ?_) hB.measurableSet
    simp
  have hsum : (∫ x in B, vecDot (matVecMul (A x) (v.grad x)) (φ.grad x)) +
      ∫ x in B, vecDot (F x) (φ.grad x) = 0 := by
    rw [← integral_add hG hFg, ← integral_congr_ae hpt]
    simpa using heq
  have hres : ∀ g : Vec d → ℝ, (∀ x, x ∉ V → g x = 0) →
      ∫ x in B, g x = ∫ x in V, g x := fun g hg =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB.measurableSet hVB
      fun x hx => hg x hx.2
  have h1 := hres (fun x => vecDot (matVecMul (A x) (v.grad x)) (φ.grad x)) fun x hx => by
    rw [grad_eq_zero_of_notMem φ hx]
    simp [vecDot]
  have h2 := hres (fun x => vecDot (F x) (φ.grad x)) fun x hx => by
    rw [grad_eq_zero_of_notMem φ hx]
    simp [vecDot]
  rw [h1, h2] at hsum
  linarith only [hsum]

/-- **Local `L^{2d}` bound of the gradient** (Section 11): `l.rough`(ii) on balls where the
coefficient is close to `κ (Id + k₀)`, and a finite cover. -/
theorem dirichlet_gradient_locally_Lp (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
      ∀ {B : Set (Vec d)} {A : Vec d → Mat d} {F : Vec d → Vec d} {u : Vec d → ℝ}
        {Du : Vec d → Vec d},
        IsOpen B → AEStronglyMeasurable A (volume.restrict B) →
        IsDirichletSolution B A F (fun _ => 0) (fun _ => 0) (fun _ => 0) u Du →
        MemVectorL2On B F → (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K F) →
        (∀ x ∈ B, ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ euclideanBall x r ⊆ B ∧
          ∃ k : Mat d, k.transpose = -k ∧
            ∀ᵐ y ∂volume.restrict (euclideanBall x r), OpNormLe (A y - κ • (1 + k)) (c₂ * κ)) →
        ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K Du := by
  obtain ⟨c₂, h0, hhalf, hrough⟩ := RoughGradient.exists_rough_gradient d hd
  refine ⟨c₂, h0, hhalf, ?_⟩
  intro B A F u Du hB hAm hsol hF2 hFloc hclose K hK hKB
  obtain ⟨v, -, hv⟩ := exists_h1_rep_of_isDirichletSolution hsol
  have hloc : ∀ x ∈ B, ∃ r : ℝ, 0 < r ∧ euclideanBall x r ⊆ B ∧
      ∀ i, MemLp (fun y => Du y i) ((2 * d : ℕ) : ℝ≥0∞)
        (volume.restrict (euclideanBall x (r / 2))) := by
    intro x hx
    obtain ⟨r, κ, hr, hκ, hVB, k, hk, hcl⟩ := hclose x hx
    refine ⟨r, hr, hVB, ?_⟩
    have hVo : IsOpen (euclideanBall x r) := isOpen_euclideanBall _ _
    have hcomp : IsCompact (closure (euclideanBall x r)) := by
      have := HarnackCore.eBall_closure_compact x hr
      rwa [HarnackCore.eBall_eq_euclideanBall x hr] at this
    have hFV : ∀ i, MemLp (fun y => F y i) ((2 * d : ℕ) : ℝ≥0∞)
        (volume.restrict (euclideanBall x r)) := fun i =>
      (hFloc _ hcomp i).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have hmain := (hrough x r κ hr hκ k hk A (hAm.mono_measure (Measure.restrict_mono hVB le_rfl))
      (hcl.mono fun y hy ξ => hy ξ) (fun _ => 0) F (fun i => by simp) hFV (fun _ => 0)
      (by simp) (v.restrict hVo hVB)).1 (fun φ => ?_)
    · intro i
      have hsub : euclideanBall x (r / 2) ⊆ euclideanBall x r := by
        rw [← HarnackCore.eBall_eq_euclideanBall x (half_pos hr),
          ← HarnackCore.eBall_eq_euclideanBall x hr]
        exact HarnackCore.eBall_mono_radius x (by linarith)
      have hae : ∀ᵐ y ∂volume.restrict (euclideanBall x (r / 2)), v.grad y i = Du y i := by
        have := ae_restrict_of_ae_restrict_of_subset (hsub.trans hVB) hv
        filter_upwards [this] with y hy using by rw [hy]
      exact (hmain i).ae_eq hae
    · have h := weak_eq_ball hB hVB hsol hF2 v hv φ
      simpa [vecDot] using h
  choose! r hr hrB hDu using hloc
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x => euclideanBall x (r x / 2))
    fun x hx => (isOpen_euclideanBall _ _).mem_nhds (by
      rw [← HarnackCore.eBall_eq_euclideanBall x (half_pos (hr x (hKB hx)))]
      simp only [eBall, Set.mem_ofPred_eq, sub_self]
      rw [(vecEuclideanNorm_eq_zero_iff (x := (0 : Vec d))).mpr rfl]
      exact half_pos (hr x (hKB hx)))
  classical
  intro i
  have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : 2 * d ≠ 0)
  exact (memLp_restrict_finset_biUnion hp0 (ENNReal.natCast_ne_top _) t
    (fun x hx => hDu x (hKB (htK x hx)) i)).mono_measure (Measure.restrict_mono hKt le_rfl)

end IsotropicDrift.Construction

end

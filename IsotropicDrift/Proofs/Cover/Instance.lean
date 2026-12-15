/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.GeometryLinks.Links

/-!
# The geometric facts used by the cover, and the quantifier prefix

The consequences of `d.bigobstacle` (Section 7) used in Section 15, the
positive measure of `V_ext`, and the combination of two statements of the form "for all
dimensional constants chosen in order".
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ}

theorem eventuallyDim_and {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : EventuallyDim d Φ) (h' : EventuallyDim d Ψ) :
    EventuallyDim d fun K E => Φ K E ∧ Ψ K E := by
  unfold EventuallyDim at h h' ⊢
  filter_upwards [h, h'] with γA h h'
  filter_upwards [h, h'] with cEff h h'
  filter_upwards [h, h'] with rSep h h'
  filter_upwards [h, h'] with cShell h h'
  filter_upwards [h, h'] with cB h h'
  filter_upwards [h, h'] with cCap h h'
  filter_upwards [h, h'] with cDep h h'
  filter_upwards [h, h'] with c0 h h'
  intro K h1 h2 h3 h4 h5 E h6 h7 h8
  exact ⟨h K h1 h2 h3 h4 h5 E h6 h7 h8, h' K h1 h2 h3 h4 h5 E h6 h7 h8⟩

theorem eventuallyDim_mono {Φ Ψ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : EventuallyDim d Φ) (f : ∀ K E, Φ K E → Ψ K E) : EventuallyDim d Ψ := by
  unfold EventuallyDim at h ⊢
  filter_upwards [h] with γA h
  filter_upwards [h] with cEff h
  filter_upwards [h] with rSep h
  filter_upwards [h] with cShell h
  filter_upwards [h] with cB h
  filter_upwards [h] with cCap h
  filter_upwards [h] with cDep h
  filter_upwards [h] with c0 h
  intro K h1 h2 h3 h4 h5 E h6 h7 h8
  exact f K E (h K h1 h2 h3 h4 h5 E h6 h7 h8)

/-- The facts on admissible hierarchies used by the cover: the root bound of the holes, the
removed set lies in `B_{1.51}[ℋ]`, and `V_ext` has positive measure. -/
structure HierarchyFacts {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Prop where
  holes : ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ E ∈ holeSet H,
    E.rootRadius ≤ S.r n ∧ E.carrier ⊆ eBall E.rootCenter (1.01 * E.rootRadius)
  removed : ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H
  exterior : ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    volume (closure (oldObstacleSet H))ᶜ ≠ 0

theorem hierarchyFacts (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => HierarchyFacts S := by
  have h := eventuallyDim_and (eventuallyDim_and (eventuallyDim_and
    (eventuallyDim_and (hole_roots hd) (removed_subset_holes hd)) (obstacle_nesting hd))
    (hierarchy_half_volume hd)) (Vext_ae_eq_compl_oldObstacle hd)
  refine eventuallyDim_mono h fun K E h α hα hαd => ?_
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  have e4 := h4 α hα hαd
  have e5 := h5 α hα hαd
  unfold EventuallyScales at e1 e2 e3 e4 e5 ⊢
  filter_upwards [e1, e2, e3, e4, e5] with m e1 e2 e3 e4 e5
  filter_upwards [e1, e2, e3, e4, e5] with η e1 e2 e3 e4 e5
  intro S hS
  refine ⟨fun n H hH E hE => ?_, fun n H hH => (e2 S hS n H hH).1, fun n H hH => ?_⟩
  · have h := e1 S hS n H hH E hE
    exact ⟨h.2.1, h.2.2.2⟩
  have hr1 : (1 : ℝ) ≤ S.r n := one_le_pow₀ (by norm_num)
  have hr0 : 0 < S.r n := zero_lt_one.trans_le hr1
  have hRad : 5 ≤ cRad d := by
    unfold cRad
    have : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [this]
  have hAttach : 1 ≤ cAttach d := by
    unfold cAttach mAttach
    refine one_le_pow₀ ?_
    have : 0 ≤ Real.sqrt (2 * ((d : ℝ) + 1)) := Real.sqrt_nonneg _
    linarith only [this]
  have hmono : Monotone S.r := by
    refine monotone_nat_of_le_succ fun j => pow_le_pow_right₀ (by norm_num) ?_
    have hτ : 0 < K.tau α := by
      unfold DimensionalConstants.tau
      exact lt_min (by norm_num)
        (lt_min (by linarith only [hα]) (by linarith only [K.gammaA_pos]))
    change S.mShifted (j + 2) ≤ S.mShifted (j + 2 + 1)
    rw [show S.mShifted (j + 2 + 1) =
      ⌈(1 + K.tau α / 2) * (S.mShifted (j + 2) : ℝ)⌉₊ from rfl]
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
  have hradius : ∀ β ∈ H, β.radius ≤ S.r n := by
    intro β hβ
    have hpos : 0 < β.radius := (hH.1.1 β hβ).1
    have hgen : β.generation ≤ n := (hH.1.1 β hβ).2.2
    have h2 := (hH.2.2.1 β hβ).2
    have hτ : 0 < K.tau α := by
      unfold DimensionalConstants.tau
      exact lt_min (by norm_num)
        (lt_min (by linarith only [hα]) (by linarith only [K.gammaA_pos]))
    have h1' : S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num))
        (by linarith only [hτ])
    have h3 : cRad d * β.radius ≤ S.r n := by
      refine h2.trans ((mul_le_of_le_one_left ?_ h1').trans (hmono hgen))
      exact (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    have h4 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ cRad d by linarith only [hRad]) hpos.le
    linarith only [h3, h4]
  have hθ : (2.6 : ℝ) ≤ 6 * cRad d * cAttach d := by
    have h := mul_le_mul hRad hAttach zero_le_one (by linarith only [hRad])
    linarith only [h]
  set s : ℝ := 11 * S.r n with hs
  have hs0 : 0 < s := by positivity
  have hhalf := e4 S hS n H hH 0 s hs0 2.6 (by norm_num) hθ (fun β hβ _ => by
    have h := hradius β hβ
    rw [hs]
    linarith only [h, hr0])
  have hnest := (e3 S hS n H hH).2.1
  have hsub : eBall (0 : PDE.Vec d) s \ ballUnion 2.6 H ⊆ (oldObstacleSet H)ᶜ :=
    fun x hx hxo => hx.2 (hnest hxo)
  have hball : 0 < volume (eBall (0 : PDE.Vec d) s) := by
    have hopen : IsOpen (eBall (0 : PDE.Vec d) s) :=
      isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    refine hopen.measure_pos volume ⟨0, ?_⟩
    change PDE.vecEuclideanNorm ((0 : PDE.Vec d) - 0) < s
    have h0 : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 := by
      have h := PDE.vecEuclideanNorm_smul (0 : ℝ) (0 : PDE.Vec d)
      rwa [zero_smul, abs_zero, zero_mul] at h
    rw [sub_self, h0]
    exact hs0
  have hpos : 0 < volume (oldObstacleSet H)ᶜ :=
    lt_of_lt_of_le (ENNReal.half_pos hball.ne') (hhalf.trans (measure_mono hsub))
  rw [measure_congr (e5 S hS n H hH)]
  exact hpos.ne'

end IsotropicDrift.Cover

end

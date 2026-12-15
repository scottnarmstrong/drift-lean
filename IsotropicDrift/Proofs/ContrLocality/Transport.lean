/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.AffineCovariance
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
import IsotropicDrift.Foundations.CoarseGrainedPerm.Covariance
import IsotropicDrift.Foundations.CoarseGrainedPerm.EllipticOrth
import PDEFoundation.Measure.AffineVolume

/-!
# Transport of the contraction test under a change of realization

The tiles, the stop rule and the coarse-grained tile matrices move together under integer
translations and signed permutations (Section 10, "Covariance holds because the
tilings, the stop rule and `a_n^{∂V}` are covariant").
-/

public section

open Set Matrix MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The contraction test is invariant under compatible relabelings of the parent cubes and the
tiles, together with a linear change of the tile matrices which fixes `bSigma` and preserves
the quadratic-form order. -/
theorem contrTest_iff_of_transport {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {G : (Fin d → ℤ) → Realization d → Prop} {ω ω₂ : Realization d} {z z₂ : Fin d → ℤ}
    (τ κ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hκ : ∀ j, κ j ∈ contrTiles p n ↔ j ∈ contrTiles p n)
    (Φ : Mat2 d ≃ₗ[ℝ] Mat2 d)
    (hΦb : ∀ s, Φ (bSigma s) = bSigma s)
    (hΦo : ∀ X Y, LoewnerLE (Φ X) (Φ Y) ↔ LoewnerLE X Y)
    (hcube : ∀ y, cube (latticePoint y) (p.S.r (n + 1)) ⊆
        cube (latticePoint z₂) (4 * p.S.r (n + 1)) ↔
      cube (latticePoint (τ y)) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hstop : ∀ y j,
      IsStopped p run n G (latticePoint y + contrSide p n • latticePoint j) ω₂ ↔
        IsStopped p run n G
          (latticePoint (τ y) + contrSide p n • latticePoint (κ j)) ω)
    (hcg : ∀ y j (M : Mat2 d),
      let V := cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)
      let V' := cube (latticePoint (τ y) + contrSide p n • latticePoint (κ j)) (contrSide p n)
      let c := cubeCoeff p.K (holes p (run.state n ω₂).labels) (run.state n ω₂) ω₂
        (run.sigma n) V
      let c' := cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω
        (run.sigma n) V'
      (IsCGData V c ∧ IsCoarseGrainedMatrix V c (Φ M)) ↔
        (IsCGData V' c' ∧ IsCoarseGrainedMatrix V' c' M)) :
    contrTest p run n G z₂ ω₂ ↔ contrTest p run n G z ω := by
  unfold contrTest
  refine Equiv.forall_congr τ fun y => ?_
  refine imp_congr (hcube y) ?_
  let T : ((Fin d → ℤ) → Mat2 d) → ((Fin d → ℤ) → Mat2 d) := fun A' j => Φ (A' (κ j))
  have hT : Function.Surjective T := by
    intro A
    refine ⟨fun i => Φ.symm (A (κ.symm i)), funext fun j => ?_⟩
    simp only [T, Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [hT.exists]
  refine exists_congr fun A' => and_congr ?_ ?_
  · refine Equiv.forall_congr κ fun j => imp_congr (hκ j).symm ?_
    refine and_congr (imp_congr (hstop y j) ?_) (imp_congr (not_congr (hstop y j)) (hcg y j _))
    change Φ (A' (κ j)) = bSigma (run.sigma n) ↔ A' (κ j) = bSigma (run.sigma n)
    conv_lhs => rw [← hΦb (run.sigma n)]
    exact Φ.injective.eq_iff
  · have hsum : ∑ j ∈ contrTiles p n, T A' j = Φ (∑ i ∈ contrTiles p n, A' i) := by
      rw [map_sum]
      exact Finset.sum_equiv κ (fun j => (hκ j).symm) fun _ _ => rfl
    rw [hsum, ← map_smul]
    conv_lhs => rw [← hΦb (run.sigma (n + 1)), ← map_smul]
    exact hΦo _ _

/-- Translations transport the coarse-grained data of a coefficient field. -/
theorem cgData_translate {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {M : Mat2 d}
    (v : PDE.Vec d) (h : IsCGData U c ∧ IsCoarseGrainedMatrix U c M) :
    IsCGData (PDE.translateSet v U) (fun x => c (x - v)) ∧
      IsCoarseGrainedMatrix (PDE.translateSet v U) (fun x => c (x - v)) M := by
  obtain ⟨hU, hUb, μ, N, hell⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp h.1
  have himage : PDE.translateSet v U = (Homeomorph.addRight v) '' U := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, he.symm⟩, fun ⟨y, hy, he⟩ => ⟨y, hy, he.symm⟩⟩
  have ho : IsOpen (PDE.translateSet v U) := himage ▸ (Homeomorph.addRight v).isOpenMap _ hU
  have hb : Bornology.IsBounded (PDE.translateSet v U) := by
    rw [himage]
    exact (hUb.isCompact_closure.image (Homeomorph.addRight v).continuous).isBounded.subset
      (image_mono subset_closure)
  have hp := PDE.measurePreserving_subRight_restrict_translateSet v U
  have he : Foundations.EllipticOn (PDE.translateSet v U) (fun x => c (x - v)) μ N :=
    ⟨hell.aestronglyMeasurable.comp_measurePreserving hp, hell.pos,
      hp.quasiMeasurePreserving.ae hell.bound, hp.quasiMeasurePreserving.ae hell.elliptic⟩
  exact ⟨Foundations.isCGData_iff_exists_ellipticOn.mpr ⟨ho, hb, μ, N, he⟩,
    (Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr
      (((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h.2).translate v)⟩

/-- Orthogonal maps transport the coarse-grained data of a coefficient field. -/
theorem cgData_orthogonal {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {M : Mat2 d}
    {R : PDE.Mat d} (hR : Rᵀ * R = 1) (h : IsCGData U c ∧ IsCoarseGrainedMatrix U c M) :
    IsCGData ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R) ∧
      IsCoarseGrainedMatrix ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R)
        (Foundations.diagBlock Rᵀ * M * Foundations.diagBlock R) := by
  obtain ⟨hU, hUb, μ, N, hell⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp h.1
  have himage : (fun x => Rᵀ *ᵥ x) '' U =
      (Foundations.orthoEquiv R hR).toHomeomorph '' U := rfl
  have ho : IsOpen ((fun x => Rᵀ *ᵥ x) '' U) :=
    himage ▸ (Foundations.orthoEquiv R hR).toHomeomorph.isOpenMap _ hU
  have hb : Bornology.IsBounded ((fun x => Rᵀ *ᵥ x) '' U) := by
    rw [himage]
    exact (hUb.isCompact_closure.image
      (Foundations.orthoEquiv R hR).toHomeomorph.continuous).isBounded.subset
      (image_mono subset_closure)
  exact ⟨Foundations.isCGData_iff_exists_ellipticOn.mpr ⟨ho, hb, μ, N, hell.orthogonal hR⟩,
    (Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mpr
      (((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp h.2).orthogonal hR)⟩

/-- A bijection preserving cube membership preserves cube inclusion. -/
theorem cube_subset_cube_iff_of_equiv {g : PDE.Vec d ≃ PDE.Vec d}
    (hg : ∀ u v s, g u ∈ cube (g v) s ↔ u ∈ cube v s) (a b : PDE.Vec d) (s t : ℝ) :
    cube (g a) s ⊆ cube (g b) t ↔ cube a s ⊆ cube b t := by
  constructor
  · intro h u hu
    exact (hg u b t).mp (h ((hg u a s).mpr hu))
  · intro h u hu
    obtain ⟨u, rfl⟩ := g.surjective u
    exact (hg u b t).mpr (h ((hg u a s).mp hu))

/-- The failure events move with the density and the good events. -/
theorem failure_iff_of_transport {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {G : (Fin d → ℤ) → Realization d → Prop} {ω ω₂ : Realization d}
    (g : PDE.Vec d ≃ PDE.Vec d) (τ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hτ : ∀ w, latticePoint (τ w) = g (latticePoint w))
    (hg : ∀ u v s, g u ∈ cube (g v) s ↔ u ∈ cube v s)
    (hρ : ∀ u, (run.state n ω₂).fields.rho u = (run.state n ω).fields.rho (g u))
    (hG : ∀ w, G w ω₂ ↔ G (τ w) ω) (w : Fin d → ℤ) :
    failure p run n G w ω₂ ↔ failure p run n G (τ w) ω := by
  unfold failure
  refine or_congr (not_congr (hG w)) ?_
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨g x, ?_, by rwa [← hρ x]⟩
    rw [hτ]
    exact (hg _ _ _).mpr hx
  · rintro ⟨x, hx, h⟩
    obtain ⟨u, rfl⟩ := g.surjective x
    refine ⟨u, ?_, by rwa [hρ u]⟩
    rw [hτ] at hx
    exact (hg _ _ _).mp hx

/-- The stop rule moves with the failure events under a sup-norm isometry. -/
theorem isStopped_iff_of_transport {p : ConstructionParams d} {run : Run d} {n : ℕ}
    {G : (Fin d → ℤ) → Realization d → Prop} {ω ω₂ : Realization d}
    (g : PDE.Vec d ≃ PDE.Vec d) (τ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (hτ : ∀ w, latticePoint (τ w) = g (latticePoint w))
    (hg : ∀ u v s, g u ∈ cube (g v) s ↔ u ∈ cube v s)
    (hdist : ∀ u v, dist (g u) (g v) = dist u v)
    (hF : ∀ w, failure p run n G w ω₂ ↔ failure p run n G (τ w) ω) (x : PDE.Vec d) :
    IsStopped p run n G x ω₂ ↔ IsStopped p run n G (g x) ω := by
  unfold IsStopped
  have hd (w w' : Fin d → ℤ) : dist (latticePoint (τ w)) (latticePoint (τ w')) =
      dist (latticePoint w) (latticePoint w') := by
    rw [hτ, hτ, hdist]
  have hm (w : Fin d → ℤ) : latticePoint (τ w) ∈ cube (g x) (2 * contrSide p n) ↔
      latticePoint w ∈ cube x (2 * contrSide p n) := by
    rw [hτ]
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

end IsotropicDrift.Construction

end

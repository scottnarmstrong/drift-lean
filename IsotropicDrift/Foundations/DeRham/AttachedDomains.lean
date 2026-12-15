/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.AttachmentSplit
public import IsotropicDrift.Foundations.DeRham.PotentialAssembly
import Mathlib.Analysis.Convex.PathConnected

/-!
# Supported de Rham inversion on the assigned outer unions

Section 4 of an earlier version builds an outer component by attaching balls, with the
nonempty lenses at each new ball containing a common open ball.
The overlap correction takes place in the overlap itself. The
support of the datum is allowed to be the fixed compact union of the
closures of all assigned inner components.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- A round ball and its successive attachments through overlaps
that are nonempty and preconnected. -/
inductive BallAttachmentDomain {d : ℕ} : Set (Vec d) → Prop
  | ball (c : Vec d) {R : ℝ} (hR : 0 < R) :
    BallAttachmentDomain (euclideanBall c R)
  | attach {A : Set (Vec d)} (hA : BallAttachmentDomain A)
      (c : Vec d) {R : ℝ} (hR : 0 < R)
      (hAB : IsPreconnected (A ∩ euclideanBall c R))
      (hABn : (A ∩ euclideanBall c R).Nonempty) :
    BallAttachmentDomain (A ∪ euclideanBall c R)

/-- An iterated ball attachment is open. -/
theorem BallAttachmentDomain.isOpen {d : ℕ} {U : Set (Vec d)} (hU : BallAttachmentDomain U) :
    IsOpen U := by
  induction hU with
  | ball c hR => exact isOpen_euclideanBall _ _
  | attach hA c hR hAB hABn ih => exact ih.union (isOpen_euclideanBall _ _)

/-- Convex patches whose nonempty lenses with the new ball have
a common point give an attachment of the required kind. -/
theorem BallAttachmentDomain.attach_of_common_lenses {d : ℕ} {ι : Type*}
    {A : ι → Set (Vec d)} (hA : BallAttachmentDomain (⋃ i, A i)) (hcv : ∀ i, Convex ℝ (A i))
    {c : Vec d} {R : ℝ} (hR : 0 < R) {y : Vec d}
    (hy : y ∈ (⋃ i, A i) ∩ euclideanBall c R)
    (hcore : ∀ i, (A i ∩ euclideanBall c R).Nonempty → y ∈ A i ∩ euclideanBall c R) :
    BallAttachmentDomain ((⋃ i, A i) ∪ euclideanBall c R) := by
  refine .attach hA c hR ?_ ⟨y, hy⟩
  let I := {i : ι // (A i ∩ euclideanBall c R).Nonempty}
  let V (i : I) := A i ∩ euclideanBall c R
  have he : (⋃ i, A i) ∩ euclideanBall c R = ⋃ i : I, V i := by
    ext z
    constructor
    · rintro ⟨hzA, hzB⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hzA
      exact mem_iUnion.mpr ⟨⟨i, z, hi, hzB⟩, hi, hzB⟩
    · intro hz
      obtain ⟨i, hzA, hzB⟩ := mem_iUnion.mp hz
      exact ⟨mem_iUnion.mpr ⟨i, hzA⟩, hzB⟩
  rw [he]
  exact isPreconnected_iUnion ⟨y, mem_iInter.mpr fun i => hcore i i.property⟩
    (fun i => ((hcv i).inter (convex_euclideanBall c R)).isPreconnected)

/-- Supported de Rham inversion for the fixed compact inner support of
an assigned outer union of balls. The constant is chosen for the cover,
compact set and exponent before the datum is given. -/
theorem exists_supported_sobolev_skew_of_ballAttachments {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Vec d)} (hU : BallAttachmentDomain U) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {J : Vec d → Vec d}, Measurable J →
      tsupport J ⊆ K → is_solenoidal J →
      MemLp (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume →
      ∃ H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
        has_column_divergence (sobolevMatrix H) J ∧
        HasCompactSupport (sobolevMatrix H) ∧ tsupport (sobolevMatrix H) ⊆ U ∧
        (∀ x i j, sobolevMatrix H x j i = -sobolevMatrix H x i j) ∧
        matrixCoordinateSobolevNorm H ≤ C * eLpNorm (fun x => vecEuclideanNorm (J x)) (ENNReal.ofReal p) volume := by
  have hp₁ : 1 ≤ p := by linarith
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁⟩
  induction hU generalizing K with
  | ball c hR =>
    obtain ⟨θ, C, hC, _, _, _, _, h⟩ := exists_supported_ball_skewHomotopy_sobolev_bound hd (c := c) hR hp
    refine ⟨C, hC, ?_⟩
    intro J hJm hJK hJdiv hJp
    have hJc : HasCompactSupport J := hK.of_isClosed_subset isClosed_closure hJK
    obtain ⟨hdiv, hc, hs, hskew, H, hH, hbound⟩ := h hJm hJc (hJK.trans hKU) hJdiv hJp
    have he : sobolevMatrix H = skewHomotopy θ J :=
      funext fun x => Matrix.ext fun i j => hH i j x
    exact ⟨H, by rw [he]; exact hdiv, by rw [he]; exact hc,
      by rw [he]; exact hs, by rw [he]; exact hskew, hbound⟩
  | @attach A hA c R hR hAB hABn ih =>
    obtain ⟨K₁, K₂, hK₁, hK₂, hK₁A, hK₂B, P, Q, hP, hQ, hsplit⟩ :=
      exists_solenoidal_attachment_split hd hA.isOpen (isOpen_euclideanBall c R)
        hAB hABn hK hKU hp₁
    obtain ⟨C₁, hC₁, hleft⟩ := ih hK₁ hK₁A
    obtain ⟨θ, C₂, hC₂, _, _, _, _, hright⟩ :=
      exists_supported_ball_skewHomotopy_sobolev_bound hd (c := c) hR hp
    let C := C₁ * P + C₂ * Q
    refine ⟨C, ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC₁ hP, ENNReal.mul_lt_top hC₂ hQ⟩, ?_⟩
    intro J hJm hJK hJdiv hJp
    obtain ⟨J₁, J₂, hJsum, hJ₁m, hJ₂m, hJ₁K, hJ₂K, hJ₁div, hJ₂div, hJ₁p, hJ₂p, hJ₁b, hJ₂b⟩ :=
      hsplit hJm hJK hJdiv hJp
    have hJ₁c : HasCompactSupport J₁ := hK₁.of_isClosed_subset isClosed_closure hJ₁K
    have hJ₂c : HasCompactSupport J₂ := hK₂.of_isClosed_subset isClosed_closure hJ₂K
    obtain ⟨H, hHdiv, hHc, hHs, hHskew, hHb⟩ := hleft hJ₁m hJ₁K hJ₁div hJ₁p
    obtain ⟨hGdiv, hGc, hGs, hGskew, G, hG, hGb⟩ :=
      hright hJ₂m hJ₂c (hJ₂K.trans hK₂B) hJ₂div hJ₂p
    have he : sobolevMatrix G = skewHomotopy θ J₂ := funext fun x => Matrix.ext fun i j => hG i j x
    let W := fun i j => H i j + G i j
    have hW : sobolevMatrix W = fun x => sobolevMatrix H x + sobolevMatrix G x := rfl
    have hWs : tsupport (sobolevMatrix W) ⊆ tsupport (sobolevMatrix H) ∪ tsupport (sobolevMatrix G) := by
      rw [hW]
      exact tsupport_add_subset_closed isClosed_closure isClosed_closure subset_rfl subset_rfl
    have hGc' : HasCompactSupport (sobolevMatrix G) := by rwa [he]
    have hGs' : tsupport (sobolevMatrix G) ⊆ euclideanBall c R := by rwa [he]
    have hWc : HasCompactSupport (sobolevMatrix W) :=
      (hHc.isCompact.union hGc'.isCompact).of_isClosed_subset isClosed_closure hWs
    have hGdiv' : has_column_divergence (sobolevMatrix G) J₂ := by rwa [he]
    have hD := has_column_divergence_sobolevMatrix_add hHdiv hGdiv'
      (fun j => (integrable_coordinate_of_memLp_compact hp₁ hJ₁m hJ₁c hJ₁p j).locallyIntegrable)
      (fun j => (integrable_coordinate_of_memLp_compact hp₁ hJ₂m hJ₂c hJ₂p j).locallyIntegrable)
    have hD' : has_column_divergence (sobolevMatrix W) J := by
      rw [funext hJsum] at hD
      exact hD
    have hSkew (x : Vec d) (i j : Fin d) : sobolevMatrix W x j i = -sobolevMatrix W x i j := by
      change sobolevMatrix H x j i + sobolevMatrix G x j i =
        -(sobolevMatrix H x i j + sobolevMatrix G x i j)
      rw [hHskew x i j, he, hGskew x i j, neg_add]
    refine ⟨W, hD', hWc, hWs.trans (union_subset_union hHs hGs'), hSkew, ?_⟩
    refine (matrixCoordinateSobolevNorm_add_le H G).trans ?_
    calc
      _ ≤ C₁ * (P * eLpNorm (fun x => vecEuclideanNorm (J x)) q volume) +
          C₂ * (Q * eLpNorm (fun x => vecEuclideanNorm (J x)) q volume) :=
        add_le_add (hHb.trans (mul_le_mul_right hJ₁b C₁)) (hGb.trans (mul_le_mul_right hJ₂b C₂))
      _ = _ := by dsimp only [C, q]; rw [add_mul, mul_assoc, mul_assoc]

end IsotropicDrift.Foundations.DeRham

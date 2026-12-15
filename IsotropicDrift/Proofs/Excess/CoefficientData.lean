/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Enlargement.Contacts
import PDEFoundation.Ambient.EllipticNormalization

/-! # Qualitative coercivity of the cube coefficients in Section 12 -/

public section

open MeasureTheory Set PDE Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem isOpen_ballsUnion' (B : Set (LBall d)) : IsOpen (ballsUnion B) :=
  isOpen_iUnion fun b => isOpen_iUnion fun _ => enlargement_isOpen_eBall b.center b.radius

private theorem isOpen_hole_carrier {p : ConstructionParams d} {H : Set (Label d)}
    {D : Hole d} (hD : D ∈ holes p H) : IsOpen D.carrier := by
  obtain ⟨⟨x, _, he⟩, _⟩ := hD
  rw [← he]
  exact (isOpen_ballsUnion' _).connectedComponentIn

/-- Pending material is open, since the base balls and the incident holes are open. -/
theorem isOpen_pendingMaterial (p : ConstructionParams d) (H : Set (Label d))
    (P : Set (PendingEntry d)) : IsOpen (pendingMaterial (holes p H) P) := by
  apply isOpen_iUnion
  intro e
  apply isOpen_iUnion
  intro _
  apply (enlargement_isOpen_eBall _ _).union
  exact isOpen_iUnion fun D => isOpen_iUnion fun hD => isOpen_iUnion fun _ =>
    isOpen_hole_carrier hD

private theorem symmPart_gaugedCoeff_eq {a h : Mat d} {ρ : ℝ} (hh : hᵀ = -h) :
    symmPart (ρ • a - h) = ρ • symmPart a := by
  ext i j
  have hij := congr_fun (congr_fun hh i) j
  change h j i = -h i j at hij
  simp only [symmPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij]
  ring

private theorem gauge_field_bounds (a h : Mat d) {ρ μ R H Lam : ℝ}
    (hμ : 0 ≤ μ) (hr : μ ≤ ρ) (hrR : ρ ≤ R) (hh : hᵀ = -h) (hH : MatOpNormLE h H)
    (ha : IsEllipticMatrix 1 Lam a) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul (ρ • a - h) ξ) ≤ (R * Lam + H) * vecEuclideanNorm ξ ∧
      μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (ρ • a - h)) ξ) := by
  have hr0 := hμ.trans hr
  constructor
  · have hsplit : matVecMul (ρ • a - h) ξ = ρ • matVecMul a ξ + -matVecMul h ξ := by
      change (ρ • a - h) *ᵥ ξ = _
      rw [sub_mulVec, smul_mulVec, sub_eq_add_neg]
      rfl
    rw [hsplit]
    calc
      _ ≤ vecEuclideanNorm (ρ • matVecMul a ξ) + vecEuclideanNorm (-matVecMul h ξ) :=
        vecEuclideanNorm_add_le _ _
      _ ≤ (R * Lam + H) * vecEuclideanNorm ξ := by
        rw [vecEuclideanNorm_smul, abs_of_nonneg hr0, vecEuclideanNorm_neg, add_mul, mul_assoc]
        exact add_le_add
          (mul_le_mul hrR (vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix ha ξ)
            (vecEuclideanNorm_nonneg _) (hr0.trans hrR)) (hH ξ)
  · rw [symmPart_gaugedCoeff_eq hh]
    change μ * vecNormSq ξ ≤ ξ ⬝ᵥ ((ρ • symmPart a) *ᵥ ξ)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hr (vecNormSq_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ hr0
    rw [show (ξ ⬝ᵥ (symmPart a *ᵥ ξ)) = vecDot ξ (matVecMul (symmPart a) ξ) from rfl,
      vecDot_symmPart_matVecMul]
    simpa only [one_mul] using ha.2.2.1 ξ

private theorem cube_bounded (y : Vec d) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (cube y R) := by
  rw [PoincareForms.cube_eq_metric_ball y hR]
  exact Metric.isBounded_ball

open scoped Classical in
private theorem ellipticOn_const_piecewise {Q F : Set (Vec d)} (hF : MeasurableSet F)
    {c : Vec d → Mat d} {μ M σ : ℝ} (h : EllipticOn Q c μ M) (hσ : 0 < σ) :
    EllipticOn Q (F.piecewise (fun _ => σ • (1 : Mat d)) c) (min σ μ) (max σ M) := by
  classical
  refine ⟨aestronglyMeasurable_const.piecewise hF h.aestronglyMeasurable.restrict, lt_min hσ h.pos, ?_, ?_⟩
  · filter_upwards [h.bound] with x hx
    intro ξ
    by_cases hmem : x ∈ F
    · rw [piecewise_eq_of_mem _ _ _ hmem]
      change vecEuclideanNorm ((σ • (1 : Mat d)) *ᵥ ξ) ≤ _
      rw [smul_mulVec, one_mulVec, vecEuclideanNorm_smul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)
    · rw [piecewise_eq_of_notMem _ _ _ hmem]
      exact (hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecEuclideanNorm_nonneg _))
  · filter_upwards [h.elliptic] with x hx
    intro ξ
    by_cases hmem : x ∈ F
    · rw [piecewise_eq_of_mem _ _ _ hmem, vecDot_symmPart_matVecMul]
      change _ ≤ ξ ⬝ᵥ ((σ • (1 : Mat d)) *ᵥ ξ)
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecNormSq_nonneg _)
    · rw [piecewise_eq_of_notMem _ _ _ hmem]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (vecNormSq_nonneg _)).trans (hx ξ)

private theorem exists_uniform_bounds (st : State d) {T : Set (Vec d)} (hT : IsCompact T)
    (hρ : Continuous st.fields.rho) (hh : Continuous st.fields.h)
    (hpos : ∀ x, 0 < st.fields.rho x) :
    ∃ μ A H : ℝ, 0 < μ ∧ ∀ x ∈ T, μ ≤ st.fields.rho x ∧ st.fields.rho x ≤ A ∧
      MatOpNormLE (st.fields.h x) H := by
  obtain ⟨μ, hμ, hμle⟩ := hT.exists_forall_le' hρ.continuousOn (fun x _ => hpos x)
  let N (x : Vec d) := ∑ i : Fin d, ∑ j : Fin d, |st.fields.h x i j|
  have hN : Continuous N := by unfold N; fun_prop
  obtain ⟨B, hB⟩ := (hT.image_of_continuousOn hN.continuousOn).bddAbove
  obtain ⟨A, hA⟩ := (hT.image_of_continuousOn hρ.continuousOn).bddAbove
  refine ⟨μ, A, d * B, hμ, fun x hx => ⟨hμle x hx, hA ⟨x, hx, rfl⟩, ?_⟩⟩
  have H (i j : Fin d) : |st.fields.h x i j| ≤ B :=
    (Finset.single_le_sum (f := fun k : Fin d => |st.fields.h x i k|)
      (fun k _ => abs_nonneg (st.fields.h x i k)) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun l : Fin d => ∑ k : Fin d, |st.fields.h x l k|)
        (fun l _ => Finset.sum_nonneg fun k _ => abs_nonneg (st.fields.h x l k))
        (Finset.mem_univ i)).trans (hB ⟨x, hx, rfl⟩))
  simpa only [matOpNormLE_iff, Fintype.card_fin] using opNormLE_of_abs_apply_le H

private theorem exists_ellipticOn_coeff {ω : Realization d} {Lam : ℝ}
    (hω : InRealizationSpace Lam ω) (hLam : 1 ≤ Lam)
    (st : State d) (hρ : Continuous st.fields.rho) (hh : Continuous st.fields.h)
    (hpos : ∀ x, 0 < st.fields.rho x) (hskew : ∀ᵐ x ∂volume, (st.fields.h x)ᵀ = -st.fields.h x)
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q) :
    ∃ μ M : ℝ, EllipticOn Q (st.coeff ω) μ M := by
  have hT : IsCompact (closure Q) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hQb.closure
  obtain ⟨μ, A, H, hμ, hdata⟩ := exists_uniform_bounds st hT hρ hh hpos
  have hae : ∀ᵐ x ∂volume.restrict Q, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.coeff ω x) ξ) ≤ (A * Lam + H) * vecEuclideanNorm ξ ∧
        μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (st.coeff ω x)) ξ) := by
    filter_upwards [ae_restrict_mem hQ, ae_restrict_of_ae hω.2.1, ae_restrict_of_ae hskew]
      with x hx ha hks
    obtain ⟨hmin, hmax, hH⟩ := hdata x (subset_closure hx)
    have hax : IsEllipticMatrix 1 Lam (ω.a x) :=
      ⟨one_pos, hLam, fun ξ => by simpa only [one_mul] using (ha ξ).1, fun ξ => (ha ξ).2⟩
    exact fun ξ => gauge_field_bounds _ _ hμ.le hmin hmax hks hH hax ξ
  have toCoord : Continuous (fun A : Mat d => fun i j : Fin d => A i j) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  have ofCoord : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  have hmeas : AEStronglyMeasurable (st.coeff ω) (volume.restrict Q) := by
    have ha := toCoord.comp_aestronglyMeasurable (hω.1.restrict (s := Q))
    have hh' := (toCoord.comp hh).aestronglyMeasurable (μ := volume.restrict Q)
    have h := (hρ.aestronglyMeasurable.smul ha).sub hh'
    exact ofCoord.comp_aestronglyMeasurable h
  exact ⟨μ, A * Lam + H, hmeas, hμ, hae.mono (fun x h ξ => (h ξ).1),
    hae.mono (fun x h ξ => (h ξ).2)⟩

private theorem face_material_open (K : DimensionalConstants d) (H : Set (Label d))
    {Q : Set (Vec d)} (hQ : IsOpen Q) :
    IsOpen (⋃ β ∈ H,
      ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))) := by
  refine isOpen_iUnion fun β => isOpen_iUnion fun _ => isOpen_iUnion fun _ => ?_
  exact hQ.inter (enlargement_isOpen_eBall _ _)

/-- Section 12. A positive continuous density and a continuous a.e. skew field give
a bounded and qualitatively coercive face coefficient on a bounded cube. -/
theorem excess_isCGData_cubeCoeff (p : ConstructionParams d) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hLam : 1 ≤ p.Lam)
    (st : State d) (hρ : Continuous st.fields.rho) (hh : Continuous st.fields.h)
    (hpos : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ᵐ x ∂volume, (st.fields.h x)ᵀ = -st.fields.h x)
    (y : Vec d) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    IsCGData (cube y R) (cubeCoeff p.K (holes p st.labels) st ω σ (cube y R)) := by
  classical
  let Q := cube y R
  let Pm := pendingMaterial (holes p st.labels) st.pending
  let F := ⋃ β ∈ st.labels,
    ⋃ (_ : (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty),
      Q ∩ eBall β.center (4 * (cRad d * β.radius))
  have hQo : IsOpen Q := PoincareForms.isOpen_cube y R
  have hQb : Bornology.IsBounded Q := cube_bounded y hR
  have hF : MeasurableSet F := (face_material_open p.K st.labels hQo).measurableSet
  have hPm : MeasurableSet Pm := (isOpen_pendingMaterial p st.labels st.pending).measurableSet
  obtain ⟨μ, M, hell⟩ := exists_ellipticOn_coeff hω hLam st hρ hh hpos hskew hQo.measurableSet hQb
  have hpart := ellipticOn_const_piecewise hPm hell hσ
  have hall := ellipticOn_const_piecewise hF hpart hσ
  have heq : cubeCoeff p.K (holes p st.labels) st ω σ Q =
      F.piecewise (fun _ => σ • (1 : Mat d)) (Pm.piecewise (fun _ => σ • (1 : Mat d)) (st.coeff ω)) := rfl
  change IsCGData Q _
  rw [heq]
  exact isCGData_iff_exists_ellipticOn.mpr ⟨hQo, hQb, _, _, hall⟩

end IsotropicDrift.Construction

end

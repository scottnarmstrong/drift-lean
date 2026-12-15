/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Density
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.Clearing.CrescentFrame
import IsotropicDrift.Foundations.Clearing.FixedChartRows
import IsotropicDrift.Foundations.GeomGram.Basic
import IsotropicDrift.Foundations.Neumann.CrescentTemplate
import IsotropicDrift.Foundations.Neumann.TransverseDensity
import IsotropicDrift.Foundations.Poincare.ParentWalls
import IsotropicDrift.Foundations.Scaling.Affine
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth-test density from the physical crescent geometry -/

public section

open PDE Filter Set IsotropicDrift.Foundations
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

open IsotropicDrift.Foundations.Neumann in
private theorem eventually_inward_unit_crescent (I : Finset (Fin d)) :
    ∀ᶠ a : (Vec d →L[ℝ] Vec d) × Vec d in 𝓝 (ContinuousLinearMap.id ℝ (Vec d), 0),
      Extension.HasLocalInwardDirections (unitCrescent I a.1 a.2) := by
  have hL : IsCompact (euclideanClosedBall (0 : Vec d) 2) :=
    isCompact_euclideanClosedBall _ (by norm_num)
  have hnear := eventually_transverse_faces (a₀ := (ContinuousLinearMap.id ℝ (Vec d), (0 : Vec d)))
    hL (continuous_crescentWall I) (continuous_fderiv_crescentWall I)
    (fun x _ _ => reference_crescent_transverse I x)
  filter_upwards [hnear] with a ha
  have hc := contDiff_crescentWall I a
  have hd (x : Vec d) (hx : x ∈ closure (unitCrescent I a.1 a.2)) :
      ∃ e : Vec d, ∀ i, crescentWall I a i x = 0 →
        0 < fderiv ℝ (crescentWall I a i) x e := by
    have hx' (i : Bool ⊕ Fin d) : 0 ≤ crescentWall I a i x :=
      closure_minimal (fun _ hy => (hy i).le)
        (isClosed_le continuous_const (hc i).continuous) hx
    exact ha x (mem_closedBall_of_crescentWall_nonneg hx') hx'
  intro x hx
  obtain ⟨O, hO, hxO, e, r, hr, hmove⟩ :=
    local_inward_translation_of_transverse_faces hc hd x (frontier_subset_closure hx)
  exact ⟨O, e, r, hO, hxO, hr, hmove⟩

private theorem inward_preimage_of_affine_homeomorph (e : Vec d ≃ₜ Vec d)
    (L : Vec d ≃L[ℝ] Vec d) (hL : ∀ x δ : Vec d, e (x + δ) = e x + L δ)
    {U : Set (Vec d)} (hU : Extension.HasLocalInwardDirections U) :
    Extension.HasLocalInwardDirections (e ⁻¹' U) := by
  intro x hx
  have hxf : e x ∈ frontier U := by
    rw [← mem_preimage, e.preimage_frontier]
    exact hx
  obtain ⟨O, v, r, hO, hvO, hr, hmove⟩ := hU _ hxf
  refine ⟨e ⁻¹' O, L.symm v, r, hO.preimage e.continuous, hvO, hr, ?_⟩
  rintro y ⟨hy, hyO⟩ t ht htr
  have hyU : e y ∈ closure U := by
    rw [← mem_preimage, e.preimage_closure]
    exact hy
  change e (y + t • L.symm v) ∈ U
  rw [hL, map_smul, L.apply_symm_apply]
  exact hmove (e y) ⟨hyU, hyO⟩ t ht htr

open IsotropicDrift.Foundations.Poincare in
private theorem physicalCrescent_eq_unitCrescent (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d)) :
    physicalCrescent T β I 2 = Neumann.unitCrescent I T.toContinuousLinearMap β := by
  ext x
  rw [Neumann.mem_unitCrescent,
    Neumann.roundAnnulus_eq_ball_sdiff_closedBall _ (by norm_num) (by norm_num)]
  simp only [physicalCrescent, IsotropicDrift.Foundations.roundAnnulus, mem_inter_iff,
    mem_ofPred_eq, mul_comm (vecNormSq x)]
  rfl

open IsotropicDrift.Foundations.Poincare in
private theorem inward_scaled_crescent {b : ℝ} (hb : 0 < b)
    (p : Vec d) (T : CoordEquiv d) (β : Vec d) (I : Finset (Fin d))
    (h : Extension.HasLocalInwardDirections (Neumann.unitCrescent I T.toContinuousLinearMap β)) :
    Extension.HasLocalInwardDirections (scaledPhysicalCrescent p b T β I 2) := by
  let L : Vec d ≃L[ℝ] Vec d := (LinearEquiv.smulOfNeZero ℝ (Vec d) b⁻¹ (inv_ne_zero hb.ne')).toContinuousLinearEquiv
  let e : Vec d ≃ₜ Vec d := (Homeomorph.addRight (-p)).trans L.toHomeomorph
  have he (x : Vec d) : e x = b⁻¹ • (x - p) := by
    rfl
  have hL (x δ : Vec d) : e (x + δ) = e x + L δ := by
    rw [he, he]
    change b⁻¹ • (x + δ - p) = b⁻¹ • (x - p) + b⁻¹ • δ
    rw [show x + δ - p = (x - p) + δ by abel, smul_add]
  have hU :
      scaledPhysicalCrescent p b T β I 2 = e ⁻¹' Neumann.unitCrescent I T.toContinuousLinearMap β := by
    rw [scaledPhysicalCrescent, physicalCrescent_eq_unitCrescent]
    ext x
    change x ∈ Scaling.affineDomain p b _ ↔ _
    rw [Scaling.mem_affineDomain_iff hb.ne', mem_preimage, he]
  exact hU ▸ inward_preimage_of_affine_homeomorph e L hL h

open IsotropicDrift.Foundations.Poincare IsotropicDrift.Foundations.Clearing in
/-- Uniform smallness of the parent ratios and angles ensures local inward
translations for the crescent with those physical parent balls. -/
theorem exists_clearing_crescent_inward (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (p : Vec d) (b g : ℝ), 0 < b → 0 ≤ g → g ≤ γ →
      ∀ (I : Finset (Fin d)) (c : Fin d → Vec d) (r : Fin d → ℝ),
      (∀ i ∈ I, 0 < r i ∧ b ≤ g * r i ∧ vecEuclideanNorm (p - c i) = r i) →
      (Pairwise fun i j : I =>
        |vecDot ((r i.val)⁻¹ • (p - c i.val)) ((r j.val)⁻¹ • (p - c j.val))| ≤ Real.sqrt g) →
      Extension.HasLocalInwardDirections
        (euclideanBall p (2 * b) \ (euclideanClosedBall p b ∪ ⋃ i : I, euclideanClosedBall (c i) (r i))) := by
  let K := (Vec d →L[ℝ] Vec d) × Vec d
  let a₀ : K := (ContinuousLinearMap.id ℝ (Vec d), 0)
  let V : Set K := {a | ∀ I : Finset (Fin d), Extension.HasLocalInwardDirections (Neumann.unitCrescent I a.1 a.2)}
  have hV : V ∈ 𝓝 a₀ := eventually_all.mpr (eventually_inward_unit_crescent (d := d))
  obtain ⟨ε, hε, hFrame⟩ := exists_fixed_chart_of_small_gram hV
  let γ := min (ε ^ 2) (ε / ((d : ℝ) + 1))
  refine ⟨γ, lt_min (pow_pos hε _) (div_pos hε (by positivity)), ?_⟩
  intro p b g hb hg hgγ I c r hp hang
  let v (i : I) := (r i.val)⁻¹ • (p - c i.val)
  let β (i : Fin d) := if i ∈ I then b / (2 * r i) else 0
  have hunit (i : I) : vecEuclideanNorm (v i) = 1 := by
    obtain ⟨hr, _, hi⟩ := hp i.val i.property
    dsimp only [v]
    rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr), hi, inv_mul_cancel₀ hr.ne']
  have hpair : Pairwise fun i j : I => |vecDot (v i) (v j)| ≤ ε := by
    intro i j hij
    exact (hang hij).trans ((Real.sqrt_le_sqrt (hgγ.trans (min_le_left _ _))).trans_eq (Real.sqrt_sq hε.le))
  have hβ (i : Fin d) : |β i| ≤ g := by
    by_cases hi : i ∈ I
    · obtain ⟨hr, hratio, _⟩ := hp i hi
      rw [show β i = b / (2 * r i) from ite_eq_left hi, abs_of_pos (by positivity)]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hratio, mul_nonneg hg hr.le]
    · simpa only [β, ite_eq_right hi, abs_zero] using hg
  have hβ' : vecEuclideanNorm β ≤ ε := by
    calc
      _ ≤ ∑ i, |β i| := vecEuclideanNorm_le_sum_abs β
      _ ≤ ∑ _i : Fin d, g := Finset.sum_le_sum fun i _ => hβ i
      _ = g * (d : ℝ) := by simp [mul_comm]
      _ ≤ g * ((d : ℝ) + 1) := by linarith only [hg]
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp (hgγ.trans (min_le_right _ _))
  obtain ⟨e, T, he, hnear, hrow, _, _, _, _⟩ := hFrame I v β hunit hpair hβ'
  have hscaled := inward_scaled_crescent hb (e p) (e.symm.trans T) β I (hnear I)
  have hrot := image_scaledPhysicalCrescent_of_euclideanNorm e T he β p b 2 I
  have htrans :
      Extension.HasLocalInwardDirections (scaledPhysicalCrescent p b T β I 2) := by
    rw [← e.injective.preimage_image (scaledPhysicalCrescent p b T β I 2), hrot]
    exact inward_preimage_of_affine_homeomorph e.toHomeomorph e (fun x δ => e.map_add x δ) hscaled
  have hW : scaledPhysicalCrescent p b T β I 2 =
      euclideanBall p (2 * b) \ (euclideanClosedBall p b ∪ ⋃ i : I, euclideanClosedBall (c i) (r i)) := by
    rw [scaledPhysicalCrescent_eq_roundAnnulus_sdiff_parentBalls T β I p hb c r
      (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2.2)
      (fun i hi y => hrow ⟨i, hi⟩ y) (fun i hi => ite_eq_left hi),
      IsotropicDrift.Foundations.roundAnnulus, mul_comm b, sdiff_sdiff]
  exact hW ▸ htrans

end IsotropicDrift.Construction

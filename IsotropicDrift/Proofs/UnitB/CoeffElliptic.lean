/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The coefficient `a'_t` on a repair ball: ellipticity inputs of `l.unit` (Section 13)

Hypotheses (A1) and (A2) of the unit-trace theorem for `a := c.aNew n`.

* `aNew_local_elliptic`: on a bounded set `W`, `a'_t = ρ' a - h'` is measurable, bounded and
  coercive with a positive constant, from the continuity of `ρ', h'`, the positivity of `ρ'`, the
  skewness of `h'` and the ellipticity of `ω.a` (Section 13, "bounded and uniformly elliptic on
  `W̄`").
* `aNew_elliptic_off`: off `B_{1.60}[ℋ_n]`, `|a' - Id| ≤ 2 c_eff` gives `s_a' ≥ ½ Id` and `|a'| ≤ 2`
  (Section 13).
-/

public section

open MeasureTheory Set Filter
open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `ρ'_t > 0` from `χ = ρ'_t / ρ_n > 0` and `ρ_n > 0`. -/
theorem upd_rho_pos (c : RepairCtx d) (n : ℕ) (hρn : ∀ x, 0 < (c.st n).fields.rho x)
    (hχ : ∀ x, 0 < (c.upd n).rho x / (c.st n).fields.rho x) (x : Vec d) :
    0 < (c.upd n).rho x :=
  (div_pos_iff_of_pos_right (hρn x)).mp (hχ x)

/-- **(A1)**: positive local ellipticity of `a'_t` on a bounded set. -/
theorem aNew_local_elliptic (c : RepairCtx d) (n : ℕ) {W : Set (Vec d)}
    (hWm : MeasurableSet W) (hW : Bornology.IsBounded W) (hΛ : 1 ≤ c.p.Lam) (hω : InRealizationSpace c.p.Lam c.ω)
    (hρc : Continuous (c.upd n).rho) (hhc : Continuous (c.upd n).h)
    (hρpos : ∀ x, 0 < (c.upd n).rho x) (hskew : ∀ x, IsSkew ((c.upd n).h x)) :
    ∃ κ M : ℝ, 0 < κ ∧ AEStronglyMeasurable (c.aNew n) (volumeOn W) ∧
      (∀ᵐ x ∂volumeOn W, ∀ ξ, vecEuclideanNorm (matVecMul (c.aNew n x) ξ) ≤
        M * vecEuclideanNorm ξ) ∧
      (∀ᵐ x ∂volumeOn W, ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c.aNew n x) ξ)) := by
  have hK : IsCompact (closure W) := hW.isCompact_closure
  have hμ : volumeOn W ≤ (volume : Measure (Vec d)) := Measure.restrict_le_self
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  obtain ⟨κ, hκ, hκρ⟩ := hK.exists_forall_le' hρc.continuousOn (a := 0)
    (fun x _ => hρpos x)
  obtain ⟨Mρ, hMρ⟩ := hK.exists_bound_of_continuousOn hρc.continuousOn
  obtain ⟨B, -, hB⟩ := exists_opNormLe_of_continuous hK hhc
  have hell : ∀ᵐ x ∂volumeOn W, IsEllipticMatrix 1 c.p.Lam (c.ω.a x) := by
    filter_upwards [ae_mono hμ hω.2.1] with x hx
    exact ⟨one_pos, hΛ, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
  refine ⟨κ, |Mρ| * c.p.Lam + B, hκ, ?_, ?_, ?_⟩
  · exact (hρc.aestronglyMeasurable.smul (hω.1.mono_measure hμ)).sub
      hhc.measurable.aestronglyMeasurable
  · filter_upwards [hell, ae_restrict_mem hWm] with x hx hxW
    have h := gauged_opNormLe (hρpos x) hx (hB x (subset_closure hxW))
    refine fun ξ => (h ξ).trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg ξ))
    have := hMρ x (subset_closure hxW)
    rw [Real.norm_eq_abs] at this
    have h2 : (c.upd n).rho x ≤ |Mρ| := (le_abs_self _).trans (this.trans (le_abs_self _))
    have hL : 0 ≤ c.p.Lam := zero_le_one.trans hΛ
    exact add_le_add_left (mul_le_mul_of_nonneg_right h2 hL) _
  · filter_upwards [hell, ae_restrict_mem hWm] with x hx hxW ξ
    have hx' : vecNormSq ξ ≤ vecDot ξ (matVecMul (c.ω.a x) ξ) := by
      simpa only [one_mul] using hx.coercive ξ
    refine le_trans ?_ (gauged_coercive (hρpos x) hx' (hskew x) (ξ := ξ))
    exact mul_le_mul_of_nonneg_right (hκρ x (subset_closure hxW)) (vecNormSq_nonneg ξ)

/-- A matrix within `2 c_eff ≤ 1/8` of the identity has symmetric part at least `1/2` and norm at
most `2`. -/
theorem sharp_of_opNormLe_sub_one {A : Mat d} {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hA : OpNormLe (A - 1) δ) (ξ : Vec d) :
    (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul A ξ) ∧
      vecEuclideanNorm (matVecMul A ξ) ≤ 2 * vecEuclideanNorm ξ := by
  have hP : IsMatrixPerturbationLE δ A (1 : Mat d) := hA
  refine ⟨?_, ?_⟩
  · have h := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hP ξ
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) (vecNormSq_nonneg ξ)
  · have h := vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hP ξ
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (vecEuclideanNorm_nonneg ξ))

/-- **(A2)**: off `B_{1.60}[ℋ_n]` the coefficient `a'_t` has symmetric part at least `1/2` and norm
at most `2`. The hypothesis `hW4` is `𝒲_4 ⊆ B_{1.51}[ℋ_n] ⊆ B_{1.60}[ℋ_n]` (p.enlargement(c));
`hoff` is the last clause of `p.update(a)`. -/
theorem aNew_elliptic_off (c : RepairCtx d) (n : ℕ) (W : Set (Vec d))
    (hW4 : dilatedSet c.p n (c.st n).labels 4 ⊆ ballUnion 1.60 (c.st n).labels)
    (hoff : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ dilatedSet c.p n (c.st n).labels 4 →
      OpNormLe (c.aNew n x - 1) (2 * c.p.K.cEff)) :
    ∀ᵐ x ∂volumeOn W, x ∉ ballUnion 1.60 (c.st n).labels → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (c.aNew n x) ξ) ∧
        vecEuclideanNorm (matVecMul (c.aNew n x) ξ) ≤ 2 * vecEuclideanNorm ξ := by
  have hc := c.p.K.cEff_le
  filter_upwards [ae_mono Measure.restrict_le_self hoff] with x hx hxn ξ
  exact sharp_of_opNormLe_sub_one (by linarith only [hc]) (hx fun h => hxn (hW4 h)) ξ

/-- An admissible hierarchy at stage `n` is admissible at stage `n + 1`. -/
theorem unitB_isAdmissibleHierarchy_succ {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} (h : IsAdmissibleHierarchy S n H) :
    IsAdmissibleHierarchy S (n + 1) H :=
  ⟨⟨fun β hβ => ⟨(h.1.1 β hβ).1, (h.1.1 β hβ).2.1, (h.1.1 β hβ).2.2.trans (Nat.le_succ n)⟩,
    h.1.2⟩, h.2⟩

/-- `𝒲_4 ⊆ B_{1.51}[ℋ] ⊆ B_{1.60}[ℋ]` for the hierarchy `ℋ = ℋ_n` admissible at stage `n`
(p.enlargement(c), Section 7). -/
theorem wSet_four_subset_ballUnion (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → wSet n H 4 ⊆ ballUnion 1.60 H := by
  refine ForHierarchyScales.mono (enlargement_inclusions hd) ?_
  intro K α S h n H hH x hx
  have hx' := (h n H (unitB_isAdmissibleHierarchy_succ hH)).1 hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx'
  refine mem_iUnion₂.mpr ⟨β, hβ.1, ?_⟩
  have hpos : 0 < β.radius := (hH.1.1 β hβ.1).1
  change vecEuclideanNorm (x - β.center) < _
  exact (show vecEuclideanNorm (x - β.center) < 1.51 * β.radius from hxβ).trans_le
    (mul_le_mul_of_nonneg_right (by norm_num) hpos.le)

/-- The form of `𝒲_4 ⊆ B_{1.60}[ℋ_n]` read by `aNew_elliptic_off`. -/
theorem dilatedSet_four_subset_ballUnion {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (h : wSet n H 4 ⊆ ballUnion 1.60 H) : dilatedSet p n H 4 ⊆ ballUnion 1.60 H := by
  rw [dilatedSet_eq_wSet]
  exact h

end IsotropicDrift.Construction

end

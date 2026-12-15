/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCells.CellSolution
import IsotropicDrift.Proofs.UpdateCells.Dirichlet
import IsotropicDrift.Proofs.UpdateCells.Combination
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillValue
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The maximum bound `|u_{W,p} - G| ≤ C |p| H` on `2W`

The weak maximum principle applied to the cell solution, whose boundary datum `G` is the free
fill of `p · x` (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCells

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {st : State d}
  {ω : Realization d} {xW : Vec d} {κ : KitConstants d}

/-- On the cube of side `2H`, the linear function differs from its central value by at most
`√d H |p|`. -/
private theorem abs_vecDot_sub_center_le {c x : Vec d} {H : ℝ} (hH : 0 ≤ H)
    (hx : x ∈ cube c (2 * H)) (pp : Vec d) :
    |vecDot pp x - vecDot pp c| ≤ vecEuclideanNorm pp * (Real.sqrt d * H) := by
  have hcoord (i : Fin d) : |x i - c i| ≤ H := by
    obtain ⟨hl, hr⟩ := mem_univ_pi.mp hx i
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩
  have hnorm : vecEuclideanNorm (x - c) ≤ Real.sqrt d * H := by
    have hsq : vecNormSq (x - c) ≤ (d : ℝ) * H ^ 2 := by
      have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          (x - c) i * (x - c) i ≤ H ^ 2 := fun i _ => by
        rw [← pow_two, Pi.sub_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      have hs := Finset.sum_le_sum h
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      exact hs
    unfold vecEuclideanNorm
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hH]
  have he : vecDot pp x - vecDot pp c = vecDot pp (x - c) := by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left hnorm (vecEuclideanNorm_nonneg _))

/-- **Weak maximum bound** (Section 11), with the explicit constant
`2 (√d + 8)`. -/
theorem cellSolutionFor_max_of_standing (hd : 3 ≤ d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ st.labels, ∀ β' ∈ st.labels, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (hrad : ∀ β ∈ st.labels, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6)
    {μ M : ℝ} (hμ : 0 < μ)
    (hA : IsBoundedCoercive (st.coeff ω) (cube xW (2 * p.rShifted (n + 1))) μ M)
    (hAm : AEStronglyMeasurable (st.coeff ω)
      (volume.restrict (cube xW (2 * p.rShifted (n + 1)))))
    {pp : Vec d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsCellSolutionFor p kit n st ω xW pp u Du) :
    ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
      |u x - freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (vecDot pp) x| ≤
        2 * (Real.sqrt d + 8) * vecEuclideanNorm pp * p.rShifted (n + 1) := by
  obtain ⟨DG, h⟩ := hu
  set H := p.rShifted (n + 1) with hHdef
  have hHpos : 0 < H := cellSide_pos p n
  have hL : 0 < 2 * H := mul_pos two_pos hHpos
  have hU : IsOpen (cube xW (2 * H)) := Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * H)).isBoundedDomain.isBounded
  have hsize : 8 * uStar st.labels (cube xW (2 * H)) ≤ 2 * H := eight_uStar_le hrad
  have hu0 : uStar st.labels (cube xW (2 * H)) ≤ H := by
    refine (uStar_le_of_forall (by positivity : (0 : ℝ) ≤ H / 10 ^ 6) hrad).trans ?_
    linarith only [hHpos]
  set G := freeFill kit st.labels xW (2 * H) (vecDot pp) with hGdef
  set b := vecEuclideanNorm pp * (Real.sqrt d * H + 8 * H) with hb
  have hGb : ∀ᵐ x ∂volume.restrict (cube xW (2 * H)), |G x - vecDot pp xW| ≤ b := by
    have hv := Foundations.ConstitutiveCore.affineFreeFill_value_le (kit := kit)
      (by omega : 0 < d) hstand hfill hH hγ hγ' hgap hL hsize pp
    filter_upwards [hv, ae_restrict_mem hU.measurableSet] with x hx hxU
    have h1 := abs_vecDot_sub_center_le hHpos.le hxU pp
    have h2 : 8 * uStar st.labels (cube xW (2 * H)) * vecEuclideanNorm pp ≤
        8 * H * vecEuclideanNorm pp :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0 (by norm_num))
        (vecEuclideanNorm_nonneg _)
    refine (abs_sub_le (G x) (vecDot pp x) (vecDot pp xW)).trans ?_
    refine (add_le_add (hx.trans h2) h1).trans_eq ?_
    rw [hb]
    ring
  have hup : ∀ᵐ x ∂volume.restrict (cube xW (2 * H)), u x ≤ vecDot pp xW + b :=
    isDirichletSolution_le hd hU hUb hμ hA hAm h _ (hGb.mono fun x hx => by
      linarith only [(abs_le.mp hx).2])
  have hneg := isDirichletSolution_sum (ι := Fin 1) hU (fun _ => (-1 : ℝ)) (fun _ => h)
    (g₀ := fun x => -G x) (Eventually.of_forall fun x => by
      simp only [Finset.univ_unique, Finset.sum_singleton, neg_one_mul])
  have hlow := isDirichletSolution_le hd hU hUb hμ hA hAm hneg (-vecDot pp xW + b)
    (hGb.mono fun x hx => by
      linarith only [(abs_le.mp hx).1])
  filter_upwards [hup, hlow, hGb] with x h1 h2 h3
  simp only [Finset.univ_unique, Finset.sum_singleton, neg_one_mul] at h2
  have h4 : |u x - vecDot pp xW| ≤ b :=
    abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
  have h5 : |vecDot pp xW - G x| ≤ b := by rwa [abs_sub_comm]
  refine (abs_sub_le (u x) (vecDot pp xW) (G x)).trans ((add_le_add h4 h5).trans_eq ?_)
  rw [hb]
  ring

end IsotropicDrift.UpdateCells

end

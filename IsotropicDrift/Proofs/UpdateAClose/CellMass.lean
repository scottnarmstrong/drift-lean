/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitBumps
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell mass is determined by its inputs (Section 11)

Deterministic form of the locality of the cell masses `Y_W` of the substep tests: the cell mass
of `IsCellMass` is unchanged if the data (mask `𝒫_n^-`, state, realization, residual `f_ν`) are
replaced by data which agree on the cell, namely

* the masks have the same intersection with `2W`,
* the residuals agree almost everywhere on `B_{3s}(x_W)` and on `2W`,
* the gauged coefficients `a_n` agree almost everywhere on `2W`,
* the free fills of `y ↦ y_j` on `2W` agree (the only input read from the labels).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateAClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- The Dirichlet problem reads its coefficient only almost everywhere on the domain. -/
theorem aclose_isDirichletSolution_congr_coeff {B : Set (Vec d)} {A A' : Vec d → Mat d}
    {F : Vec d → Vec d} {s g : Vec d → ℝ} {Dg : Vec d → Vec d} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (h : A =ᵐ[volume.restrict B] A') :
    IsDirichletSolution B A F s g Dg u Du ↔ IsDirichletSolution B A' F s g Dg u Du := by
  have key {A A' : Vec d → Mat d} (h : A =ᵐ[volume.restrict B] A')
      (hs : IsDirichletSolution B A F s g Dg u Du) : IsDirichletSolution B A' F s g Dg u Du := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ψ => ?_⟩
    obtain ⟨i1, i2, i3⟩ := h8 ψ
    have hfun : (fun x => vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x)) =ᵐ[volume.restrict B]
        (fun x => vecDot (matVecMul (A' x) (Du x) + F x) (ψ.grad x)) := by
      filter_upwards [h] with x hx
      rw [hx]
    exact ⟨i1.congr_fun_ae hfun, i2, by rw [← i3]; exact (integral_congr_ae hfun).symm⟩
  exact ⟨key h, key h.symm⟩

/-- The residual enters the clean-cell test only through its a.e. class on the ball `B_{3s}(x_W)`. -/
theorem aclose_vecAvgLpNorm_congr_ae (q : ENNReal) (S : Set (Vec d)) {f f' : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict S] f') : vecAvgLpNorm q S f = vecAvgLpNorm q S f' := by
  unfold vecAvgLpNorm avgLpNorm
  refine eLpNorm_congr_ae ?_
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [h] with x hx
  rw [hx]

/-- The cell solutions depend on the state only through the coefficient `a_n` almost everywhere
on `2W` and the free fill of `y ↦ y_j` on `2W`. -/
theorem aclose_isCellSolution_congr (p : ConstructionParams d) (kit : Kit d) (n : ℕ)
    {st st' : State d} {ω ω' : Realization d} (xW : Vec d) (j : Fin d)
    (hcoeff : st.coeff ω =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] st'.coeff ω')
    (hfill : freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (fun y => y j) =
      freeFill kit st'.labels xW (2 * p.rShifted (n + 1)) (fun y => y j))
    (u : Vec d → ℝ) (Du : Vec d → Vec d) :
    IsCellSolution p kit n st ω xW j u Du ↔ IsCellSolution p kit n st' ω' xW j u Du := by
  unfold IsCellSolution
  rw [hfill]
  exact exists_congr fun DG => aclose_isDirichletSolution_congr_coeff hcoeff

/-- **The cell mass is determined by the inputs on the cell** (Section 11): the data `(𝒫_n^-, st,
ω, f_ν)` and `(𝒫_n^-', st', ω', f_ν')` give the same cell masses `Y_W` if the masks have the same
intersection with `2W`, the residuals agree almost everywhere on `B_{3s}(x_W)` and on `2W`, the
coefficients `a_n` agree almost everywhere on `2W`, and the free fills agree. -/
theorem aclose_isCellMass_congr (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ)
    {Pm Pm' : Set (Vec d)} {st st' : State d} {ω ω' : Realization d} {f f' : Vec d → Vec d}
    (xW : Vec d) (hH : 0 < p.rShifted (n + 1))
    (hP : cube xW (2 * p.rShifted (n + 1)) ∩ Pm = cube xW (2 * p.rShifted (n + 1)) ∩ Pm')
    (hf₁ : f =ᵐ[volume.restrict (eBall xW (3 * substepScale p n ν))] f')
    (hf₂ : f =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] f')
    (hcoeff : st.coeff ω =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] st'.coeff ω')
    (hfill : ∀ j : Fin d,
      freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (fun y => y j) =
        freeFill kit st'.labels xW (2 * p.rShifted (n + 1)) (fun y => y j))
    (Y : Vec d) :
    IsCellMass p kit n ν Pm st ω f xW Y ↔ IsCellMass p kit n ν Pm' st' ω' f' xW Y := by
  have hdis : Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ↔
      Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm' := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty, hP]
  have hnorm := aclose_vecAvgLpNorm_congr_ae (2 * d : ℕ) _ hf₁
  have hcell : (Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ∧
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
        ENNReal.ofReal (7 ^ d * substepD p n ν)) ↔
      (Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm' ∧
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f' ≤
        ENNReal.ofReal (7 ^ d * substepD p n ν)) := by
    rw [hdis, hnorm]
  unfold IsCellMass
  simp only []
  have hint : ∀ (Du : Vec d → Vec d), (∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) *
        vecDot (Du x) (f x)) =
      ∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) * vecDot (Du x) (f' x) := by
    intro Du
    have hmeas : MeasurableSet (cube xW (2 * p.rShifted (n + 1))) :=
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hmeas).mp hf₂] with x hx
    by_cases h0 : kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) = 0
    · simp [h0]
    · have hxc : x ∈ cube xW (2 * p.rShifted (n + 1)) := by
        rw [hkit] at h0
        exact UpdateD.partition_support hπ hH xW x h0
      rw [hx hxc]
  rw [hcell]
  refine and_congr Iff.rfl (imp_congr_right fun _ => forall_congr' fun j =>
    exists_congr fun u => exists_congr fun Du => and_congr ?_ ?_)
  · exact aclose_isCellSolution_congr p kit n xW j hcoeff (hfill j) u Du
  · rw [hint Du]


/-- The gauged coefficient `a_n = ρ_n a - h_n` is determined, almost everywhere on `V`, by `a`,
`ρ_n` and `h_n` almost everywhere on `V`. -/
theorem aclose_coeff_congr_ae {st st' : State d} {ω ω' : Realization d} {V : Set (Vec d)}
    (ha : ω.a =ᵐ[volume.restrict V] ω'.a)
    (hrho : st.fields.rho =ᵐ[volume.restrict V] st'.fields.rho)
    (hh : st.fields.h =ᵐ[volume.restrict V] st'.fields.h) :
    st.coeff ω =ᵐ[volume.restrict V] st'.coeff ω' := by
  filter_upwards [ha, hrho, hh] with x h1 h2 h3
  unfold State.coeff gaugedCoeff
  rw [h1, h2, h3]

end IsotropicDrift.UpdateAClose

end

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
# The cell mass is determined by the local data (Section 11)

If two histories have the same mask on `2W`, the same residual `f_ν` almost everywhere on `2W` and on
`B_{3s}(x_W)`, the same coefficient almost everywhere on `2W` and the same free fill, then every
cell mass of one is a cell mass of the other.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ}

/-- The Dirichlet solution only sees the coefficient almost everywhere on the domain. -/
theorem isDirichletSolution_congr_coeff {B : Set (Vec d)} {A A' : Vec d → Mat d}
    {F : Vec d → Vec d} {s g : Vec d → ℝ} {Dg : Vec d → Vec d} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hA : A =ᵐ[volume.restrict B] A')
    (h : IsDirichletSolution B A F s g Dg u Du) : IsDirichletSolution B A' F s g Dg u Du := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ψ => ?_⟩
  obtain ⟨i1, i2, e⟩ := h8 ψ
  have hae : (fun x => vecDot (matVecMul (A x) (Du x) + F x) (ψ.grad x)) =ᵐ[volume.restrict B]
      fun x => vecDot (matVecMul (A' x) (Du x) + F x) (ψ.grad x) := by
    filter_upwards [hA] with x hx
    rw [hx]
  exact ⟨i1.congr hae, i2, by rw [← integral_congr_ae hae]; exact e⟩

/-- The cell solutions only depend on the coefficient almost everywhere on `2W` and on the free
fill. -/
theorem isCellSolution_transfer (p : ConstructionParams d) (kit : Kit d) (n : ℕ) {st st' : State d}
    {ω ω' : Realization d} {xW : Vec d} {j : Fin d} {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hcoef : st.coeff ω =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] st'.coeff ω')
    (hfill : freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (fun y => y j) =
      freeFill kit st'.labels xW (2 * p.rShifted (n + 1)) (fun y => y j))
    (h : IsCellSolution p kit n st ω xW j u Du) : IsCellSolution p kit n st' ω' xW j u Du := by
  obtain ⟨DG, hDG⟩ := h
  refine ⟨DG, ?_⟩
  rw [← hfill]
  exact isDirichletSolution_congr_coeff hcoef hDG

/-- **The cell mass is determined by the local data.** -/
theorem isCellMass_transfer (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ) {Pm Pm' : Set (Vec d)}
    {st st' : State d} {ω ω' : Realization d} {f f' : Vec d → Vec d} {xW : Vec d}
    (hH : 0 < p.rShifted (n + 1))
    (hmask : ∀ x ∈ cube xW (2 * p.rShifted (n + 1)), x ∈ Pm ↔ x ∈ Pm')
    (hfB : f =ᵐ[volume.restrict (eBall xW (3 * substepScale p n ν))] f')
    (hfW : f =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] f')
    (hcoef : st.coeff ω =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] st'.coeff ω')
    (hfill : ∀ j : Fin d, freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (fun y => y j) =
      freeFill kit st'.labels xW (2 * p.rShifted (n + 1)) (fun y => y j))
    {Y : Vec d} (h : IsCellMass p kit n ν Pm st ω f xW Y) :
    IsCellMass p kit n ν Pm' st' ω' f' xW Y := by
  have hdis : Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ↔
      Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm' := by
    simp only [Set.disjoint_left]
    exact ⟨fun h x hx hx' => h hx ((hmask x hx).2 hx'), fun h x hx hx' => h hx ((hmask x hx).1 hx')⟩
  have hnorm : vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f =
      vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f' := by
    unfold vecAvgLpNorm avgLpNorm
    refine eLpNorm_congr_ae (MeasureTheory.Measure.ae_smul_measure ?_ _)
    filter_upwards [hfB] with x hx
    rw [hx]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hn => h1 ?_, fun hn j => ?_⟩
  · rintro ⟨a, b⟩
    exact hn ⟨hdis.1 a, hnorm ▸ b⟩
  · obtain ⟨u, Du, hs, e⟩ := h2 ⟨hdis.2 hn.1, hnorm ▸ hn.2⟩ j
    refine ⟨u, Du, isCellSolution_transfer p kit n hcoef (hfill j) hs, ?_⟩
    rw [e]
    refine integral_congr_ae ?_
    have hmeas : MeasurableSet (cube xW (2 * p.rShifted (n + 1))) :=
      (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    filter_upwards [(ae_restrict_iff' hmeas).mp hfW] with x hx
    by_cases h0 : kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) = 0
    · simp [h0]
    · have hxc : x ∈ cube xW (2 * p.rShifted (n + 1)) := by
        rw [hkit] at h0
        exact UpdateD.partition_support hπ hH xW x h0
      rw [hx hxc]

end IsotropicDrift.Proofs.UpdateMeasMass

end

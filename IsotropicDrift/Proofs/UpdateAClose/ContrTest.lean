/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContrMean.Step2Mean
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The contraction test is determined by its inputs (Section 10)

Deterministic form of the locality of `Contr_n(z)`: the test reads, for each tile `V` of each cube
`y + T□₀ ⊆ z + 4T□₀`, whether `V` is stopped and the coefficient `a_n^{∂V}` almost everywhere on
`V` (through `IsCGData` and the coarse-grained matrix); the reference scalars are those of the run.
Two realizations which agree on these inputs have the same test.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateAClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- `IsCGData` reads the coefficient only almost everywhere on the domain. -/
theorem aclose_isCGData_congr {U : Set (PDE.Vec d)} (hU : MeasurableSet U)
    {c c' : PDE.Vec d → PDE.Mat d} (h : ∀ᵐ x ∂volume, x ∈ U → c x = c' x) :
    IsCGData U c ↔ IsCGData U c' := by
  have h' : c =ᵐ[volume.restrict U] c' := (ae_restrict_iff' hU).mpr h
  have key {c c' : PDE.Vec d → PDE.Mat d} (h' : c =ᵐ[volume.restrict U] c') (hc : IsCGData U c) :
      IsCGData U c' := by
    obtain ⟨h1, h2, h3, ⟨M, hM⟩, μ, hμ, hμ'⟩ := hc
    refine ⟨h1, h2, h3.congr h', ⟨M, ?_⟩, μ, hμ, ?_⟩
    · filter_upwards [hM, h'] with x hx hx' ξ
      rw [← hx']
      exact hx ξ
    · filter_upwards [hμ', h'] with x hx hx' ξ
      rw [← hx']
      exact hx ξ
  exact ⟨key h', key h'.symm⟩

/-- **The contraction test is determined by the tile data** (Section 10): if for every tile of
every cube `y + T□₀ ⊆ z + 4T□₀` the two realizations agree on whether the tile is stopped and on
`a_n^{∂V}` almost everywhere on the tile, they have the same contraction test. -/
theorem aclose_contrTest_congr (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (Gn : (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ) {ω ω' : Realization d}
    (hstop : ∀ y : Fin d → ℤ,
      cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
      ∀ j ∈ contrTiles p n,
        (IsStopped p run n Gn (latticePoint y + contrSide p n • latticePoint j) ω ↔
          IsStopped p run n Gn (latticePoint y + contrSide p n • latticePoint j) ω'))
    (hcoeff : ∀ y : Fin d → ℤ,
      cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
      ∀ j ∈ contrTiles p n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
        x ∈ cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n) →
        cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
            (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) x =
          cubeCoeff p.K (holes p (run.state n ω').labels) (run.state n ω') ω' (run.sigma n)
            (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) x) :
    contrTest p run n Gn z ω ↔ contrTest p run n Gn z ω' := by
  unfold contrTest
  refine forall_congr' fun y => imp_congr_right fun hy => exists_congr fun A =>
    and_congr (forall_congr' fun j => imp_congr_right fun hj => ?_) Iff.rfl
  dsimp only
  have hV : MeasurableSet (cube (latticePoint y + contrSide p n • latticePoint j) (contrSide p n)) :=
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hc := hcoeff y hy j hj
  refine and_congr (imp_congr (hstop y hy j hj) Iff.rfl)
    (imp_congr (not_congr (hstop y hy j hj)) (and_congr (aclose_isCGData_congr hV hc) ?_))
  exact ⟨ContrMean.isCoarseGrainedMatrix_congr_ae hV hc,
    ContrMean.isCoarseGrainedMatrix_congr_ae hV (hc.mono fun x hx hxV => (hx hxV).symm)⟩

end IsotropicDrift.UpdateAClose

end

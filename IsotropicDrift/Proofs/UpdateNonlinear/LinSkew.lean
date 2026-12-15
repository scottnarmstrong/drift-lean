/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateNonlinear.SkewFinsum
import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# The linear pair is skew (Section 11)

`hLin_skew_ae`: `h_lin = χ_lin h_n + Σ_ν (𝕛_ν + Σ_D P_{ν,D})` is skew almost everywhere: `h_n` is skew,
`𝕛_ν` is skew by its formula, and the corrections `P_{ν,D}` are skew (`l.patch`(a)).
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}

theorem isSkew_jjNu (ν : ℕ) (x : PDE.Vec d) : IsSkew (jjNu p kit dat n σ Pm st ω ν x) := by
  unfold IsSkew jjNu
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  ring

/-- `h_lin` is skew a.e., given that `h_n` is skew and the linear corrections are. -/
theorem hLin_skew_ae (hcount : (holes p st.labels).Countable)
    (hskew : ∀ x, IsSkew (st.fields.h x))
    (hPs : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), IsSkew ((dat.lin ν D).P x)) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), IsSkew (hLin p kit dat n σ Pm st ω x) := by
  have hsel : (selectedHoles p n Pm st ω).Countable := hcount.mono fun D hD => hD.1
  have hall : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ν < nSub d,
      ∀ D ∈ selectedHoles p n Pm st ω, IsSkew ((dat.lin ν D).P x) := by
    rw [ae_all_iff]
    intro ν
    by_cases hν : ν < nSub d
    · filter_upwards [(ae_ball_iff hsel).mpr (hPs ν hν)] with x hx _ using hx
    · exact Eventually.of_forall fun x hh => absurd hh hν
  filter_upwards [hall] with x hx
  unfold hLin
  refine isSkew_add (isSkew_smul _ (hskew x)) ?_
  refine Finset.sum_induction _ IsSkew (fun a b ha hb => isSkew_add ha hb) isSkew_zero
    (fun ν hν => isSkew_add (isSkew_jjNu ν x) ?_)
  exact isSkew_finsum_mem _ _ (hx ν (Finset.mem_range.mp hν))

end IsotropicDrift.Construction

end

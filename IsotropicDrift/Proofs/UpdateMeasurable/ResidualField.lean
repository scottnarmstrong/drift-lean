/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasurable.DataFields
public import IsotropicDrift.Proofs.UpdateMeasurable.StateFields

/-!
# The residual `e_n` is a measurable random vector field (Section 11)

`e_n = aᵗ∇ρ_n + ρ_n b_{m_n} - ∇·h_n` (`State.residual`) is built from the data `a`, `b_{m_n}` and
the state `(ρ_n, h_n)` with its weak gradients by products with locally bounded factors and sums.
For a local state rule it is therefore a measurable random vector field of every parameter
`ω ↦ g ω` measurable for `F_M(ℝ^d)`.  This is the datum `f_0 = 1_{ℝ^d∖(𝒫_n^-∪⋃𝒟_n)} e_n` of the
update before the cut to a random set.
-/

public section

open MeasureTheory Set PDE IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasurable

variable {d : ℕ} {Lam R : ℝ} {m M : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The residual `e_n` as a measurable random vector field.** -/
theorem measVecField_state_residual {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hmM : m ≤ M) (hΛ : 1 ≤ Lam)
    (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) (hd : 0 < d)
    {k : ℕ} (hk : k ≤ M) :
    MeasVecField (fun ω x => (st (g ω).1).residual (g ω).1 k x) := by
  intro j
  -- the three summands of the `j`-th component
  have hT1 : MeasField (fun ω x => ∑ i, (g ω).1.a x i j * (st (g ω).1).fields.drho x i) := by
    refine MeasField.finsetSum _ fun i _ => ?_
    refine (measVecField_state_drho hst hmM hrep hg hd i).mul_of_locallyBounded
      (measMatField_realSpace_a hΛ hg i j).hasMeasVersion fun ω K _ => ⟨Lam, ?_⟩
    filter_upwards [ae_restrict_of_ae (ae_abs_realSpace_a_le hΛ (g ω) i j)] with x hx
    rwa [Real.norm_eq_abs]
  have hT2 : MeasField (fun ω x => (st (g ω).1).fields.rho x * (g ω).1.b k x j) := by
    refine (measField_realSpace_b hg hk j).mul_of_locallyBounded
      (measField_state_rho hst hmM hrep hg).hasMeasVersion fun ω K hK => ?_
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hrep (g ω)).1).continuousOn
    exact ⟨C, (ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx⟩
  have hT3 : MeasField (fun ω x => ∑ i, (st (g ω).1).fields.dh i j x i) := by
    refine MeasField.finsetSum _ fun i _ => ?_
    exact measVecField_state_dh hst hmM hrep hg hd i j i
  refine ((hT1.add hT2).sub hT3).congr fun ω => Filter.Eventually.of_forall fun x => ?_
  simp [State.residual, IsotropicDrift.gaugedDrift, Matrix.transpose_apply]

end IsotropicDrift.Proofs.UpdateMeasurable

end

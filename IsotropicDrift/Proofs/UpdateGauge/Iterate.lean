/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateGauge.NlData
public import IsotropicDrift.Proofs.UpdateGauge.GenIdentity

/-!
# The invariant of the nonlinear step (Section 11)

"The current pair `(ρ, h)`, with residual `e` for `b_{m_{n+1}}`, keeps the invariant: `e = ρ Δb_n`
on the selected holes not yet treated and `e = 0` on the treated ones; it holds for the linear
pair by (e.upd.lin)." `NlInv` is this invariant after `g` generations, together with the
closed form of the residual off the holes and the regularity of the pair; `nlInv_succ` is
the passage from `g` to `g + 1` (Section 11).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The affine recursion `r_{k+1} = χ_k r_k + 𝓔_k` of Section 11. -/
def nlAffine (χ : ℕ → ℝ) (E : ℕ → Vec d) (r₀ : Vec d) : ℕ → Vec d
  | 0 => r₀
  | k + 1 => χ k • nlAffine χ E r₀ k + E k

/-- A hole is *treated* after `g` generations when it passes and its root generation is at least
`n - g + 1` (Section 11). -/
def NlTreated (p : ConstructionParams d) (n : ℕ) (Pm : Set (Vec d)) (st : State d)
    (ω : Realization d) (g : ℕ) (D : Hole d) : Prop :=
  IsPassingHole p n Pm st ω D ∧ n - g < holeGen p st.labels D

/-- **The invariant** (Section 11) after `g` generations, for the weak gradients `Dρ`, `Dh` of the
current pair `(ρ_g, h_g)` and the residual `e₀` of the linear pair: the pair is locally bounded
with locally square-integrable gradients, the residual for `b_{m_{n+1}}` is `0` on the treated
selected holes and `ρ_g Δb_n` on the others, and off the holes it is `nlAffine` of the multipliers
and errors. -/
structure NlInv (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (g : ℕ) (Dρ : Vec d → Vec d)
    (Dh : Fin d → Fin d → Vec d → Vec d) (e₀ : Vec d → Vec d) : Prop where
  bdd_rho : UpdResBdd (dat.rhoSeq g) Dρ
  bdd_h : ∀ i j, UpdResBdd (fun x => dat.hSeq g x i j) (Dh i j)
  treated : ∀ D ∈ selectedHoles p n Pm st ω, NlTreated p n Pm st ω g D →
    ∀ᵐ x ∂volume.restrict D.carrier,
      gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x = 0
  untreated : ∀ D ∈ selectedHoles p n Pm st ω, ¬ NlTreated p n Pm st ω g D →
    ∀ᵐ x ∂volume.restrict D.carrier,
      gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x =
        dat.rhoSeq g x • deltaB p n ω x
  offHoles : ∀ᵐ x ∂volume, x ∉ Pm ∪ holeUnion p st →
    gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (dat.rhoSeq g) Dρ Dh x =
      nlAffine (fun k => nlChi (nlPG p n Pm st ω k) (dat.nl k) x)
        (fun k => ∑ᶠ D ∈ nlPG p n Pm st ω k, (dat.nl k D).E x) (e₀ x) g

/-- The drift depends on `ρ` only through its values: a.e. equal densities have a.e. equal
drifts. -/
theorem gaugedDrift_congr_ae {a : Vec d → Mat d} {b : Vec d → Vec d} {ρ ρ' : Vec d → ℝ}
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d} (h : ρ =ᵐ[volume] ρ') :
    gaugedDrift a b ρ Dρ Dh =ᵐ[volume] gaugedDrift a b ρ' Dρ Dh := by
  filter_upwards [h] with x hx
  funext j
  simp only [gaugedDrift, hx]

end IsotropicDrift.Construction

end

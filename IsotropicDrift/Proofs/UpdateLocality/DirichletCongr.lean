/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# The Dirichlet relation depends on its data only through a.e. values on the domain

Deterministic first step of the locality of `d.update` (Section 11): the relation
`IsDirichletSolution B A F s g Dg u Du` only sees the coefficient, the flux, the source, the
boundary datum and the solution (with gradients) through their values a.e. on `B`. Hence a
trial problem on `B_{6S}(z)` is determined by the data on that ball.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {B : Set (PDE.Vec d)}

private theorem vecMemLp_congr {p : ENNReal} {F F' : PDE.Vec d → PDE.Vec d}
    (h : ∀ᵐ x ∂volume.restrict B, F x = F' x) (hF : VecMemLp p B F) : VecMemLp p B F' :=
  fun i => (hF i).ae_eq (h.mono fun x hx => by rw [hx])

private theorem hasWeakGradientOn_congr {u u' : PDE.Vec d → ℝ} {D D' : PDE.Vec d → PDE.Vec d}
    (hu : ∀ᵐ x ∂volume.restrict B, u x = u' x) (hD : ∀ᵐ x ∂volume.restrict B, D x = D' x)
    (h : PDE.HasWeakGradientOn B u D) : PDE.HasWeakGradientOn B u' D' := by
  intro i φ hφ hc hs
  have h1 := h i φ hφ hc hs
  have e1 : ∫ x in B, u' x * (fderiv ℝ φ x) (PDE.basisVec i) =
      ∫ x in B, u x * (fderiv ℝ φ x) (PDE.basisVec i) :=
    integral_congr_ae (hu.mono fun x hx => by simp only [hx])
  have e2 : ∫ x in B, D' x i * φ x = ∫ x in B, D x i * φ x :=
    integral_congr_ae (hD.mono fun x hx => by simp only [hx])
  rw [e1, e2]
  exact h1

private theorem isDirichletSolution_congr_aux {A A' : PDE.Vec d → PDE.Mat d}
    {F F' : PDE.Vec d → PDE.Vec d} {s s' g g' : PDE.Vec d → ℝ} {Dg Dg' : PDE.Vec d → PDE.Vec d}
    {u u' : PDE.Vec d → ℝ} {Du Du' : PDE.Vec d → PDE.Vec d}
    (hA : ∀ᵐ x ∂volume.restrict B, A x = A' x) (hF : ∀ᵐ x ∂volume.restrict B, F x = F' x)
    (hs : ∀ᵐ x ∂volume.restrict B, s x = s' x) (hg : ∀ᵐ x ∂volume.restrict B, g x = g' x)
    (hDg : ∀ᵐ x ∂volume.restrict B, Dg x = Dg' x) (hu : ∀ᵐ x ∂volume.restrict B, u x = u' x)
    (hDu : ∀ᵐ x ∂volume.restrict B, Du x = Du' x)
    (h : IsDirichletSolution B A F s g Dg u Du) : IsDirichletSolution B A' F' s' g' Dg' u' Du' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨w, hw, hwu, hwD⟩, h8⟩ := h
  refine ⟨h1.ae_eq hg, vecMemLp_congr hDg h2, hasWeakGradientOn_congr hg hDg h3, h4.ae_eq hu,
    vecMemLp_congr hDu h5, hasWeakGradientOn_congr hu hDu h6, ⟨w, hw, ?_, ?_⟩, ?_⟩
  · exact hwu.trans (by filter_upwards [hu, hg] with x a b; simp only [a, b])
  · exact hwD.trans (by filter_upwards [hDu, hDg] with x a b; simp only [a, b])
  · intro ψ
    obtain ⟨i1, i2, e⟩ := h8 ψ
    have c1 : (fun x => PDE.vecDot (PDE.matVecMul (A' x) (Du' x) + F' x) (ψ.grad x)) =ᵐ[volume.restrict B]
        fun x => PDE.vecDot (PDE.matVecMul (A x) (Du x) + F x) (ψ.grad x) := by
      filter_upwards [hA, hF, hDu] with x a b c
      simp only [a, b, c]
    have c2 : (fun x => s' x * ψ x) =ᵐ[volume.restrict B] fun x => s x * ψ x := by
      filter_upwards [hs] with x a
      simp only [a]
    exact ⟨i1.congr_fun_ae c1.symm, i2.congr_fun_ae c2.symm,
      by rw [integral_congr_ae c1, integral_congr_ae c2]; exact e⟩

/-- Locality of the Dirichlet relation: its data enter only through their a.e. values on `B`. -/
theorem isDirichletSolution_congr {A A' : PDE.Vec d → PDE.Mat d}
    {F F' : PDE.Vec d → PDE.Vec d} {s s' g g' : PDE.Vec d → ℝ} {Dg Dg' : PDE.Vec d → PDE.Vec d}
    {u u' : PDE.Vec d → ℝ} {Du Du' : PDE.Vec d → PDE.Vec d}
    (hA : ∀ᵐ x ∂volume.restrict B, A x = A' x) (hF : ∀ᵐ x ∂volume.restrict B, F x = F' x)
    (hs : ∀ᵐ x ∂volume.restrict B, s x = s' x) (hg : ∀ᵐ x ∂volume.restrict B, g x = g' x)
    (hDg : ∀ᵐ x ∂volume.restrict B, Dg x = Dg' x) (hu : ∀ᵐ x ∂volume.restrict B, u x = u' x)
    (hDu : ∀ᵐ x ∂volume.restrict B, Du x = Du' x) :
    IsDirichletSolution B A F s g Dg u Du ↔ IsDirichletSolution B A' F' s' g' Dg' u' Du' := by
  refine ⟨isDirichletSolution_congr_aux hA hF hs hg hDg hu hDu, ?_⟩
  exact isDirichletSolution_congr_aux ((hA.mono fun x hx => hx.symm)) ((hF.mono fun x hx => hx.symm)) ((hs.mono fun x hx => hx.symm))
    ((hg.mono fun x hx => hx.symm)) ((hDg.mono fun x hx => hx.symm)) ((hu.mono fun x hx => hx.symm)) ((hDu.mono fun x hx => hx.symm))

end IsotropicDrift.Construction

end

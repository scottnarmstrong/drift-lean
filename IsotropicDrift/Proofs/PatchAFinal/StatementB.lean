/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.PatchAFinal.Main
import IsotropicDrift.Foundations.PatchB.Main

/-!
# `l.patch`(b), the statement (Section 11)

`patch_b` follows from `patch_b_of_patch_a_strong` (`Foundations/PatchB`) and `patch_a_strong`
(`PatchAFinal.Main`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Lemma `l.patch`(b)** (Section 11): for `v ∈ L^{2d}(D; ℝ^d)` with `κ_D := C_d r^{2δ₁} R^{1/2}
‖v‖_{L^{2d}(D)} < 1/2` there is a unique `u ∈ 1 + H¹₀(B_{1.8})` with `∇·(𝐜ᵗ∇u + u 1_D v) = 0`;
`u > 0`, `R^{-1/2}‖u - 1‖_∞ ≤ 2 C_d r^{2δ₁}‖v‖`; and the correction of `(uv, 0, 0)` gives
`𝔥 = 1 + w` with `𝔥 = u` on `D`, `‖𝔥 - 1‖_∞ ≤ ‖u - 1‖_∞`, `‖𝓔(uv)‖ ≤ C_d Λ_n r^{2δ₁}‖v‖`,
`sup |P| ≤ 2^{C(n+10)²} r^{2δ₁} R^{1/2}‖v‖`. -/
theorem patch_b (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ vv : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
        p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * R ^ (1 / 2 : ℝ) *
            (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
        ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
          IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) u Du ∧
          (∀ (u' : PDE.Vec d → ℝ) (Du' : PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
              u' Du' →
              u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] u ∧
              Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] Du) ∧
          (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * R)), 0 < u x) ∧
          ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) *
              eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * R))) ≤
            ENNReal.ofReal (2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier vv ∧
          ∀ out : PatchOut d,
            IsPatchOut p kit n H tr D c (fun x => u x • vv x) (fun _ => 0) (fun _ => 0) (fun _ => 0) out →
            (∀ᵐ x ∂volume.restrict D.carrier, 1 + out.w x = u x) ∧
            eLpNorm (fun x => out.w x) ⊤ volume ≤
              eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * R))) ∧
            vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
              ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
                vecLpNorm (2 * d : ℕ) D.carrier vv ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
                  R ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv :=
  patch_b_of_patch_a_strong hd (patch_a_strong hd)

end IsotropicDrift.Construction

end

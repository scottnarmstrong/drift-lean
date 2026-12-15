/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.PassHole
import IsotropicDrift.Proofs.PatchBForall.Main
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix

/-!
# `l.patch`(b): the bound on the error `ℰ(u 𝐯)`

`DecPatchE p kit C` is the part of the conclusion of `l.patch`(b) (`patch_b_forall`) which the sum
of the errors in Step 7 uses (Section 11): `‖ℰ(u𝐯)‖_{L^{2d}} ≤ C_d Λ_n r^{2δ₁} ‖𝐯‖_{L^{2d}(D)}`,
`Λ_n = C_d^{n+1}`, for every solution `u` and every compact correction of `u 𝐯`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The error bound of `l.patch`(b) at the parameters `p`, `kit`, for the floor constant `C`. -/
@[expose] def DecPatchE (p : ConstructionParams d) (kit : Kit d) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ (D : Hole d), D ∈ holes p H →
    ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p C n H 2 D a ρ Dρ h Dh →
    ∀ vv : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
    ∀ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du →
      ∀ out : PatchOut d,
        IsPatchOut p kit n H 2 D (gaugedCoeff a ρ h) (fun x => u x • vv x) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) out →
        vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
          ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
            vecLpNorm (2 * d : ℕ) D.carrier vv

/-- **`l.patch`(b), the error bound**, from `patch_b_forall`. -/
theorem dec_patchE (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 1 ≤ C ∧ BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        DecPatchE (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit C := by
  obtain ⟨C, hC, hB₀⟩ := patch_b_forall hd κ
  refine ⟨C, hC, BAt.mono hB₀ ?_⟩
  intro K E α S η h Lam h1 h2 kit hk
  have hB := h Lam h1 h2 kit hk
  dsimp only at hB
  intro n H hH D hD a ρ Dρ h' Dh hPH vv hvv hκ u Du hdir out hpo
  obtain ⟨-, -, hmain⟩ := hB n H hH D 2 hD (Or.inr rfl) a ρ Dρ h' Dh hPH vv hvv hκ
  obtain ⟨-, -, -, hout⟩ := hmain u Du hdir
  exact (hout out hpo).2.2.1

end IsotropicDrift.Construction

end

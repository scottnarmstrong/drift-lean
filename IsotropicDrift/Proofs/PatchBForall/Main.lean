/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Proofs.PatchAFinal.StatementB
import IsotropicDrift.Proofs.PatchBForall.Body
import IsotropicDrift.Proofs.PatchBForall.Params

/-!
# `l.patch`(b) for every weak solution (Section 11)

`patch_b_forall`: the statement of `patch_b`, with the bounds for every weak solution `u` of the
fixed-point problem and every compact correction of `(u 𝐯, 0, 0)`; existence and almost everywhere
uniqueness of `u` are separate conjuncts. It follows from `patch_b` (the bounds for the solution
`u₀` of the Neumann series), the uniqueness clause and `patchOut_ae_congr`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

open IsotropicDrift.Proofs.PatchBForall

/-- **Lemma `l.patch`(b), for every weak solution** (Section 11). -/
theorem patch_b_forall (hd : 3 ≤ d) :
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
        (∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
            u Du) ∧
        (∀ (u u' : PDE.Vec d → ℝ) (Du Du' : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
            u Du →
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
            u' Du' →
            u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] u ∧
            Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] Du) ∧
        ∀ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
            u Du →
          IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) u Du ∧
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
                  R ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv := by
  refine forParamsK_of_hierarchy (P := fun κ K α S => ∀ (E : ExtraConstants d) (η Lam C₀ : ℝ),
      1 ≤ C₀ → ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp ⟨K, E, α, S, η, Lam⟩ C₀ n H tr D a ρ Dρ h Dh →
        Foundations.PatchA.PatchCtx κ ⟨K, E, α, S, η, Lam⟩ kit n H tr D (gaugedCoeff a ρ h))
    (patch_b hd) (fun κ => Foundations.PatchA.patch_ctx hd κ) ?_
  intro κ C p kit hC hb hctx hkit n H hH D tr hD htr a ρ Dρ h Dh hp c R vv hvv hκ
  exact patchB_forall_body (hctx p.E p.η p.Lam C hC n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp)
    (hb n H hH D tr hD htr a ρ Dρ h Dh hp) vv hvv hκ

end IsotropicDrift.Construction

end

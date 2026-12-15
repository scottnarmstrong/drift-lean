/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Foundations.PatchB.Strong
import IsotropicDrift.Foundations.PatchA.Existence
import IsotropicDrift.Foundations.PatchB.Basics
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.PatchBForall.OutCongr

/-!
# `l.patch`(b) for every weak solution, at one hole (Section 11)

From the body of `l.patch`(b) for the solution `u₀` produced by the Neumann series, the almost
everywhere uniqueness of the solution and `patchOut_ae_congr`, the bounds hold for every weak
solution `u` and every compact correction of `(u 𝐯, 0, 0)`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Proofs.PatchBForall

open Construction PDE Foundations.PatchA Foundations.PatchB

variable {d : ℕ}

private theorem vecLpNorm_univ_congr {F F' : Vec d → Vec d} (he : F =ᵐ[volume] F') :
    vecLpNorm (2 * d : ℕ) Set.univ F = vecLpNorm (2 * d : ℕ) Set.univ F' :=
  vecLpNorm_congr (ae_restrict_of_ae he)

/-- **`l.patch`(b) for every weak solution** at one hole (the body of `patch_b_forall`). -/
theorem patchB_forall_body {κ : KitConstants d} {C : ℝ} {p : ConstructionParams d} {kit : Kit d}
    {n : ℕ} {H : Set (Label d)} {tr : ℕ} {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ}
    {h : Vec d → Mat d} (X : PatchCtx κ p kit n H tr D (gaugedCoeff a ρ h))
    (hB : PatchBBodyAt C p kit n H tr D a ρ h) (vv : Vec d → Vec d)
    (hvv : VecMemLp (2 * d : ℕ) D.carrier vv)
    (hκ : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
      (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2) :
    (∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du) ∧
    (∀ (u u' : Vec d → ℝ) (Du Du' : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du →
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u' Du' →
      u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u ∧
        Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du) ∧
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du →
      IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) u Du ∧
      (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)), 0 < u x) ∧
      ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
          eLpNorm (fun x => u x - 1) ⊤
            (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤
        ENNReal.ofReal (2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          vecLpNorm (2 * d : ℕ) D.carrier vv ∧
      ∀ out : PatchOut d,
        IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) (fun x => u x • vv x) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) out →
        (∀ᵐ x ∂volume.restrict D.carrier, 1 + out.w x = u x) ∧
        eLpNorm (fun x => out.w x) ⊤ volume ≤
          eLpNorm (fun x => u x - 1) ⊤
            (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ∧
        vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
          ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) *
            p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier vv ∧
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
            (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
          ENNReal.ofReal (matNorm (out.P x)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
              D.rootRadius ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv := by
  have G := X.geom
  have hR := G.radius_pos D G.mem
  have hDm : MeasurableSet D.carrier := (G.isOpen_hole D G.mem).measurableSet
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    (G.subset_ball D G.mem).trans (eBall_mono_radius _
      (mul_le_mul_of_nonneg_right (by norm_num) hR.le))
  obtain ⟨u₀, Du₀, hsol₀, hloc₀, huniq₀, hpos₀, hsup₀, hout₀⟩ := hB vv hvv hκ
  refine ⟨⟨u₀, Du₀, hsol₀⟩, ?_, ?_⟩
  · intro u u' Du Du' hu hu'
    obtain ⟨h1, h2⟩ := huniq₀ u Du hu
    obtain ⟨h1', h2'⟩ := huniq₀ u' Du' hu'
    exact ⟨h1'.trans h1.symm, h2'.trans h2.symm⟩
  · intro u Du hu
    obtain ⟨h1, h2⟩ := huniq₀ u Du hu
    have hu1 : (fun x => u x - 1) =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))]
        fun x => u₀ x - 1 := h1.mono fun x hx => by simp only [hx]
    refine ⟨Foundations.PatchCore.isW1pLocOnWithGrad_congr_ae hloc₀ h1.symm h2.symm,
      (hpos₀.and h1).mono fun x hx => hx.2 ▸ hx.1, ?_, ?_⟩
    · rw [eLpNorm_congr_ae hu1]
      exact hsup₀
    · intro out hout
      have hdata := ((isPatchOut_iff ..).mp hout).1
      have hFD : (fun x => u x • vv x) =ᵐ[volume.restrict D.carrier] fun x => u₀ x • vv x :=
        (ae_restrict_of_ae_restrict_of_subset hDB h1).mono fun x hx => by simp only [hx]
      have hdata₀ : PatchData D (gaugedCoeff a ρ h) (fun x => u₀ x • vv x) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) :=
        patchData_zero D _ (vecMemLp_congr hdata.1 hFD)
      obtain ⟨out₀, hout₀'⟩ := X.exists_patchOut hdata₀
      obtain ⟨hw, hP, hE⟩ := patchOut_ae_congr X hdata hdata₀ hFD Filter.EventuallyEq.rfl
        Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hout hout₀'
      obtain ⟨b1, b2, b3, b4⟩ := hout₀ out₀ hout₀'
      refine ⟨?_, ?_, ?_, ?_⟩
      · filter_upwards [b1, ae_restrict_of_ae hw,
          ae_restrict_of_ae_restrict_of_subset hDB h1] with x hx hx2 hx3
        rw [hx2, hx3]
        exact hx
      · rw [eLpNorm_congr_ae hw]
        exact b2.trans (le_of_eq (eLpNorm_congr_ae hu1.symm))
      · rw [vecLpNorm_univ_congr hE]
        exact b3
      · filter_upwards [b4, hP] with x hx hxP hxm
        rw [hxP]
        exact hx hxm

end IsotropicDrift.Proofs.PatchBForall

end

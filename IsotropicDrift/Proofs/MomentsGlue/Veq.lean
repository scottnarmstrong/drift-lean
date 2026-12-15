/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments3.WeakEquation
public import IsotropicDrift.Proofs.MomentsGlue.H1Local
public import IsotropicDrift.Proofs.MomentsGlue.WeakH10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `e.mom.veq` tested on `H¹₀(V)` (Section 14)

`momGlue_veq`: the equation `∇·(a_hᵗ∇v + vD) = 0` of `ratio_weak_equation` on `Q = 5Q_top`, tested
on `C_c^∞(Q)`, gives the `H¹₀(V)`-tested equation for `v = ρ_b/ρ_h ∈ H¹(V)` on every open `V ⊆ Q`
with compact closure, for any representative `aT` of `a_hᵗ` that is a.e. equal, measurable, and
bounded on `V`, when `D ∈ L^{2d}(V)`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem momGlue_veq (hd : 3 ≤ d) {Q V : Set (Vec d)} (hQ : IsOpen Q) (hV : IsOpen V)
    (hVK : IsCompact (closure V)) (hVQ : V ⊆ Q) {a : Vec d → Mat d} {bb bh : Vec d → Vec d}
    {Fb Fh : FieldPair d}
    (hρb : IsW1pLocWithGrad (2 * d : ℕ) Fb.rho Fb.drho)
    (hhb : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fb.h x i j) (Fb.dh i j))
    (hskb : ∀ x, (Fb.h x).transpose = -Fb.h x)
    (hρh : IsW1pLocWithGrad (2 * d : ℕ) Fh.rho Fh.drho)
    (hhh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fh.h x i j) (Fh.dh i j))
    (hskh : ∀ x, (Fh.h x).transpose = -Fh.h x)
    (hcb : Continuous Fb.rho) (hch : Continuous Fh.rho) (hph : ∀ x, 0 < Fh.rho x)
    (heb : ∀ᵐ x ∂volume.restrict Q, gaugedDrift a bb Fb.rho Fb.drho Fb.dh x = 0)
    {aT : Vec d → Mat d}
    (hae : ∀ᵐ x ∂(volume : Measure (Vec d)), aT x = (gaugedCoeff a Fh.rho Fh.h x).transpose)
    (hmeasT : AEStronglyMeasurable aT volume) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ x ∈ V, ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (aT x) ξ) ≤ B * vecEuclideanNorm ξ)
    (hDLp : ∀ i, MemLp (fun x => momRatioDrift a bb bh Fh x i) (2 * d : ℕ)
      (volume.restrict V)) :
    ∃ v : H1Function V, (∀ x, v x = Fb.rho x / Fh.rho x) ∧
      IsWeakDivergenceFormH10SolutionOn aT V v 0 (fun x => v x • momRatioDrift a bb bh Fh x) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Dv, hDv, heq⟩ := ratio_weak_equation hd hQ a bb bh Fb Fh hρb hhb hskb hρh hhh hskh hch
    hph heb
  refine ⟨momGlue_h1Function hd0 hDv hV hVK, fun x => rfl, ?_⟩
  set v := momGlue_h1Function hd0 hDv hV hVK with hvdef
  have hfin := momGlue_isFiniteMeasure_restrict (V := V) hVK
  -- `v` is bounded on `V`
  have hvc : Continuous fun x => Fb.rho x / Fh.rho x := hcb.div hch fun z => (hph z).ne'
  obtain ⟨Tv, hTv⟩ := hVK.exists_bound_of_continuousOn (f := fun x => Fb.rho x / Fh.rho x)
    hvc.continuousOn
  have hvtop : MemLp (fun x => Fb.rho x / Fh.rho x) ∞ (volume.restrict V) :=
    memLp_top_of_bound hvc.aestronglyMeasurable Tv
      ((ae_restrict_mem hV.measurableSet).mono fun x hx => hTv x (subset_closure hx))
  -- the forcing `v D` is in `L²(V)`
  have hF : MemVectorL2On V (fun x => v x • momRatioDrift a bb bh Fh x) := fun i => by
    have h2 : MemLp (fun x => momRatioDrift a bb bh Fh x i) 2 (volume.restrict V) :=
      (hDLp i).mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
    have := (h2.fun_mul (r := (2 : ℝ≥0∞)) hvtop).ae_eq
      (Filter.Eventually.of_forall fun z =>
        mul_comm (momRatioDrift a bb bh Fh z i) (Fb.rho z / Fh.rho z))
    exact this
  have hmeas : ∀ i j, AEStronglyMeasurable (fun x => aT x i j) (volume.restrict V) := fun i j =>
    ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable hmeasT).restrict
  have hid : ∀ φ : WeakTestFunction V,
      ∫ x in V, vecDot (matVecMul (aT x) (v.grad x) + (v x • momRatioDrift a bb bh Fh x))
        (φ.grad x) = 0 := by
    intro φ
    have h1 := momGlue_test_restrict (G := fun x =>
      matVecMul (gaugedCoeff a Fh.rho Fh.h x).transpose (Dv x) +
        (Fb.rho x / Fh.rho x) • momRatioDrift a bb bh Fh x) hVQ hQ.measurableSet
      (fun ψ => (heq ψ).2) φ
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with x hx
    rw [hx]
    rfl
  refine momGlue_h10_of_smooth_tested hF hmeas hB ?_ hid
  exact (ae_restrict_iff' hV.measurableSet).mpr (Filter.Eventually.of_forall hBd)

end IsotropicDrift.Construction

end

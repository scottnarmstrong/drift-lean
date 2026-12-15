/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.FormEnergy
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import PDEFoundation.Sobolev.Ch4.H10
import IsotropicDrift.Foundations.DirichletCore.WeightedSobolev
import IsotropicDrift.Foundations.DirichletCore.DriftCutoffEnergy
public import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# The Sobolev inequality for the cut-off difference

The paper, Section 15.
For the cutoff `ψ` of the exceptional cover, the product `w = ψ z` of a zero-trace function
vanishes on every piece that meets the cover, so the weighted Sobolev inequality (e.end.sob)
bounds `‖w‖_{L^{q̄}}` and `‖w‖_{L²}` by `‖σ^{1/2}∇w‖ ≤ A + 2Y`.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.DirichletCore
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletDrift

private theorem fillBalls_mono_of_nonneg {d : ℕ} {H : Set (Label d)}
    (hrad : ∀ β ∈ H, 0 ≤ cRad d * β.radius) {a b : ℝ} (hab : a ≤ b) :
    fillBalls H a ⊆ fillBalls H b := by
  intro x hx
  simp only [fillBalls, mem_iUnion] at hx ⊢
  obtain ⟨β, hβ, hx⟩ := hx
  exact ⟨β, hβ, lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hab (hrad β hβ))⟩

/-- The expanded radii of an admissible hierarchy are nonnegative. -/
theorem hierarchy_radius_nonneg {d : ℕ} {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy p.S n H) : ∀ β ∈ H, 0 ≤ cRad d * β.radius := fun β hβ => by
  have hcr : (2 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  exact mul_nonneg (by linarith only [hcr]) (hH.1.1 β hβ).1.le

/-- The cutoff gradient vanishes on the plateau balls, so the off-plateau coefficient bounds
hold wherever the cutoff has a nonzero gradient. -/
theorem cutoff_grad_off_plateaux {d : ℕ} {U : Set (Vec d)} {c : Vec d → Mat d} {ψ : Vec d → ℝ}
    {H : Set (Label d)} (hrad : ∀ β ∈ H, 0 ≤ cRad d * β.radius)
    (hgrad : ∀ x ∈ fillBalls H 3.6, classicalGradient ψ x = 0)
    (hOff : ∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2)
    (hU : IsOpen U) :
    ∀ᵐ x ∂volume.restrict U, classicalGradient ψ x ≠ 0 →
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (c x) v) ≤ 3 * formMagnitude (symmPart (c x)) v) ∧
        ∀ v : Vec d, vecEuclideanNorm (matVecMul (symmPart (c x)) v) ≤ 2 * vecEuclideanNorm v := by
  have hPo : IsOpen (fillBalls H 3.20) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hOut : ∀ᵐ x ∂volume.restrict U, x ∈ U \ fillBalls H 3.20 →
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hU.measurableSet.diff hPo.measurableSet)).mp hOff)
  filter_upwards [hOut, ae_restrict_mem hU.measurableSet] with x ho hx hne
  have hnot : x ∉ fillBalls H 3.20 := fun hp => hne (hgrad x (fillBalls_mono_of_nonneg hrad (by norm_num) hp))
  obtain ⟨h1, h2⟩ := ho ⟨hx, hnot⟩
  exact ⟨fun v => (le_add_of_nonneg_left (vecEuclideanNorm_nonneg _)).trans (h1 v), h2⟩

/-- The two Sobolev bounds of e.end.sob for the cut-off difference `w = ψ z`, in terms of
`A = ‖ψ σ^{1/2}∇z‖` and `Y = ‖z∇ψ‖`. Here `Z` is the set whose components the cutoff kills and
the coefficient floor is only needed off `Z`. -/
theorem exists_cutoff_sobolev_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      (xU : Vec d) {R : ℝ}, 0 < R →
      let U := cube xU R
      IsAdmissibleHierarchy p.S n H →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ {r M L : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M → L ^ 2 * r ≤ R →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      ∀ {Z : Set (Vec d)},
      (∀ᵐ x ∂volume.restrict (U \ Z), ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ (z : H10Function U) {ψ : Vec d → ℝ} {Lψ : ℝ} (hLψ : 0 ≤ Lψ) (hψ : EucLip Lψ ψ)
        (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1),
      (∀ x ∈ fillBalls H 3.6, classicalGradient ψ x = 0) →
      (∀ x ∈ fillBalls H 3.6,
        ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) Z → ψ x = 0) →
      let w := mulLipOfH10 (PoincareForms.isOpen_cube xU R) z hψ hLψ (M := 1)
        (fun x => (abs_of_nonneg (hRange x).1).trans_le (hRange x).2)
      let A := (eLpNorm (fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)) 2
        (volume.restrict U)).toReal
      let Y := (eLpNorm (fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x)) 2
        (volume.restrict U)).toReal
      (eLpNorm w.toFun 2 (volume.restrict U)).toReal ≤ C * M * R * (A + 2 * Y) ∧
      (eLpNorm w.toFun (testExponent d) (volume.restrict U)).toReal ≤
        C * M * Real.sqrt R * (A + 2 * Y) := by
  obtain ⟨Cs, hCs, hS⟩ := exists_weighted_cutFill_sobolev d hd
  refine ⟨Cs, hCs, ?_⟩
  intro p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk hscale
    c k B hk₀ hc hOff Z hFloor z ψ Lψ hLψ hψ hRange hgrad hpiece w A Y
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hMn := zero_le_one.trans hM
  have hradNN := hierarchy_radius_nonneg hH
  have hOffψ := cutoff_grad_off_plateaux hradNN hgrad hOff hU
  obtain ⟨_, _, hnorm, _⟩ := drift_cutoff_energy_bounds hU hc hk₀ z hLψ hψ hRange hOffψ
  let a := fun x => formMagnitude (symmPart (c x)) (w.grad x)
  have ha : MemLp a 2 (volume.restrict U) :=
    (memLp_formMagnitude_energy hc hk₀.le w.gradMemL2).1
  have hwoff : ∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
      vecEuclideanNorm (w.grad x) ≤ 3 * |a x| := by
    filter_upwards [hOff] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_right (vecEuclideanNorm_nonneg _)).trans (hx.1 _)
  have hfl : ∀ᵐ x ∂volume.restrict (U \ Z), vecEuclideanNorm (w.grad x) ≤ L * |a x| := by
    filter_upwards [hFloor] with x hx
    rw [abs_of_nonneg (show 0 ≤ a x from Real.sqrt_nonneg _)]
    exact hx _
  have hP6 : IsOpen (fillBalls H 3.6) := isOpen_biUnion fun β _ => isOpen_eBall β.center _
  have hvan : ∀ x ∈ fillBalls H 3.6 ∩ U,
      ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) Z →
      w.toFun =ᵐ[volume.restrict (U ∩ connectedComponentIn (fillBalls H 3.6) x)] 0 := by
    intro x hx hnd
    have hy : ∀ᵐ y ∂volume.restrict (U ∩ connectedComponentIn (fillBalls H 3.6) x),
        y ∈ connectedComponentIn (fillBalls H 3.6) x :=
      ae_restrict_of_forall_mem (hU.measurableSet.inter
        (hP6.connectedComponentIn (x := x)).measurableSet) fun y hy => hy.2
    filter_upwards [hy] with y hy
    have hyP : y ∈ fillBalls H 3.6 := connectedComponentIn_subset _ _ hy
    have hcomp := connectedComponentIn_eq hy
    have hnd' : ¬Disjoint (connectedComponentIn (fillBalls H 3.6) y) Z := by
      rw [← hcomp]; exact hnd
    change ψ y * z.toFun y = 0
    rw [hpiece y hyP hnd', zero_mul]
  obtain ⟨h₂, hq⟩ := hS xU hR hH hAb hg hg' hgap hfill hStanding w Z hvan hr hrad hM hL hk hscale
    ha.aestronglyMeasurable hwoff hfl
  have hfa : eLpNorm a 2 (volume.restrict U) ≠ ⊤ := ha.eLpNorm_ne_top
  have hqfin : eLpNorm w.toFun (testExponent d) (volume.restrict U) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfa) hq
  have hCM : 0 ≤ Cs * M * Real.sqrt R := by positivity
  have hW : (eLpNorm w.toFun (testExponent d) (volume.restrict U)).toReal ≤
      Cs * M * Real.sqrt R * (eLpNorm a 2 (volume.restrict U)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfa) hq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM] at h
  have hW₂ : (eLpNorm w.toFun 2 (volume.restrict U)).toReal ≤
      Real.sqrt R * (eLpNorm w.toFun (testExponent d) (volume.restrict U)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqfin) h₂
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
  have hW' := hW.trans (mul_le_mul_of_nonneg_left hnorm hCM)
  refine ⟨?_, hW'⟩
  calc _ ≤ _ := hW₂
    _ ≤ Real.sqrt R * (Cs * M * Real.sqrt R * (A + 2 * Y)) :=
      mul_le_mul_of_nonneg_left hW' (Real.sqrt_nonneg _)
    _ = Cs * M * (Real.sqrt R * Real.sqrt R) * (A + 2 * Y) := by ring
    _ = _ := by rw [hsq]

end IsotropicDrift.Foundations.DirichletDrift

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ReflectedPairing
public import IsotropicDrift.Foundations.Neumann.ReflectionData
public import PDEFoundation.PDE.WeakDivergenceForm

/-!
# The interior weak equation of the even reflection

The full Neumann test identity on the physical side implies the
interior divergence-form equation across either spherical wall.
This is the input to the perturbative Calderón–Zygmund estimate
for Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {r a : ℝ} {b : Bool}

private theorem setIntegral_collar_split {g v w : Vec d → ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (sphereCollar r a) volume)
    (hV : EqOn g v (signedSphereSide b r a true)) (hW : EqOn g w (signedSphereSide b r a false)) :
    (∫ x in sphereCollar r a, g x) =
      (∫ x in signedSphereSide b r a true, v x) +
        ∫ x in signedSphereSide b r a false, w x := by
  let V := signedSphereSide (d := d) b r a true
  let W := signedSphereSide (d := d) b r a false
  have he := volumeOn_sphereCollar_eq_add (d := d) hr a b
  change Integrable g (volumeOn (sphereCollar r a)) at hg
  rw [he] at hg
  have hv : Integrable g (volumeOn V) :=
    hg.mono_measure (Measure.le_add_right le_rfl)
  have hw : Integrable g (volumeOn W) :=
    hg.mono_measure (Measure.le_add_left le_rfl)
  change (∫ x, g x ∂volumeOn (sphereCollar r a)) = _
  rw [he, integral_add_measure hv hw]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun (isOpen_signedSphereSide b r a true).measurableSet hV)
    (setIntegral_congr_fun (isOpen_signedSphereSide b r a false).measurableSet hW)

private theorem not_mem_otherSide {x : Vec d} {s : Bool} (hx : x ∈ signedSphereSide b r a s) :
    x ∉ signedSphereSide b r a (!s) := by
  have h := disjoint_signedSphereSides (d := d) b r a
  cases s
  · exact fun hw => Set.disjoint_left.mp h hw hx
  · exact Set.disjoint_left.mp h hx

private theorem exists_reflected_w1p_at_exponent
    (hd : 0 < d) (ha : 0 < a) (har : a < r) (b : Bool) {p : ℝ} (hp : 1 ≤ p)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p = q)
    (u : W1pFunction (signedSphereSide (d := d) b r a true) q) :
    ∃ v : W1pFunction (sphereCollar r a) q,
      EqOn v.toFun u.toFun (signedSphereSide b r a true) ∧
      EqOn v.grad u.grad (signedSphereSide b r a true) ∧
      EqOn v.toFun (u.toFun ∘ sphereInversion r) (signedSphereSide b r a false) ∧
      EqOn v.grad (pullbackGradient (sphereInversion r) u.grad) (signedSphereSide b r a false) := by
  subst q
  exact exists_w1p_reflected_across_sphere hd ha har b hp u

/-- Reflection turns the weak Neumann problem into an interior equation
with the reflected scalar coefficient, source, and flux. The reflected
function agrees with the original on the physical side. -/
theorem IsWeakSolution.exists_reflected_equation (hd : 2 ≤ d)
    (ha : 0 < a) (har : a < r) (b : Bool) {Ω : Set (Vec d)}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hside : signedSphereSide b r a true = Ω ∩ sphereCollar r a)
    {u : H1Function Ω} {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : IsWeakSolution u f F) :
    ∃ w : H1Function (sphereCollar r a),
      EqOn w.toFun u.toFun (signedSphereSide b r a true) ∧
      EqOn w.grad u.grad (signedSphereSide b r a true) ∧
      IsWeakDivergenceFormSolutionOn (reflectedCoeff d r a b) (sphereCollar r a)
        w (reflectedSource r a b f) (-reflectedFlux r a b F) := by
  let U := sphereCollar (d := d) r a
  let V := signedSphereSide (d := d) b r a true
  let W := signedSphereSide (d := d) b r a false
  let k := fun x : Vec d => (inversionFactor r x) ^ (d - 2)
  have hV : V ⊆ Ω := by
    change signedSphereSide b r a true ⊆ Ω
    rw [hside]
    exact inter_subset_left
  let v := u.restrict (isOpen_signedSphereSide b r a true) hV
  obtain ⟨z, hzV, hzG, _, hzG'⟩ := exists_reflected_w1p_at_exponent
    (by omega : 0 < d) ha har b (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : ENNReal.ofReal (2 : ℝ) = 2) v.toW1pFunction
  let w := z.toH1Function
  have hVf : EqOn w.toFun u.toFun V := hzV
  have hVg : EqOn w.grad u.grad V := hzG
  have hWg : EqOn w.grad (pullbackGradient (sphereInversion r) u.grad) W := hzG'
  refine ⟨w, hVf, hVg, fun φ => ?_⟩
  have hD : DivergenceFormL2DataOn (reflectedCoeff d r a b) U w
      (reflectedSource r a b f) (-reflectedFlux r a b F) :=
    ⟨gradMemLpOn_reflectedCoeff_mulVec (b := b) ha w.gradMemL2,
      memLp_reflectedSource ha har (memLpOn_mono hV hu.1),
      fun i => by
        change MemLpOn U 2 (-(fun x => reflectedFlux r a b F x i))
        exact ((gradMemLpOn_reflectedFlux ha har (gradMemLpOn_mono hV hu.2.1)) i).neg⟩
  have hT := hD.testable φ
  refine ⟨hT, ?_⟩
  have hr := ha.trans har
  have hGrad := setIntegral_collar_split (b := b) hr hT.flux_integrable
    (v := fun x => vecDot (u.grad x) (classicalGradient φ.toFun x))
    (w := fun x => vecDot (k x • pullbackGradient (sphereInversion r) u.grad x)
      (classicalGradient φ.toFun x))
    (by
      intro x hx
      dsimp only
      rw [matVecMul_reflectedCoeff, reflectedWeight_of_true hx, one_smul, hVg hx]
      rfl)
    (by
      intro x hx
      dsimp only
      rw [matVecMul_reflectedCoeff, reflectedWeight_of_false hx, hWg hx]
      rfl)
  have hSource := setIntegral_collar_split (b := b) hr hT.source_integrable
    (v := fun x => f x * φ x)
    (w := fun x => (inversionFactor r x) ^ d * f (sphereInversion r x) * φ x)
    (by
      intro x hx
      have hOther : x ∉ signedSphereSide b r a false := not_mem_otherSide (s := true) hx
      simp only [reflectedSource, Pi.add_apply, indicator_of_mem hx,
        indicator_of_notMem hOther, add_zero])
    (by
      intro x hx
      have hOther : x ∉ signedSphereSide b r a true := not_mem_otherSide (s := false) hx
      simp only [reflectedSource, Pi.add_apply, indicator_of_mem hx,
        indicator_of_notMem hOther, zero_add])
  have hFlux := setIntegral_collar_split (b := b) hr hT.forcing_integrable
    (v := fun x => vecDot (-(F x)) (φ.grad x))
    (w := fun x => vecDot (-(k x • pullbackGradient (sphereInversion r) F x)) (φ.grad x))
    (by
      intro x hx
      have hOther : x ∉ signedSphereSide b r a false := not_mem_otherSide (s := true) hx
      simp only [reflectedFlux, Pi.neg_apply, Pi.add_apply, indicator_of_mem hx,
        indicator_of_notMem hOther, add_zero])
    (by
      intro x hx
      have hOther : x ∉ signedSphereSide b r a true := not_mem_otherSide (s := false) hx
      simp only [k, reflectedFlux, Pi.neg_apply, Pi.add_apply, indicator_of_mem hx,
        indicator_of_notMem hOther, zero_add])
  have hNeg (X Y : Vec d) : vecDot (-X) Y = -(vecDot X Y) := by
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hGrad, hSource, hFlux]
  simp only [hNeg, integral_neg, ← neg_add, sub_neg_eq_add]
  exact hu.reflected_pairing_on_sphereCollar hd ha har b ho hb hside φ.contDiff φ.tsupport_subset

end IsotropicDrift.Foundations.Neumann

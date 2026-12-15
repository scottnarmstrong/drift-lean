/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.InversionTest
public import IsotropicDrift.Foundations.Neumann.Energy
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.H1.Smooth

/-!
# Reflected Neumann tests

Testing with a collar test plus its inversion yields the reflected
weak pairing at either spherical wall. This is the boundary-to-interior
test conversion needed in Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {Ω V U : Set (Vec d)}

private theorem dot_add_right (X Y Z : Vec d) : vecDot X (Y + Z) = vecDot X Y + vecDot X Z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem gradient_eq_zero_off_tsupport {g : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport g) :
    classicalGradient g x = 0 := by
  funext i
  exact TraceLane.fderiv_eq_zero_of_notMem_tsupport hx i

private theorem restrict_scalar_pair (ho : IsOpen Ω) (hV : V = Ω ∩ U)
    {f g : Vec d → ℝ} (hg : tsupport g ⊆ U) :
    (∫ x in Ω, f x * g x) = ∫ x in V, f x * g x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet (hV ▸ inter_subset_left)
  intro x hx
  have hx' : x ∉ tsupport g := fun h => hx.2 (hV ▸ ⟨hx.1, hg h⟩)
  change f x * g x = 0
  rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

private theorem restrict_gradient_pair (ho : IsOpen Ω) (hV : V = Ω ∩ U)
    (F : Vec d → Vec d) {g : Vec d → ℝ} (hg : tsupport g ⊆ U) :
    (∫ x in Ω, vecDot (F x) (classicalGradient g x)) =
      ∫ x in V, vecDot (F x) (classicalGradient g x) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet (hV ▸ inter_subset_left)
  intro x hx
  have hx' : x ∉ tsupport g := fun h => hx.2 (hV ▸ ⟨hx.1, hg h⟩)
  change vecDot (F x) (classicalGradient g x) = 0
  rw [gradient_eq_zero_off_tsupport hx']
  simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem exists_side_radii {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool) :
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧
      signedSphereSide (d := d) b r a true = roundAnnulus 0 l h ∧
      signedSphereSide (d := d) b r a false = roundAnnulus 0 (r ^ 2 / h) (r ^ 2 / l) := by
  have hr := ha.trans har
  have hrr : r ^ 2 / r = r := by field_simp
  have hra : r ^ 2 / (r ^ 2 / a) = a := by field_simp
  rw [signedSphereSide_true ha har, signedSphereSide_false ha har]
  cases b
  · exact ⟨r, r ^ 2 / a, hr, by positivity, rfl, by simp only [Bool.false_eq_true, ite_false, hra, hrr]⟩
  · exact ⟨a, r, ha, hr, rfl, by simp only [ite_true, hrr]⟩

private theorem weak_pairing_grad_sum (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hV : V = Ω ∩ U) (F : Vec d → Vec d) (hF : GradMemLpOn Ω 2 F)
    {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsφ : tsupport φ ⊆ U) (hsψ : tsupport ψ ⊆ U) :
    (∫ x in Ω, vecDot (F x) (classicalGradient (φ + ψ) x)) =
      (∫ x in V, vecDot (F x) (classicalGradient φ x)) +
        ∫ x in V, vecDot (F x) (classicalGradient ψ x) := by
  let v (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :=
    H1Function.ofContDiffOnIsSobolevRegularDomain
      ⟨ho.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hb⟩
      (hg.of_le (by simp) : ContDiff ℝ 1 g)
  simp only [TraceLane.classicalGradient_add_of_contDiff hφ hψ, Pi.add_apply, dot_add_right]
  have hI (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
      IntegrableOn (fun x => vecDot (F x) (classicalGradient g x)) Ω volume :=
    integrableOn_vecDot_of_memVectorL2On hF (v g hg).gradMemL2
  rw [integral_add (hI φ hφ) (hI ψ hψ), restrict_gradient_pair ho hV F hsφ,
    restrict_gradient_pair ho hV F hsψ]

private theorem weak_pairing_value_sum (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hV : V = Ω ∩ U) (f : Vec d → ℝ) (hf : MemL2On Ω f)
    {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsφ : tsupport φ ⊆ U) (hsψ : tsupport ψ ⊆ U) :
    (∫ x in Ω, f x * (φ + ψ) x) = (∫ x in V, f x * φ x) + ∫ x in V, f x * ψ x := by
  let v (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :=
    H1Function.ofContDiffOnIsSobolevRegularDomain
      ⟨ho.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hb⟩
      (hg.of_le (by simp) : ContDiff ℝ 1 g)
  simp only [Pi.add_apply, mul_add]
  have hI (g : Vec d → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
      IntegrableOn (fun x => f x * g x) Ω volume :=
    integrableOn_mul_of_memL2On hf (v g hg).memL2
  rw [integral_add (hI φ hφ) (hI ψ hψ), restrict_scalar_pair ho hV hsφ, restrict_scalar_pair ho hV hsψ]

/-- The reflected weak Neumann pairing on the two open halves of a
spherical collar. The physical domain agrees with the chosen half
of the collar. The only tests are smooth and supported in the full collar. -/
theorem IsWeakSolution.reflected_pairing_on_sphereCollar (hd : 2 ≤ d)
    {r a : ℝ} (ha : 0 < a) (har : a < r) (b : Bool)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hside : signedSphereSide b r a true = Ω ∩ sphereCollar r a)
    {u : H1Function Ω} {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : IsWeakSolution u f F)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ sphereCollar r a) :
    let V := signedSphereSide (d := d) b r a true
    let W := signedSphereSide (d := d) b r a false
    let k := fun x => (inversionFactor r x) ^ (d - 2)
    (∫ x in V, vecDot (u.grad x) (classicalGradient φ x)) +
      (∫ x in W, vecDot (k x • pullbackGradient (sphereInversion r) u.grad x)
        (classicalGradient φ x)) =
      ((∫ x in V, f x * φ x) + ∫ x in W, (inversionFactor r x) ^ d * f (sphereInversion r x) * φ x) +
        ((∫ x in V, vecDot (F x) (classicalGradient φ x)) +
          ∫ x in W, vecDot (k x • pullbackGradient (sphereInversion r) F x)
            (classicalGradient φ x)) := by
  let V := signedSphereSide (d := d) b r a true
  let W := signedSphereSide (d := d) b r a false
  let ψ := φ ∘ sphereInversion r
  have hr := ha.trans har
  have hψ := contDiff_comp_sphereInversion_of_tsupport_subset hr.ne' ha hφ hs
  have hψs := tsupport_comp_sphereInversion_subset hr.ne' ha hs
  let v : H1Function Ω := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨ho.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hb⟩
    ((hφ.add hψ).of_le (by simp) : ContDiff ℝ 1 (φ + ψ))
  have hsV (G : Vec d → Vec d) :
      (∫ x in V, vecDot (G x) (classicalGradient ψ x)) =
        ∫ x in W, vecDot ((inversionFactor r x) ^ (d - 2) •
          pullbackGradient (sphereInversion r) G x) (classicalGradient φ x) := by
    obtain ⟨l, h, hl, hh, hV, hW⟩ := exists_side_radii (d := d) ha har b
    change V = roundAnnulus 0 l h at hV
    change W = roundAnnulus 0 (r^2/h) (r^2/l) at hW
    rw [hV, hW, integral_reflected_gradient_pairing hd hr.ne' hl hh]
    have h₁ : ContDiffOn ℝ 1 (sphereInversion r) (roundAnnulus (0 : Vec d) l h) :=
      ((contDiffOn_sphereInversion r).of_le (by simp)).mono
        fun _ hx => ne_zero_of_mem_positive_shell hl hx
    apply setIntegral_congr_fun (isOpen_roundAnnulus 0 l h).measurableSet
    intro x hx
    exact congrArg (vecDot (G x)) (classicalGradient_comp_eqOn (isOpen_roundAnnulus 0 l h) h₁ hφ hx)
  have hscalar : (∫ x in V, f x * ψ x) =
      ∫ x in W, (inversionFactor r x) ^ d * f (sphereInversion r x) * φ x := by
    obtain ⟨l, h, hl, hh, hV, hW⟩ := exists_side_radii (d := d) ha har b
    change V = roundAnnulus 0 l h at hV
    change W = roundAnnulus 0 (r^2/h) (r^2/l) at hW
    rw [hV, hW, integral_reflected_scalar hr.ne' hl hh]
    rfl
  have hh := hu.2.2 v
  change (∫ x in Ω, vecDot (u.grad x) (classicalGradient (φ + ψ) x)) =
    (∫ x in Ω, f x * (φ + ψ) x) +
      ∫ x in Ω, vecDot (F x) (classicalGradient (φ + ψ) x) at hh
  rw [weak_pairing_grad_sum ho hb hside _ u.gradMemL2 hφ hψ hs hψs,
    weak_pairing_value_sum ho hb hside _ hu.1 hφ hψ hs hψs,
    weak_pairing_grad_sum ho hb hside _ hu.2.1 hφ hψ hs hψs,
    hsV, hscalar, hsV] at hh
  exact hh

end IsotropicDrift.Foundations.Neumann

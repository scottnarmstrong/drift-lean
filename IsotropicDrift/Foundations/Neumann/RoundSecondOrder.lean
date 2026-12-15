/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.RoundSecondOrderLocal

/-!
# Global second-order membership on balls and annuli

The finite open cover upgrades scalar Neumann solutions on round domains
to (W^{2,p}) at every finite (pge 2), including the exponents of the Neumann problem.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem hasScalarSobolevPatchAt_roundAnnulus_outer
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b)))
    {x : Vec d} (hx : vecEuclideanNorm x = b) :
    HasScalarSobolevPatchAt u (ENNReal.ofReal p) x := by
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  refine hu.hasScalarSobolevPatchAt_of_sphere_wall hd (isOpen_roundAnnulus ..) hbound
    hp hf hb hab (lt_add_one b) true (fun r hr har hrb _ => ?_) hx
  rw [signedSphereSide_true hr hrb]
  ext y
  change (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ↔ _
  change _ ↔ (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ∧
    (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b ^ 2 / r)
  have hrec : b < b ^ 2 / r := (lt_div_iff₀ hr).2 (by
    nlinarith only [mul_lt_mul_of_pos_left hrb hb])
  exact ⟨fun h => ⟨⟨har.trans h.1, h.2⟩, h.1, h.2.trans hrec⟩,
    fun h => ⟨h.2.1, h.1.2⟩⟩

private theorem hasScalarSobolevPatchAt_roundAnnulus_inner
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b)))
    {x : Vec d} (hx : vecEuclideanNorm x = a) :
    HasScalarSobolevPatchAt u (ENNReal.ofReal p) x := by
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  refine hu.hasScalarSobolevPatchAt_of_sphere_wall hd (isOpen_roundAnnulus ..) hbound
    hp hf ha ha hab false (fun r hr _ hra htop => ?_) hx
  rw [signedSphereSide_true hr hra]
  ext y
  change (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < a ^ 2 / r) ↔ _
  change _ ↔ (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ∧
    (r < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < a ^ 2 / r)
  exact ⟨fun h => ⟨⟨h.1, h.2.trans htop⟩, hra.trans h.1, h.2⟩,
    fun h => ⟨h.1.1, h.2.2⟩⟩

private theorem hasScalarSobolevPatchAt_roundAnnulus_closure (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b)))
    {x : Vec d} (hx : x ∈ closure (roundAnnulus 0 a b : Set (Vec d))) :
    HasScalarSobolevPatchAt u (ENNReal.ofReal p) x := by
  let Ω := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen Ω := isOpen_roundAnnulus ..
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  have hclosed : closure Ω ⊆ Set.preimage vecEuclideanNorm (Icc a b) := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_vecEuclideanNorm)
    intro x hx
    change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < b at hx
    rw [sub_zero] at hx
    exact ⟨hx.1.le, hx.2.le⟩
  have hn : vecEuclideanNorm x ∈ Icc a b := hclosed hx
  rcases hn.1.eq_or_lt with hlow | hlow
  · exact hasScalarSobolevPatchAt_roundAnnulus_inner hd ha hab hu hp hf hlow.symm
  rcases hn.2.eq_or_lt with hhigh | hhigh
  · exact hasScalarSobolevPatchAt_roundAnnulus_outer hd ha hab hu hp hf hhigh
  · have hx' : x ∈ Ω := by
      change a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < b
      rw [sub_zero]
      exact ⟨hlow, hhigh⟩
    exact hu.hasScalarSobolevPatchAt_of_mem hd ho hbound hp hf hx'

/-- A scalar Neumann source on the centered annulus gives the Sobolev
conjugate exponent of integrability for the gradient, including the
(5/2) datum exponent of the Neumann problem. -/
theorem IsWeakSolution.gradMemLpOn_sobolevConjugate_roundAnnulus_zero (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p) (hpd : p < d)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b))) :
    GradMemLpOn (roundAnnulus 0 a b) (ENNReal.ofReal (sobolevConjugate d p)) u.grad := by
  let Ω := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen Ω := isOpen_roundAnnulus ..
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  intro i
  apply memLpOn_of_local_on_closure ho hbound
  intro x hx
  exact exists_local_memLp_conjugate_of_coordinate_ball hd (by linarith) hpd
    ((hasScalarSobolevPatchAt_roundAnnulus_closure hd ha hab hu hp hf hx).coordinate i)

/-- For finite scalar (L^p) data, every first derivative of the energy
solution belongs to (W^{1,p}) on the whole centered annulus. -/
theorem IsWeakSolution.coordinate_memW1p_roundAnnulus_zero (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b))) (i : Fin d) :
    MemW1p (roundAnnulus 0 a b) (ENNReal.ofReal p) (fun y => u.grad y i) := by
  let Ω := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen Ω := isOpen_roundAnnulus ..
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  exact memW1p_of_local_on_closure ho hbound fun x hx =>
    exists_local_memW1p_of_coordinate_ball ho ((hasScalarSobolevPatchAt_roundAnnulus_closure hd ha hab hu hp hf hx).coordinate i)

/-- The scalar potential itself belongs to (W^{1,p}) on the annulus.
Together with the coordinate theorem this gives full (W^{2,p}) membership. -/
theorem IsWeakSolution.value_memW1p_roundAnnulus_zero (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : H1Function (roundAnnulus (0 : Vec d) a b)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (roundAnnulus 0 a b))) :
    MemW1p (roundAnnulus 0 a b) (ENNReal.ofReal p) u.toFun := by
  let Ω := roundAnnulus (0 : Vec d) a b
  have ho : IsOpen Ω := isOpen_roundAnnulus ..
  have hb := ha.trans hab
  have hbound := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d)
    hb).isBoundedDomain.isBounded.subset (roundAnnulus_subset_ball 0 a hb)
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  exact memW1p_of_local_on_closure ho hbound fun x hx =>
    exists_local_memW1p_of_coordinate_ball ho (hasScalarSobolevPatchAt_roundAnnulus_closure
      hd ha hab hu hp hf hx).value

/-- For finite scalar (L^p) data, every first derivative of the energy
solution belongs to (W^{1,p}) up to the outer wall of the round ball. -/
theorem IsWeakSolution.coordinate_memW1p_euclideanBall_zero (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    {u : H1Function (euclideanBall (0 : Vec d) r)} {f : Vec d → ℝ}
    (hu : IsWeakSolution u f 0) {p : ℝ} (hp : 2 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volumeOn (euclideanBall 0 r))) (i : Fin d) :
    MemW1p (euclideanBall 0 r) (ENNReal.ofReal p) (fun y => u.grad y i) := by
  let Ω := euclideanBall (0 : Vec d) r
  have ho : IsOpen Ω := isOpen_euclideanBall ..
  have hb := (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hr).isBoundedDomain.isBounded
  have hn : closure Ω ⊆ euclideanClosedBall (0 : Vec d) r :=
    closure_minimal (euclideanBall_subset_euclideanClosedBall _ _) (isClosed_euclideanClosedBall ..)
  let : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  refine memW1p_of_local_on_closure ho hb fun x hx => ?_
  apply exists_local_memW1p_of_coordinate_ball ho
  apply HasScalarSobolevPatchAt.coordinate (i := i)
  have hle := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr.le).mp (hn hx)
  rw [sub_zero] at hle
  rcases hle.eq_or_lt with hwall | hin
  · refine hu.hasScalarSobolevPatchAt_of_sphere_wall hd ho hb hp hf hr hr (lt_add_one r)
      true (fun a ha _ har _ => ?_) hwall
    rw [signedSphereSide_true ha har]
    ext y
    change (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < r) ↔ _
    change _ ↔ y ∈ euclideanBall 0 r ∧
      (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < r ^ 2 / a)
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    have hrec : r < r ^ 2 / a := (lt_div_iff₀ ha).2 (by
      nlinarith only [mul_lt_mul_of_pos_left har hr])
    exact ⟨fun h => ⟨h.2, h.1, h.2.trans hrec⟩, fun h => ⟨h.2.1, h.1⟩⟩
  · have hx' : x ∈ Ω := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
      (by simpa only [sub_zero] using hin)
    exact hu.hasScalarSobolevPatchAt_of_mem hd ho hb hp hf hx'

end IsotropicDrift.Foundations.Neumann

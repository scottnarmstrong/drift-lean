/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import PDEFoundation.Sobolev.Ch4.LipschitzWeak

/-!
# The weak gradient of an annular cutoff

The bound and annular support in Section 11.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

private theorem quotientDist_abs_sub_le (F : Set (Vec d × ℝ)) (x y z : Vec d) :
    |quotientDistBalls F x z - quotientDistBalls F y z| ≤ vecEuclideanNorm (x - y) := by
  have h (u v : Vec d) :
      quotientDistBalls F u z - quotientDistBalls F v z ≤ vecEuclideanNorm (u - v) := by
    apply sub_le_iff_le_add.mpr
    have hb := quotientDistBalls_le_prefix F u v z
    rw [vecEuclideanNorm_sub_comm v u] at hb
    split_ifs at hb with hc
    · exact hb.trans (add_le_add_left (vecEuclideanNorm_nonneg _) _)
    · exact hb
  exact abs_le.mpr ⟨
    by have hv := h y x; rw [vecEuclideanNorm_sub_comm y x] at hv; linarith only [hv],
    h x y⟩

/-- The clamped ramp of a quotient distance has Euclidean Lipschitz
constant equal to the inverse width of the ramp. -/
theorem ramp_quotientDist_eucLip (F : Set (Vec d × ℝ)) (z : Vec d) {a b : ℝ} (hab : a < b) :
    EucLip (b - a)⁻¹ (fun x => ramp a b (quotientDistBalls F x z)) := by
  let r := b - a
  have hr : 0 < r := sub_pos.mpr hab
  intro x y
  let u := (b - quotientDistBalls F x z) / r
  let v := (b - quotientDistBalls F y z) / r
  change |max 0 (min 1 u) - max 0 (min 1 v)| ≤ _
  have hm : |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |min 1 u - min 1 v| := by
    have h := abs_max_sub_max_le_max (0 : ℝ) (min 1 u) 0 (min 1 v)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 u - min 1 v))] at h
  have hn : |min 1 u - min 1 v| ≤ |u - v| := by
    have h := abs_min_sub_min_le_max (1 : ℝ) u 1 v
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (u - v))] at h
  have hu : u - v = (quotientDistBalls F y z - quotientDistBalls F x z) / r := by
    dsimp only [u, v]
    rw [← sub_div]
    congr 1
    ring
  refine (hm.trans hn).trans ?_
  rw [hu, abs_div, abs_of_pos hr, abs_sub_comm (quotientDistBalls F y z), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (quotientDist_abs_sub_le F x y z) (inv_nonneg.mpr hr.le)

private theorem annularRamp_eucLip (p : ConstructionParams d) (st : State d) {i : Label d}
    (hi : 0 < i.radius) : EucLip (5 / i.radius) (annularRamp p st i) := by
  unfold annularRamp
  have hw : 1.15 * i.radius < 1.37 * i.radius := by linarith only [hi]
  apply (ramp_quotientDist_eucLip _ _ hw).mono
  rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hw) hi]
  linarith only [hi]

private theorem annularRamp_eqOn_lower (p : ConstructionParams d) (st : State d)
    {i j : Label d} (hi : i ∈ oldRoots p st) (hij : i.generation < j.generation) :
    Set.EqOn (annularRamp p st j) (fun _ => annularRamp p st j i.center)
      (closedEBall i.center (1.62 * i.radius)) := by
  intro x hx
  have hrc : 0 ≤ i.radius := by
    have h := le_trans (vecEuclideanNorm_nonneg (x - i.center))
      (show vecEuclideanNorm (x - i.center) ≤ 1.62 * i.radius from hx)
    linarith only [h]
  have hy : i.center ∈ closedEBall i.center (1.62 * i.radius) := by
    change vecEuclideanNorm (i.center - i.center) ≤ _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity
  let F : Set (Vec d × ℝ) := {q | ∃ k ∈ oldRoots p st, k.generation < j.generation ∧
    q = (k.center, 1.62 * k.radius)}
  have h₁ := quotientDistBalls_le_prefix F x i.center j.center
  have h₂ := quotientDistBalls_le_prefix F i.center x j.center
  have hF : (i.center, 1.62 * i.radius) ∈ F := ⟨i, hi, hij, rfl⟩
  rw [ite_eq_left ⟨_, hF, hx, hy⟩, zero_add] at h₁
  rw [ite_eq_left ⟨_, hF, hy, hx⟩, zero_add] at h₂
  change ramp _ _ (quotientDistBalls F x j.center) = ramp _ _ (quotientDistBalls F i.center j.center)
  rw [le_antisymm h₁ h₂]

/-- The higher-generation factors in Section 11 are constant on the
ramp's support. Consequently the cutoff has the same slope bound as the ramp. -/
theorem lamAnn_eucLip_of_ramp_support (p : ConstructionParams d) (st : State d)
    {i : Label d} (hi : i ∈ oldRoots p st) (hr : 0 < i.radius)
    (hsupp : tsupport (annularRamp p st i) ⊆ eBall i.center (1.39 * i.radius)) :
    EucLip (5 / i.radius) (lamAnn p st i) ∧
      tsupport (lamAnn p st i) ⊆ eBall i.center (1.39 * i.radius) ∧
      Set.EqOn (lamAnn p st i) (fun _ => lamAnn p st i i.center)
        (eBall i.center (1.15 * i.radius)) := by
  let P (x : Vec d) := ∏ᶠ (j ∈ oldRoots p st) (_ : i.generation < j.generation),
    (1 - annularRamp p st j x)
  have hP (x : Vec d) : P x ∈ Icc (0 : ℝ) 1 := by
    have hmul (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
        a * b ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
    have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    apply finprod_induction (fun t => t ∈ Icc 0 1) hone hmul
    intro j
    apply finprod_induction (fun t => t ∈ Icc 0 1) hone hmul
    intro _
    apply finprod_induction (fun t => t ∈ Icc 0 1) hone hmul
    intro _
    have h := (annularRamp_continuous_and_mem_Icc p st j).2 x
    exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hPx (x : Vec d) (hx : x ∈ closedEBall i.center (1.62 * i.radius)) : P x = P i.center := by
    apply finprod_mem_congr rfl
    intro j _
    apply finprod_congr
    intro hj
    rw [annularRamp_eqOn_lower p st hi hj hx]
  have heq : lamAnn p st i = fun x => P i.center * annularRamp p st i x := by
    funext x
    change annularRamp p st i x * P x = _
    by_cases hx : x ∈ closedEBall i.center (1.62 * i.radius)
    · rw [hPx x hx, mul_comm]
    · have hz : annularRamp p st i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hx
          (show x ∈ closedEBall i.center (1.62 * i.radius) from
            (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hsupp hm).le.trans
              (by linarith only [hr])))
      rw [hz, zero_mul, mul_zero]
  have hsupport : tsupport (lamAnn p st i) ⊆ tsupport (annularRamp p st i) := by
    apply closure_mono
    intro x hx
    change lamAnn p st i x ≠ 0 at hx
    rw [heq] at hx
    exact fun hz => hx (by
      change P i.center * annularRamp p st i x = 0
      rw [hz, mul_zero])
  refine ⟨?_, hsupport.trans hsupp, ?_⟩
  · rw [heq]
    intro x y
    rw [← mul_sub, abs_mul, abs_of_nonneg (hP i.center).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hP i.center).2).trans
      (annularRamp_eucLip p st hr x y)
  · intro x hx
    have hc : i.center ∈ eBall i.center (1.15 * i.radius) := by
      change vecEuclideanNorm (i.center - i.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
    simp only [heq, annularRamp_eq_one p st hr hx, annularRamp_eq_one p st hr hc]

private theorem lamAnn_eqOn_lower (p : ConstructionParams d) (st : State d)
    {i j : Label d} (hj : j ∈ oldRoots p st) (hji : j.generation < i.generation) :
    Set.EqOn (lamAnn p st i) (fun _ => lamAnn p st i j.center)
      (closedEBall j.center (1.62 * j.radius)) := by
  intro x hx
  unfold lamAnn
  rw [annularRamp_eqOn_lower p st hj hji hx]
  congr 1
  apply finprod_mem_congr rfl
  intro k _
  apply finprod_congr
  intro hk
  rw [annularRamp_eqOn_lower p st hj (hji.trans hk) hx]

private theorem fderiv_gradient_norm_le_of_eucLip {L : ℝ} {f : Vec d → ℝ}
    (hL : 0 ≤ L) (hf : EucLip L f) (x : Vec d) :
    vecEuclideanNorm (fun i => fderiv ℝ f x (basisVec i)) ≤ L := by
  by_cases hx : DifferentiableAt ℝ f x
  · exact hf.vecEuclideanNorm_classicalGradient_le hL hx
  · rw [fderiv_zero_of_not_differentiableAt hx]
    change vecEuclideanNorm (0 : Vec d) ≤ L
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hL

/-- A Euclidean-Lipschitz function's locally integrable weak gradient agrees
a.e. with its coordinate Fréchet derivative. -/
theorem weak_gradient_ae_eq_fderiv_of_eucLip {L : ℝ} {f : Vec d → ℝ}
    (hL : 0 ≤ L) (hf : EucLip L f) {D : Vec d → Vec d} (hD : VecMemLp ⊤ univ D)
    (hgrad : HasWeakGradientOn univ f D) :
    ∀ᵐ x ∂volume, D x = fun j => fderiv ℝ f x (basisVec j) := by
  let v (x : Vec d) (j : Fin d) := fderiv ℝ f x (basisVec j)
  have hv (j : Fin d) : MemLp (fun x => v x j) ⊤ volume :=
    memLp_top_of_bound (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable _
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_vecEuclideanNorm (v x) j).trans
          (fderiv_gradient_norm_le_of_eucLip hL hf x)))
  have hEq (j : Fin d) : ∀ᵐ x ∂volume, D x j = v x j := by
    have h := HasWeakPartialDerivOn.ae_eq isOpen_univ
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hD j).locallyIntegrable le_top))
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (by rw [Measure.restrict_univ]; exact (hv j).locallyIntegrable le_top))
      (hgrad j) (hf.hasWeakPartialDerivOn_univ hL j)
    change _ =ᵐ[volume.restrict univ] _ at h
    rw [Measure.restrict_univ] at h
    exact h
  exact (ae_all_iff.mpr hEq).mono (fun _ hx => funext hx)

/-- The gradient bound in Section 11 holds a.e. for any weak
representative, with vanishing away from the stated annulus. -/
theorem lamAnn_weak_gradient_le_of_ramp_support (p : ConstructionParams d)
    (st : State d) {i : Label d} (hi : i ∈ oldRoots p st) (hr : 0 < i.radius)
    (hsupp : tsupport (annularRamp p st i) ⊆ eBall i.center (1.39 * i.radius))
    {D : Vec d → Vec d} (hD : VecMemLp ⊤ univ D)
    (hgrad : HasWeakGradientOn univ (lamAnn p st i) D) :
    ∀ᵐ x ∂volume, vecEuclideanNorm (D x) ≤ 5 / i.radius ∧
      ((x ∉ clearA i.center i.radius ∨ x ∈ eBall i.center (1.15 * i.radius) ∨
        ∃ j ∈ oldRoots p st, j.generation < i.generation ∧
          x ∈ eBall j.center (1.62 * j.radius)) → D x = 0) := by
  obtain ⟨hLip, hs, hconst⟩ := lamAnn_eucLip_of_ramp_support p st hi hr hsupp
  have hL : 0 ≤ 5 / i.radius := by positivity
  let v (x : Vec d) (j : Fin d) := fderiv ℝ (lamAnn p st i) x (basisVec j)
  filter_upwards [weak_gradient_ae_eq_fderiv_of_eucLip hL hLip hD hgrad] with x hx
  have hEqx : D x = v x := hx
  refine ⟨hEqx ▸ fderiv_gradient_norm_le_of_eucLip hL hLip x, ?_⟩
  intro hxloc
  have hinner (hxB : x ∈ eBall i.center (1.15 * i.radius)) :
      lamAnn p st i =ᶠ[𝓝 x] Function.const (Vec d) (lamAnn p st i i.center) := by
    have hB : IsOpen (eBall i.center (1.15 * i.radius)) :=
      isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    exact (hB.eventually_mem hxB).mono (fun _ hy => hconst hy)
  have hlocal : ∃ c : ℝ, lamAnn p st i =ᶠ[𝓝 x] Function.const (Vec d) c := by
    rcases hxloc with hxa | hxB | ⟨j, hj, hji, hxj⟩
    · by_cases hxi : vecEuclideanNorm (x - i.center) ≤ 1.10 * i.radius
      · exact ⟨_, hinner (hxi.trans_lt (by linarith only [hr]))⟩
      · have hxout : 1.60 * i.radius ≤ vecEuclideanNorm (x - i.center) := by
          by_contra hn
          exact hxa ⟨lt_of_not_ge hxi, lt_of_not_ge hn⟩
        have hxS : x ∉ tsupport (lamAnn p st i) := fun hm =>
          (not_lt_of_ge hxout) ((show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from
            hs hm).trans (by linarith only [hr]))
        have hclosed := (isClosed_tsupport (f := lamAnn p st i)).isOpen_compl
        exact ⟨0, (hclosed.eventually_mem hxS).mono fun _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    · exact ⟨_, hinner hxB⟩
    · have hopen : IsOpen (eBall j.center (1.62 * j.radius)) :=
        isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
      refine ⟨_, (hopen.eventually_mem hxj).mono fun y hy => lamAnn_eqOn_lower p st hj hji ?_⟩
      exact show y ∈ closedEBall j.center (1.62 * j.radius) from
        (show vecEuclideanNorm (y - j.center) < 1.62 * j.radius from hy).le
  obtain ⟨c, hc⟩ := hlocal
  rw [hEqx]
  funext j
  change fderiv ℝ (lamAnn p st i) x (basisVec j) = 0
  rw [hc.fderiv_eq, fderiv_const]
  rfl

end IsotropicDrift.Construction

end

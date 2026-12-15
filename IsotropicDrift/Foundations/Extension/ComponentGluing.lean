/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentLinear
public import IsotropicDrift.Foundations.Extension.ComponentGradient
public import IsotropicDrift.Foundations.Extension.ExteriorSobolev

/-!
# Weak gradient across the component wall

Section 4 of an earlier version. The smooth-data reflected interpolant
has the original boundary values. Glue its classical exterior gradient
to the input gradient on the component using the gluing lemma.
-/

public section

open MeasureTheory Set PDE PDE.Gehring Filter Function
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

private theorem ae_mem_union_of_frontier_null {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    (hfront : volume (frontier V) = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V ∪ (closure V)ᶜ := by
  have h := (compl_mem_ae_iff (μ := (volume : Measure (Vec d)))).mpr hfront
  filter_upwards [h] with x hx
  by_cases hmem : x ∈ V
  · exact Or.inl hmem
  · exact Or.inr fun hc => hx (hV.frontier_eq.symm ▸ ⟨hc, hmem⟩)

/-- The gradient representative of the reflected component formula is
the classical derivative outside the component and the original weak
gradient on the component. -/
@[expose] noncomputable def reflectedGradient {d : ℕ} {V : Set (Vec d)}
    (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) (b : ℝ)
    (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)
    (u : Vec d → ℝ) (Du : Vec d → Vec d) (x : Vec d) : Vec d := by
  classical
  exact if x ∈ closure V then Du x else classicalGradient (reflectedExtend WI WE b R u) x

/-- For compact smooth data, the reflected formula has the stated
weak gradient on the whole space. -/
theorem hasWeakGradientOn_reflectedExtend_of_contDiff {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) (hne : V.Nonempty) (hfront : volume (frontier V) = 0)
    (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4) {b : ℝ} (hb : 0 < b)
    (R : {i : WE.ι // 24 * WE.side i ≤ b} → WI.ι)
    (href : ∀ i, WI.side (R i) ≤ 4 * WE.side i.1 ∧
      dist (WE.center i.1) (WI.center (R i)) ≤ 13 * WE.side i.1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hv : MemLp (reflectedExtend WI WE b R φ) p (volumeOn (closure V)ᶜ))
    (hg : GradMemLpOn (closure V)ᶜ p (classicalGradient (reflectedExtend WI WE b R φ))) :
    HasWeakGradientOn univ (reflectedExtend WI WE b R φ)
      (reflectedGradient WI WE b R φ (classicalGradient φ)) := by
  let f := reflectedExtend WI WE b R φ
  let E := (closure V)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hwE : HasWeakGradientOn E f (classicalGradient f) := by
    apply hasWeakGradientOn_of_locally_lipschitz hE
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (hv.locallyIntegrable (Fact.out : 1 ≤ p))
    · intro i
      exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg i).locallyIntegrable (Fact.out : 1 ≤ p))
    · intro x hx
      exact exists_lipschitzOnWith_reflectedExtend_near WI WE b R φ hne hx
  let lift := W1pFunction.ofContDiff (U := (univ : Set (Vec d))) isOpen_univ hφ hφc p
  let parts : Bool → Set (Vec d) := fun i => cond i E V
  have hparts (i : Bool) : IsOpen (parts i) := by cases i; exact hV; exact hE
  have hdisj : Pairwise (Disjoint on parts) := by
    have hVE : Disjoint V E := disjoint_left.mpr fun _ hx hxE => hxE (subset_closure hx)
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hVE
    · exact hVE.symm
    · exact (hij rfl).elim
  let w : (i : Bool) → W1pFunction (parts i) p := by
    intro i
    cases i
    · exact lift.restrict hV (subset_univ _)
    · exact ⟨f, classicalGradient f, hv, hg, hwE⟩
  obtain ⟨z, hz⟩ := Gluing.exists_w1p_glued_of_frontier_tendsto hp isOpen_univ
    parts hparts (fun _ => subset_univ _) hdisj w lift (by
      intro i x hx
      cases i
      · change Tendsto (fun y => φ y - φ y) _ _
        simp only [sub_self, tendsto_const_nhds]
      · have hxf : x ∈ frontier E := hx.2
        have hxV : x ∈ closure V := by
          rw [hE.frontier_eq] at hxf
          exact not_not.mp hxf.2
        have hcont := continuousAt_reflectedExtend_of_mem_closure WI WE b R hb hne hxV
          hφ.continuous href
        have hval := reflectedExtend_eq WI WE b R (u := φ) hxV
        change Tendsto (fun y => f y - φ y) (𝓝[E] x) (𝓝 0)
        have he : f x - φ x = 0 := sub_eq_zero.mpr hval
        rw [← he]
        exact (hcont.sub hφ.continuous.continuousAt).continuousWithinAt)
  let G := reflectedGradient WI WE b R φ (classicalGradient φ)
  have hzV : EqOn z.toFun φ V ∧ EqOn z.grad (classicalGradient φ) V := hz false
  have hzE : EqOn z.toFun f E ∧ EqOn z.grad (classicalGradient f) E := hz true
  have hval : f =ᵐ[volumeOn (univ : Set (Vec d))] z.toFun := by
    rw [volumeOn, Measure.restrict_univ]
    filter_upwards [ae_mem_union_of_frontier_null hV hfront] with x hx
    rcases hx with hx | hx
    · exact (reflectedExtend_eq WI WE b R (subset_closure hx)).trans (hzV.1 hx).symm
    · exact (hzE.1 hx).symm
  have hgrad : G =ᵐ[volumeOn (univ : Set (Vec d))] z.grad := by
    rw [volumeOn, Measure.restrict_univ]
    filter_upwards [ae_mem_union_of_frontier_null hV hfront] with x hx
    change reflectedGradient WI WE b R φ (classicalGradient φ) x = z.grad x
    rcases hx with hx | hx
    · rw [reflectedGradient, ite_eq_left (subset_closure hx)]
      exact (hzV.2 hx).symm
    · rw [reflectedGradient, ite_eq_right hx]
      exact (hzE.2 hx).symm
  intro i ψ hψ hψc hψs
  have h1 : (fun x => f x * fderiv ℝ ψ x (basisVec i)) =ᵐ[volumeOn (univ : Set (Vec d))]
      fun x => z.toFun x * fderiv ℝ ψ x (basisVec i) :=
    hval.mono fun _ hx => congrArg (· * _) hx
  have h2 : (fun x => G x i * ψ x) =ᵐ[volumeOn (univ : Set (Vec d))]
      fun x => z.grad x i * ψ x :=
    hgrad.mono fun _ hx => congrArg (fun y => y i * _) hx
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact z.hasWeakGradient i ψ hψ hψc hψs

end IsotropicDrift.Foundations.Extension

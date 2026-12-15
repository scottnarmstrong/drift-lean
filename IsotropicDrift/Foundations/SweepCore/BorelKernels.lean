/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundKernelScale
public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyValues
public import IsotropicDrift.Foundations.NeumannForms.InwardKernel
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import IsotropicDrift.Foundations.DeRham.BogovskiiPairing
public import IsotropicDrift.Foundations.SweepCore.BorelCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability of the homotopy and segment kernels

In Section 8 the ball homotopies of Section 8 and the segment
current of Section 8 are integrals of jointly Borel integrands in
the center, the radius, the density and the incoming field.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii NeumannForms DeRham

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {d : ℕ}

private theorem measurable_ray_integral {θ : A × Vec d → ℝ} (hθ : Measurable θ)
    {w : ℝ → ℝ} (hw : Measurable w) {p : B → A} (hp : Measurable p)
    {b e : B → Vec d} (hb : Measurable b) (he : Measurable e) :
    Measurable (fun q : B => ∫ v in Ioi (0 : ℝ), w v * θ (p q, b q + v • e q)) := by
  have hm : Measurable (fun s : B × ℝ => w s.2 * θ (p s.1, b s.1 + s.2 • e s.1)) :=
    (hw.comp measurable_snd).mul (hθ.comp ((hp.comp measurable_fst).prodMk
      ((hb.comp measurable_fst).add (measurable_snd.smul (he.comp measurable_fst)))))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

/-- The rescaled homotopy density of Section 8 is jointly measurable in
the center, the radius and the point. -/
theorem measurable_family_roundDensity {c : A → Vec d} {R : A → ℝ} (hc : Measurable c)
    (hR : Measurable R) :
    Measurable (fun q : A × Vec d =>
      scaledRoundDensity (c q.1) (R q.1) (NewtonGreen.radialMollifier (d := d) (1 / 8)) q.2) := by
  have hθ : Measurable (NewtonGreen.radialMollifier (d := d) (1 / 8)) :=
    (NewtonGreen.contDiff_radialMollifier d (1 / 8)).continuous.measurable
  have hR' : Measurable fun q : A × Vec d => R q.1 := hR.comp measurable_fst
  have hx : Measurable fun q : A × Vec d => (R q.1)⁻¹ • (q.2 - c q.1) :=
    hR'.inv.smul (measurable_snd.sub (hc.comp measurable_fst))
  exact (hR'.pow_const d).inv.mul (hθ.comp hx)

/-- The outward homotopy of Section 8 is jointly measurable. -/
theorem measurable_family_roundHomotopy {c : A → Vec d} {R : A → ℝ} (hc : Measurable c)
    (hR : Measurable R) {θ : A × Vec d → ℝ} (hθ : Measurable θ) {F : A × Vec d → Vec d}
    (hF : Measurable F) (i j : Fin d) :
    Measurable (fun q : A × Vec d => roundHomotopy (c q.1) (R q.1) (fun y => θ (q.1, y))
      (fun y => F (q.1, y)) q.2 i j) := by
  have hK (k : Fin d) : Measurable (fun s : (A × Vec d) × Vec d =>
      roundHomotopyKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 k) := by
    have hx : Measurable fun s : (A × Vec d) × Vec d => s.1.2 :=
      measurable_snd.comp measurable_fst
    have he : Measurable fun s : (A × Vec d) × Vec d => s.1.2 - s.2 := hx.sub measurable_snd
    have hw : Measurable fun v : ℝ => v * (1 + v) ^ (d - 2) :=
      measurable_id.mul ((measurable_const.add measurable_id).pow_const _)
    have h := measurable_ray_integral (B := (A × Vec d) × Vec d) hθ hw
      (measurable_fst.comp measurable_fst) hx he
    exact h.mul ((measurable_pi_apply k).comp he)
  have hFm (k : Fin d) : Measurable (fun s : (A × Vec d) × Vec d => F (s.1.1, s.2) k) :=
    (measurable_pi_apply k).comp (hF.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hS : MeasurableSet {s : (A × Vec d) × Vec d |
      s.2 ∈ euclideanBall (c s.1.1) (R s.1.1)} := by
    have hn : Measurable (fun x : Vec d => vecNormSq x) :=
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_apply k).mul (continuous_apply k)).measurable
    have ha : Measurable fun s : (A × Vec d) × Vec d => s.1.1 :=
      measurable_fst.comp measurable_fst
    exact measurableSet_lt (hn.comp (measurable_snd.sub (hc.comp ha)))
      ((hR.comp ha).pow_const 2)
  exact measurable_setIntegral_family (A := A × Vec d)
    (S := fun q => euclideanBall (c q.1) (R q.1)) hS
    (f := fun s => roundHomotopyKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 i * F (s.1.1, s.2) j -
      roundHomotopyKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 j * F (s.1.1, s.2) i)
    (((hK i).mul (hFm j)).sub ((hK j).mul (hFm i)))

/-- The inward homotopy of Section 8 is jointly measurable. -/
theorem measurable_family_inwardHomotopy {c : A → Vec d} {R : A → ℝ} (hc : Measurable c)
    (hR : Measurable R) {θ : A × Vec d → ℝ} (hθ : Measurable θ) {F : A × Vec d → Vec d}
    (hF : Measurable F) (i j : Fin d) :
    Measurable (fun q : A × Vec d => inwardHomotopy (c q.1) (R q.1) (fun y => θ (q.1, y))
      (fun y => F (q.1, y)) q.2 i j) := by
  have hK (k : Fin d) : Measurable (fun s : (A × Vec d) × Vec d =>
      inwardKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 k) := by
    have hx : Measurable fun s : (A × Vec d) × Vec d => s.1.2 :=
      measurable_snd.comp measurable_fst
    have hz : Measurable fun s : (A × Vec d) × Vec d => s.2 := measurable_snd
    have hw : Measurable fun v : ℝ => (1 + v) * v ^ (d - 2) :=
      (measurable_const.add measurable_id).mul (measurable_id.pow_const _)
    have h := measurable_ray_integral (B := (A × Vec d) × Vec d) hθ hw
      (measurable_fst.comp measurable_fst) hz (hz.sub hx)
    exact h.mul ((measurable_pi_apply k).comp (hx.sub hz))
  have hFm (k : Fin d) : Measurable (fun s : (A × Vec d) × Vec d => F (s.1.1, s.2) k) :=
    (measurable_pi_apply k).comp (hF.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hS : MeasurableSet {s : (A × Vec d) × Vec d |
      s.2 ∈ euclideanBall (c s.1.1) (R s.1.1)} := by
    have hn : Measurable (fun x : Vec d => vecNormSq x) :=
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_apply k).mul (continuous_apply k)).measurable
    have ha : Measurable fun s : (A × Vec d) × Vec d => s.1.1 :=
      measurable_fst.comp measurable_fst
    exact measurableSet_lt (hn.comp (measurable_snd.sub (hc.comp ha)))
      ((hR.comp ha).pow_const 2)
  exact measurable_setIntegral_family (A := A × Vec d)
    (S := fun q => euclideanBall (c q.1) (R q.1)) hS
    (f := fun s => inwardKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 i * F (s.1.1, s.2) j -
      inwardKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 j * F (s.1.1, s.2) i)
    (((hK i).mul (hFm j)).sub ((hK j).mul (hFm i)))

/-- The segment current of Section 8 is jointly measurable in the
center density, the source and the point. -/
theorem measurable_family_bogovskiiCurrent {θ f : A × Vec d → ℝ} (hθ : Measurable θ)
    (hf : Measurable f) :
    Measurable (fun q : A × Vec d =>
      bogovskiiCurrent (fun y => θ (q.1, y)) (fun y => f (q.1, y)) q.2) := by
  refine measurable_pi_iff.mpr fun k => ?_
  have hx : Measurable fun s : (A × Vec d) × Vec d => s.1.2 :=
    measurable_snd.comp measurable_fst
  have he : Measurable fun s : (A × Vec d) × Vec d => s.1.2 - s.2 := hx.sub measurable_snd
  have hw : Measurable fun v : ℝ => (1 + v) ^ (d - 1) :=
    (measurable_const.add measurable_id).pow_const _
  have hK : Measurable (fun s : (A × Vec d) × Vec d =>
      bogovskiiKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 k) := by
    have h := measurable_ray_integral (B := (A × Vec d) × Vec d) hθ hw
      (measurable_fst.comp measurable_fst) hx he
    exact h.mul ((measurable_pi_apply k).comp he)
  have hm : Measurable (fun s : (A × Vec d) × Vec d =>
      bogovskiiKernel (fun y => θ (s.1.1, y)) s.1.2 s.2 k * f (s.1.1, s.2)) :=
    hK.mul (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

end IsotropicDrift.Foundations.SweepCore

end

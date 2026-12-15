/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.RoughGradient.Duality
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.RoughGradient.Localization
import IsotropicDrift.Foundations.RoughGradient.Perturbation
import PDEFoundation.Sobolev.Cutoff.Ball
import PDEFoundation.Measure.BallVolume

/-! # One step of the gradient bootstrap

The "Localization" and "Bootstrap" steps of the proof of Lemma `l.rough`(ii)
(Section 6), in the normalized situation: coefficients close to the identity and the
solution on the ball of radius `1/2`. The solution is cut off, the scalar datum of the
localized equation is written as a divergence (in place of the Newtonian potential), and the
perturbation estimate is applied on the unit ball.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open scoped ENNReal

variable {d : ℕ}

/-- A weak equation on a ball restricts to every smaller open set. -/
private theorem equation_restrict {U V : Set (Vec d)} (hVU : V ⊆ U) {a : Vec d → Mat d}
    {g F : Vec d → Vec d} {f : Vec d → ℝ}
    (heq : ∀ φ : WeakTestFunction U,
      ∫ x in U, vecDot (matVecMul (a x) (g x)) (φ.grad x) =
        -(∫ x in U, vecDot (F x) (φ.grad x)) + ∫ x in U, f x * φ x)
    (φ : WeakTestFunction V) :
    ∫ x in V, vecDot (matVecMul (a x) (g x)) (φ.grad x) =
      -(∫ x in V, vecDot (F x) (φ.grad x)) + ∫ x in V, f x * φ x := by
  let Φ : WeakTestFunction U :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVU⟩
  have h0 (x : Vec d) (hx : x ∉ V) : φ.toFun x = 0 ∧ φ.grad x = 0 := by
    have hx' : x ∉ tsupport φ.toFun := fun h => hx (φ.tsupport_subset h)
    refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
    funext i
    simp [WeakTestFunction.partialDeriv, fderiv_of_notMem_tsupport ℝ hx']
  have hshrink (g : Vec d → ℝ) (hg : ∀ x ∉ V, g x = 0) :
      ∫ x in U, g x = ∫ x in V, g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hg x fun h => hx (hVU h)]
  have hdot (G : Vec d → Vec d) :
      ∫ x in U, vecDot (G x) (Φ.grad x) = ∫ x in V, vecDot (G x) (φ.grad x) := by
    refine hshrink (fun x => vecDot (G x) (φ.grad x)) fun x hx => ?_
    simp only [(h0 x hx).2, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hsrc : ∫ x in U, f x * Φ x = ∫ x in V, f x * φ x := by
    refine hshrink (fun x => f x * φ.toFun x) fun x hx => ?_
    simp only [(h0 x hx).1, mul_zero]
  have h := heq Φ
  rwa [hdot (fun x => matVecMul (a x) (g x)), hdot F, hsrc] at h

/-- One step of the bootstrap: if `v` and `∇v` are in `L^P(B_s)` and
`1 / q = 1 / P' + 1 / d = 1 / P + 1 / (2d)`, then they are in `L^{P'}(B_{s'})` for
every `s' < s`. -/
theorem exists_bootstrap_step (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ a : Vec d → Mat d,
        (∀ i j, AEStronglyMeasurable (fun x => a x i j) volume) →
        (∀ᵐ x ∂volume, IsMatrixPerturbationLE δ (a x) 1) →
        ∀ e F : Vec d → Vec d,
          (∀ i, MemLp (fun x => e x i) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) →
          (∀ i, MemLp (fun x => F x i) (ENNReal.ofReal (2 * d))
            (volumeOn (euclideanBall (0 : Vec d) (1 / 2)))) →
          ∀ f : Vec d → ℝ,
            MemLp f (ENNReal.ofReal d) (volumeOn (euclideanBall (0 : Vec d) (1 / 2))) →
            ∀ v : H1Function (euclideanBall (0 : Vec d) (1 / 2)),
              (∀ φ : WeakTestFunction (euclideanBall (0 : Vec d) (1 / 2)),
                ∫ x in euclideanBall (0 : Vec d) (1 / 2),
                    vecDot (matVecMul (a x) (v.grad x)) (φ.grad x) =
                  -(∫ x in euclideanBall (0 : Vec d) (1 / 2), vecDot (F x) (φ.grad x)) +
                    ∫ x in euclideanBall (0 : Vec d) (1 / 2),
                      (f x - vecDot (e x) (v.grad x)) * φ x) →
              ∀ P P' q s s' : ℝ, 2 ≤ P → 2 ≤ P' → P' ≤ 2 * d →
                q⁻¹ = P'⁻¹ + (d : ℝ)⁻¹ → q⁻¹ = P⁻¹ + (2 * (d : ℝ))⁻¹ →
                0 < s' → s' < s → s ≤ 1 / 2 →
                MemLp v.toFun (ENNReal.ofReal P) (volumeOn (euclideanBall (0 : Vec d) s)) →
                (∀ i, MemLp (fun x => v.grad x i) (ENNReal.ofReal P)
                  (volumeOn (euclideanBall (0 : Vec d) s))) →
                MemLp v.toFun (ENNReal.ofReal P') (volumeOn (euclideanBall (0 : Vec d) s')) ∧
                  ∀ i, MemLp (fun x => v.grad x i) (ENNReal.ofReal P')
                    (volumeOn (euclideanBall (0 : Vec d) s')) := by
  obtain ⟨δ, hδ0, hδhalf, hCZ⟩ := exists_memLp_grad_of_perturbation hd
  refine ⟨δ, hδ0, hδhalf, ?_⟩
  intro a ha hδ e F he hF f hf v heq P P' q s s' hP2 hP'2 hP'd hqP' hqP hs' hs's hs hv hgv
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [h3]
  set V := euclideanBall (0 : Vec d) s with hVdef
  set W := euclideanBall (0 : Vec d) 1 with hWdef
  have hs0 : 0 < s := hs'.trans hs's
  have hVopen : IsOpen V := isOpen_euclideanBall _ _
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_volumeOn_euclideanBall _ hs0.le
  have : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_volumeOn_euclideanBall _ zero_le_one
  have hVhalf : V ⊆ euclideanBall (0 : Vec d) (1 / 2) := euclideanBall_zero_subset hs0.le hs
  have hVW : V ⊆ W := euclideanBall_zero_subset hs0.le (hs.trans (by norm_num))
  have hV's : euclideanBall (0 : Vec d) s' ⊆ V := euclideanBall_zero_subset hs'.le hs's.le
  -- the exponents
  have hP0 : 0 < P := lt_of_lt_of_le two_pos hP2
  have hP'0 : 0 < P' := lt_of_lt_of_le two_pos hP'2
  have hdinv0 : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd0
  have hqinv0 : 0 < q⁻¹ := by
    rw [hqP']
    exact add_pos (inv_pos.mpr hP'0) hdinv0
  have hq0 : 0 < q := inv_pos.mp hqinv0
  have hq1 : 1 ≤ q := by
    have h1 : P'⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hP'2
    have h2 : (d : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
    have : q⁻¹ ≤ 1 := by
      rw [hqP']
      linarith only [h1, h2]
    exact (inv_le_one₀ hq0).mp this
  have hqd : q < d := by
    refine (inv_lt_inv₀ hd0 hq0).mp ?_
    rw [hqP']
    linarith only [inv_pos.mpr hP'0]
  have hqleP : q ≤ P := by
    refine (inv_le_inv₀ hP0 hq0).mp ?_
    rw [hqP]
    linarith only [inv_pos.mpr (show (0 : ℝ) < 2 * d by positivity)]
  have hqle2d : q ≤ 2 * d := hqd.le.trans (by linarith only [hd0])
  have hof {x y : ℝ} (h : x ≤ y) : ENNReal.ofReal x ≤ ENNReal.ofReal y :=
    ENNReal.ofReal_le_ofReal h
  have h2P : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact hof (by linarith only [h3])
  -- the data on the smaller ball
  have heV (i : Fin d) : MemLp (fun x => e x i) (ENNReal.ofReal (2 * d)) (volumeOn V) :=
    (he i).mono_measure (Measure.restrict_mono hVhalf le_rfl)
  have hFV (i : Fin d) : MemLp (fun x => F x i) (ENNReal.ofReal (2 * d)) (volumeOn V) :=
    (hF i).mono_measure (Measure.restrict_mono hVhalf le_rfl)
  have hfV : MemLp f (ENNReal.ofReal d) (volumeOn V) :=
    hf.mono_measure (Measure.restrict_mono hVhalf le_rfl)
  set vV : H1Function V := v.restrict hVopen hVhalf with hvV
  have haV (i j : Fin d) : AEStronglyMeasurable (fun x => a x i j) (volumeOn V) :=
    (ha i j).restrict
  have hδV : ∀ᵐ x ∂volumeOn V, IsMatrixPerturbationLE δ (a x) 1 := ae_restrict_of_ae hδ
  -- Sobolev--Poincaré
  have hvP' : MemLp v.toFun (ENNReal.ofReal P') (volumeOn V) :=
    memLp_of_memLp_grad_ball hd hs0 hq1 hqd hqP'
      { toFun := v.toFun
        grad := v.grad
        memLp := hv.mono_exponent (hof hqleP)
        gradMemLp := fun i => (hgv i).mono_exponent (hof hqleP)
        hasWeakGradient := vV.hasWeakGradient }
  -- the cutoff
  let ψ : WeakTestFunction V :=
    { toFun := canonicalBallCutoff (0 : Vec d) s' s
      contDiff := canonicalBallCutoff_smooth _ hs'.le hs's
      hasCompactSupport := canonicalBallCutoff_hasCompactSupport hs'.le hs's
      tsupport_subset := canonicalBallCutoff_tsupport_subset_outer hs'.le hs's }
  -- the integrability of the data of the localized equation
  set g : Vec d → ℝ := fun x => f x - vecDot (e x) (v.grad x) with hg
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * d)) (ENNReal.ofReal P)
      (ENNReal.ofReal q) :=
    Real.HolderTriple.ennrealOfReal
      ⟨by rw [hqP, add_comm], by positivity, hP0⟩
  have heg : MemLp (fun x => vecDot (e x) (v.grad x)) (ENNReal.ofReal q) (volumeOn V) :=
    memLp_finsetSum Finset.univ fun i _ => (heV i).fun_mul (hgv i)
  have hgq : MemLp g (ENNReal.ofReal q) (volumeOn V) :=
    (hfV.mono_exponent (hof hqd.le)).sub heg
  have hag (i : Fin d) : MemLp (fun x => matVecMul (a x) (v.grad x) i) (ENNReal.ofReal P)
      (volumeOn V) :=
    memLp_matVecMul_of_isMatrixPerturbationLE_one haV hδV hgv i
  have hsrcV : MemLp (cutoffSource a vV ψ F g) (ENNReal.ofReal q) (volumeOn V) := by
    have h1 : MemLp (fun x => ψ x * g x) (ENNReal.ofReal q) (volumeOn V) :=
      (ψ.memLp_toFun ∞).fun_mul hgq
    have h2 : MemLp (fun x => ∑ i, ψ.grad x i * F x i) (ENNReal.ofReal q) (volumeOn V) :=
      memLp_finsetSum Finset.univ fun i _ =>
        (ψ.memLp_partialDeriv i ∞).fun_mul ((hFV i).mono_exponent (hof hqle2d))
    have h4 : MemLp (fun x => ∑ i, ψ.grad x i * matVecMul (a x) (v.grad x) i)
        (ENNReal.ofReal q) (volumeOn V) :=
      memLp_finsetSum Finset.univ fun i _ =>
        (ψ.memLp_partialDeriv i ∞).fun_mul ((hag i).mono_exponent (hof hqleP))
    exact h1.sub (h2.add h4)
  have hforceV (i : Fin d) : MemLp (fun x => cutoffForcing a vV ψ F x i)
      (ENNReal.ofReal P') (volumeOn V) := by
    have h1 : MemLp (fun x => ψ x * F x i) (ENNReal.ofReal P') (volumeOn V) :=
      (ψ.memLp_toFun ∞).fun_mul ((hFV i).mono_exponent (hof hP'd))
    have haψ : MemLp (fun x => matVecMul (a x) (ψ.grad x) i) ∞ (volumeOn V) :=
      memLp_matVecMul_of_isMatrixPerturbationLE_one haV hδV
        (fun j => ψ.memLp_partialDeriv j ∞) i
    have h2 : MemLp (fun x => v.toFun x * matVecMul (a x) (ψ.grad x) i)
        (ENNReal.ofReal P') (volumeOn V) := hvP'.fun_mul haψ
    exact h1.sub h2
  -- extension by zero to the unit ball
  have h0 (x : Vec d) (hx : x ∉ V) : ψ.toFun x = 0 ∧ ∀ i, ψ.grad x i = 0 := by
    have hx' : x ∉ tsupport ψ.toFun := fun h => hx (ψ.tsupport_subset h)
    refine ⟨image_eq_zero_of_notMem_tsupport hx', fun i => ?_⟩
    simp [WeakTestFunction.partialDeriv, fderiv_of_notMem_tsupport ℝ hx']
  have hext {h : Vec d → ℝ} {r : ℝ≥0∞} (hh : MemLp h r (volumeOn V))
      (hz : ∀ x ∉ V, h x = 0) : MemLp h r (volumeOn W) := by
    have hid : V.indicator h = h :=
      Set.indicator_eq_self.2 fun x hx => by_contra fun hxV => hx (hz x hxV)
    have := (memLp_indicator_iff_restrict hVopen.measurableSet).2 hh
    rw [hid] at this
    exact this.restrict W
  have hsrcW : MemLp (cutoffSource a vV ψ F g) (ENNReal.ofReal q) (volumeOn W) := by
    refine hext hsrcV fun x hx => ?_
    simp only [cutoffSource, (h0 x hx).1, (h0 x hx).2, zero_mul, Finset.sum_const_zero,
      add_zero, sub_zero]
  have hforceW (i : Fin d) : MemLp (fun x => cutoffForcing a vV ψ F x i)
      (ENNReal.ofReal P') (volumeOn W) := by
    refine hext (hforceV i) fun x hx => ?_
    have haz : matVecMul (a x) (ψ.grad x) i = 0 := by
      simp only [matVecMul_apply, (h0 x hx).2, mul_zero, Finset.sum_const_zero]
    simp only [cutoffForcing, (h0 x hx).1, haz, zero_mul, mul_zero, sub_zero]
  -- the divergence representation of the scalar datum
  obtain ⟨H, hH, hHrep⟩ := exists_divergence_representation hd
    (isOpen_euclideanBall (0 : Vec d) 1) hP'2 hqP' hsrcW
  -- the localized equation on the unit ball
  obtain ⟨w, -, hwgrad⟩ := exists_h1_cutoff hVopen vV ψ hVW
  set G : Vec d → Vec d := fun x => cutoffForcing a vV ψ F x + H x with hGdef
  have hG (i : Fin d) : MemLp (fun x => G x i) (ENNReal.ofReal P') (volumeOn W) :=
    (hforceW i).add (hH i)
  have h2P' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal P' := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact hof hP'2
  have hweq (φ : WeakTestFunction W) :
      ∫ x in W, vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) =
        -∫ x in W, vecDot (G x) (φ.grad x) := by
    have hgint : Integrable g (volumeOn V) := by
      refine memLp_one_iff_integrable.1 (hgq.mono_exponent ?_)
      rw [← ENNReal.ofReal_one]
      exact hof hq1
    have hloc := integral_cutoff_equation ha hδ vV ψ (F := F) (f := g)
      (fun i => (hFV i).mono_exponent h2P) hgint
      (equation_restrict hVhalf (g := v.grad) heq) hVW w hwgrad φ
    have hi1 : Integrable (fun x => vecDot (cutoffForcing a vV ψ F x) (φ.grad x))
        (volumeOn W) :=
      integrableOn_vecDot_of_memVectorL2On (fun i => (hforceW i).mono_exponent h2P')
        (fun i => φ.memLp_partialDeriv i 2)
    have hi2 : Integrable (fun x => vecDot (H x) (φ.grad x)) (volumeOn W) :=
      integrableOn_vecDot_of_memVectorL2On (fun i => (hH i).mono_exponent h2P')
        (fun i => φ.memLp_partialDeriv i 2)
    have hsplit : ∫ x in W, vecDot (G x) (φ.grad x) =
        (∫ x in W, vecDot (cutoffForcing a vV ψ F x) (φ.grad x)) +
          ∫ x in W, vecDot (H x) (φ.grad x) := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact add_dotProduct (cutoffForcing a vV ψ F x) (H x) (φ.grad x)
    rw [hloc, hHrep φ, hsplit]
    ring
  have hwP' := hCZ P' hP'2 hP'd a ha hδ w G hG hweq
  refine ⟨hvP'.mono_measure (Measure.restrict_mono hV's le_rfl), fun i => ?_⟩
  have hV'half : euclideanBall (0 : Vec d) s' ⊆ euclideanBall (0 : Vec d) (1 / 2) :=
    hV's.trans hVhalf
  refine ((hwP' i).mono_measure (Measure.restrict_mono hV'half le_rfl)).ae_eq ?_
  refine (ae_restrict_iff' (isOpen_euclideanBall (0 : Vec d) s').measurableSet).2
    (Filter.Eventually.of_forall fun x hx => ?_)
  have hone : ψ.toFun x = 1 := canonicalBallCutoff_eq_one_on_inner hs'.le hs's hx
  have hder : ψ.grad x i = 0 := by
    have hev : ψ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_euclideanBall (0 : Vec d) s').mem_nhds hx)
        fun y hy => canonicalBallCutoff_eq_one_on_inner hs'.le hs's hy
    simp [WeakTestFunction.partialDeriv, hev.fderiv_eq]
  rw [hwgrad]
  change ψ.toFun x * v.grad x i + v.toFun x * ψ.grad x i = v.grad x i
  rw [hone, hder, one_mul, mul_zero, add_zero]

end IsotropicDrift.Foundations.RoughGradient

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-!
# Pointwise readout of the capacitary comparison

In Section 13, at each observation point the finitely many
essential estimates hold together on an open neighborhood. Continuity of
the density then gives the pointwise profile inequality.
-/

public section

open PDE MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

/-- The pointwise inequality in part (ii) (Section 13)
follows from the two-barrier comparison and the local essential bounds of
the individual conductor potentials. -/
theorem pointwise_repair_profile_of_local_caps {d N J : ℕ}
    {Ω : Set (Vec d)} (hΩ : IsOpen Ω) {x : Vec d} (hx : x ∈ Ω)
    {u : Vec d → ℝ} (hu : ContinuousOn u Ω)
    (p : Fin N → Vec d → ℝ) (q : Fin J → Vec d → ℝ)
    (y : Fin N → Vec d) (z : Fin J → Vec d)
    (r_core : Fin N → ℝ) (r_hat : Fin J → ℝ)
    (hhat : ∀ j, 0 ≤ r_hat j)
    {H₀ r τ C : ℝ} (hH₀ : 0 ≤ H₀) (hr : 1 ≤ r) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hcompare : ∀ᵐ w ∂volumeOn Ω,
      |u w - 1| ≤ H₀ ^ N * (∑ i, p i w) + r ^ (-(2.60 * τ)) * (∑ j, q j w))
    (hp : ∀ i, ∃ s > 0, ∀ᵐ w ∂volumeOn (euclideanBall x s),
      p i w ≤ C * (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2))
    (hq : ∀ j, ∃ s > 0, ∀ᵐ w ∂volumeOn (euclideanBall x s),
      q j w ≤ C * (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2)) :
    |u x - 1| ≤ C * (H₀ ^ N * (∑ i, (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2)) +
      r ^ (-(2.05 * τ)) * (∑ j, (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2))) := by
  classical
  choose s hs hps using hp
  choose t ht hqt using hq
  let V := (Ω ∩ ⋂ i, euclideanBall x (s i)) ∩ ⋂ j, euclideanBall x (t j)
  have hV : IsOpen V := (hΩ.inter (isOpen_iInter_of_finite fun i => isOpen_euclideanBall _ _)).inter
    (isOpen_iInter_of_finite fun j => isOpen_euclideanBall _ _)
  have hxV : x ∈ V := ⟨⟨hx, mem_iInter.mpr fun i => center_mem_euclideanBall _ (hs i)⟩,
    mem_iInter.mpr fun j => center_mem_euclideanBall _ (ht j)⟩
  have hVΩ : V ⊆ Ω := fun _ h => h.1.1
  let a (i : Fin N) := (r_core i / vecEuclideanNorm (x - y i)) ^ (d - 2)
  let b (j : Fin J) := (min 1 (4 * r_hat j / vecEuclideanNorm (x - z j))) ^ (d - 2)
  let A := H₀ ^ N
  let m := r ^ (-(2.60 * τ))
  let n := r ^ (-(2.05 * τ))
  let K := C * (A * (∑ i, a i) + n * (∑ j, b j))
  have hA : 0 ≤ A := pow_nonneg hH₀ _
  have hm : 0 ≤ m := Real.rpow_nonneg (zero_le_one.trans hr) _
  have hmn : m ≤ n := Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hτ])
  have hcb : 0 ≤ ∑ j, b j :=
    Finset.sum_nonneg fun j _ => pow_nonneg (le_min zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (hhat j)) (vecEuclideanNorm_nonneg _))) _
  have hp' : ∀ᵐ w ∂volumeOn V, ∀ i, p i w ≤ C * a i := by
    apply ae_all_iff.mpr
    intro i
    have hh : V ⊆ euclideanBall x (s i) := fun _ h => mem_iInter.mp h.1.2 i
    exact ae_mono (Measure.restrict_mono_set volume hh) (hps i)
  have hq' : ∀ᵐ w ∂volumeOn V, ∀ j, q j w ≤ C * b j := by
    apply ae_all_iff.mpr
    intro j
    have hh : V ⊆ euclideanBall x (t j) := fun _ h => mem_iInter.mp h.2 j
    exact ae_mono (Measure.restrict_mono_set volume hh) (hqt j)
  have hbound : ∀ᵐ w ∂volumeOn V, |u w - 1| ≤ K := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hVΩ) hcompare, hp', hq'] with w hw hpa hqb
    calc
      _ ≤ A * (∑ i, p i w) + m * (∑ j, q j w) := hw
      _ ≤ A * (∑ i, C * a i) + m * (∑ j, C * b j) :=
        add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpa i) hA)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hqb j) hm)
      _ = C * (A * (∑ i, a i) + m * (∑ j, b j)) := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ K := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right hmn hcb) _) hC
  have hcont : ContinuousOn (fun w => max (|u w - 1| - K) 0) V :=
    (((hu.mono hVΩ).sub continuousOn_const).abs.sub continuousOn_const).sup continuousOn_const
  have hz : (fun w => max (|u w - 1| - K) 0) =ᵐ[volumeOn V] 0 := by
    filter_upwards [hbound] with w hw
    exact max_eq_right (sub_nonpos.mpr hw)
  have he := Measure.eqOn_open_of_ae_eq hz hV hcont continuousOn_const hxV
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq he)

end IsotropicDrift.Foundations.UnitCore

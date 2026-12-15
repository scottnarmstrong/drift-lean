/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SphericalReflection
public import IsotropicDrift.Foundations.Neumann.SphereTransport

/-!
# Inverted tests at the spherical boundary

In the zero-normal identity of Section 4 of an earlier version, a compact test on the doubled collar and its inversion are
admissible together as a test on the original domain.
-/

public section

open PDE Set Filter Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem sphereInversion_mapsTo_sphereCollar {r a : ℝ} (hr : r ≠ 0) (ha : 0 < a) :
    MapsTo (sphereInversion (d := d) r) (sphereCollar r a) (sphereCollar r a) := by
  have hra : r ^ 2 / (r ^ 2 / a) = a := by field_simp
  have h := sphereInversion_mapsTo_roundAnnulus (d := d) (b := r ^ 2 / a) hr ha
  rw [hra] at h
  exact h

/-- The inversion of a compact collar test remains supported in that collar. -/
theorem tsupport_comp_sphereInversion_subset {r a : ℝ} (hr : r ≠ 0) (ha : 0 < a)
    {f : Vec d → ℝ} (hs : tsupport f ⊆ sphereCollar r a) :
    tsupport (f ∘ sphereInversion r) ⊆ sphereCollar r a := by
  intro x hx
  by_contra hxc
  have hu : ∀ᶠ y in 𝓝 x, f (sphereInversion r y) = 0 := by
    by_cases h0 : x = 0
    · subst x
      have hmem : ∀ᶠ y : Vec d in 𝓝 0, vecEuclideanNorm y < a := by
        have hc : ContinuousAt (vecEuclideanNorm : Vec d → ℝ) 0 :=
          continuous_vecEuclideanNorm.continuousAt
        exact hc.eventually (eventually_lt_nhds (by rwa [vecEuclideanNorm_eq_zero_iff.mpr rfl]))
      filter_upwards [hmem] with y hy
      apply image_eq_zero_of_notMem_tsupport
      intro his
      have h := sphereInversion_mapsTo_sphereCollar (d := d) hr ha (hs his)
      rw [sphereInversion_sphereInversion r hr] at h
      have h' : a < vecEuclideanNorm (y - 0) := h.1
      rw [sub_zero] at h'
      exact hy.not_ge h'.le
    · have hU : IsOpen ({0}ᶜ : Set (Vec d)) := isClosed_singleton.isOpen_compl
      have hInv : sphereInversion r x ∉ tsupport f := by
        intro h
        have hh := sphereInversion_mapsTo_sphereCollar (d := d) hr ha (hs h)
        rw [sphereInversion_sphereInversion r hr] at hh
        exact hxc hh
      have hc : ContinuousAt (sphereInversion r) x :=
        ((contDiffOn_sphereInversion r).continuousOn x h0).continuousAt (hU.mem_nhds h0)
      filter_upwards [hc.eventually ((isClosed_tsupport f).isOpen_compl.eventually_mem hInv)]
        with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  have hzero : f ∘ sphereInversion r =ᶠ[𝓝 x] (0 : Vec d → ℝ) := hu
  exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hx

/-- The inverse test is globally smooth because it vanishes in a whole
neighborhood of the center. -/
theorem contDiff_comp_sphereInversion_of_tsupport_subset {r a : ℝ} (hr : r ≠ 0) (ha : 0 < a)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : tsupport f ⊆ sphereCollar r a) :
    ContDiff ℝ (⊤ : ℕ∞) (f ∘ sphereInversion r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h0 : x = 0
  · subst x
    have h0' : (0 : Vec d) ∉ sphereCollar r a :=
      fun h => ne_zero_of_mem_positive_shell ha h rfl
    have hts : (0 : Vec d) ∉ tsupport (f ∘ sphereInversion r) :=
      fun h => h0' (tsupport_comp_sphereInversion_subset hr ha hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hts)
  · have ho : IsOpen ({0}ᶜ : Set (Vec d)) := isClosed_singleton.isOpen_compl
    have hc := (contDiffOn_sphereInversion r x h0).contDiffAt (ho.mem_nhds h0)
    exact hf.contDiffAt.comp x hc

end IsotropicDrift.Foundations.Neumann

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Regularity.Holder
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.OpenPos
public import PDEFoundation.Geometry.EuclideanBall.Topology

/-! # Euclidean Hölder norms

The manuscript's `C^{0,s}` norms are the supremum norm plus the Euclidean
Hölder seminorm. The extended norm allows these expressions to be used on
arbitrary representatives, with finite norm for the Hölder data.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE Filter Set MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

/-- The Euclidean Hölder seminorm with values in the extended nonnegative reals. -/
noncomputable def holderSeminorm (U : Set (Vec d)) (s : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal |f x - f y| /
    ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s)

/-- Supremum norm plus Euclidean Hölder seminorm on the stated domain. -/
noncomputable def holderNorm (U : Set (Vec d)) (s : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ U, ENNReal.ofReal |f x|) + holderSeminorm U s f

/-- Bounding the seminorm is equivalent to the pairwise Euclidean
Hölder condition used by EllipticRegularityLean. -/
theorem holderSeminorm_le_iff {U : Set (Vec d)} {s M : ℝ} (hM : 0 ≤ M)
    {f : Vec d → ℝ} :
    holderSeminorm U s f ≤ ENNReal.ofReal M ↔ EuclideanHolderSeminormLE U f s M := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · subst y
      simpa only [sub_self, abs_zero] using
        mul_nonneg hM (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) s)
    · have hpos : 0 < vecEuclideanNorm (x - y) ^ s := by
        apply Real.rpow_pos_of_pos
        exact lt_of_le_of_ne (vecEuclideanNorm_nonneg _)
          (Ne.symm (fun hz => hxy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hz))))
      have hxy' : ENNReal.ofReal |f x - f y| /
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ s) ≤ ENNReal.ofReal M :=
        by
        refine le_trans ?_ h
        unfold holderSeminorm
        exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
      have hmul := (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hxy'
      rwa [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hpos.le)] at hmul
  · intro h
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
    by_cases hxy : x = y
    · subst y
      simp
    · have hpos : 0 < vecEuclideanNorm (x - y) ^ s := by
        apply Real.rpow_pos_of_pos
        exact lt_of_le_of_ne (vecEuclideanNorm_nonneg _)
          (Ne.symm (fun hz => hxy (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hz))))
      apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- A Euclidean Hölder function with positive exponent extends to the
closure with the same seminorm bound. -/
theorem exists_holder_extension_closure {U : Set (Vec d)} {f : Vec d → ℝ}
    {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (h : EuclideanHolderSeminormLE U f s M) :
    ∃ g : Vec d → ℝ, EqOn g f U ∧ EuclideanHolderSeminormLE (closure U) g s M := by
  let g := extendFrom U f
  have hUCont : UniformContinuousOn f U :=
    (supHolderSeminormLE_to_holderOnWith
      (euclideanHolderSeminormLE_to_sup h hs.le hM) hs.le (by positivity)
      ).uniformContinuousOn (show 0 < (⟨s, hs.le⟩ : NNReal) by exact hs)
  have hlim (x : Vec d) (hx : x ∈ closure U) : Tendsto f (𝓝[U] x) (𝓝 (g x)) := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    apply tendsto_extendFrom
    apply cauchy_map_iff_exists_tendsto.mp
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hUCont ε hε
    refine ⟨Set.image f (Metric.ball x (δ / 2) ∩ U), ?_, ?_⟩
    · apply mem_map.mpr
      exact mem_of_superset (inter_mem_nhdsWithin U (Metric.ball_mem_nhds x (half_pos hδ)))
        fun y hy => mem_image_of_mem f ⟨hy.2, hy.1⟩
    · rintro _ ⟨a, ⟨ha, haU⟩, rfl⟩ _ ⟨b, ⟨hb, hbU⟩, rfl⟩
      apply hdist a haU b hbU
      have ha' := Metric.mem_ball.mp ha
      have hb' := Metric.mem_ball.mp hb
      rw [dist_comm b x] at hb'
      exact (dist_triangle a x b).trans_lt (by linarith only [ha', hb'])
  refine ⟨g, extendFrom_extends (h.continuousOn hs hM), ?_⟩
  intro x hx y hy
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hy
  have hleft := ((hlim x hx).comp tendsto_fst).sub ((hlim y hy).comp tendsto_snd)
  have hright : Tendsto (fun p : Vec d × Vec d => vecEuclideanNorm (p.1 - p.2))
      (𝓝[U] x ×ˢ 𝓝[U] y) (𝓝 (vecEuclideanNorm (x - y))) :=
    continuous_vecEuclideanNorm.continuousAt.tendsto.comp
      ((tendsto_fst.mono_right nhdsWithin_le_nhds).sub
        (tendsto_snd.mono_right nhdsWithin_le_nhds))
  apply le_of_tendsto_of_tendsto hleft.abs
    ((hright.rpow_const (Or.inr hs.le)).const_mul M)
  have ha : ∀ᶠ p : Vec d × Vec d in 𝓝[U] x ×ˢ 𝓝[U] y, p.1 ∈ U :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have hb : ∀ᶠ p : Vec d × Vec d in 𝓝[U] x ×ˢ 𝓝[U] y, p.2 ∈ U :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [ha, hb] with p hp hp'
  exact h p.1 hp p.2 hp'

/-- Continuous local representatives on an open cover can be joined into
one representative that agrees pointwise on each member of the cover. -/
theorem exists_ae_eq_of_continuous_representatives {U : Set (Vec d)}
    {u : Vec d → ℝ} {V : U → Set (Vec d)} {f : U → Vec d → ℝ}
    (ho : ∀ i, IsOpen (V i)) (hi : ∀ i, i.val ∈ V i) (hsub : ∀ i, V i ⊆ U)
    (hc : ∀ i, ContinuousOn (f i) (V i))
    (hae : ∀ i, f i =ᵐ[MeasureTheory.volume.restrict (V i)] u) :
    ∃ v : Vec d → ℝ, v =ᵐ[MeasureTheory.volume.restrict U] u ∧ ∀ i, EqOn v (f i) (V i) := by
  classical
  let v := fun x => if hx : x ∈ U then f ⟨x, hx⟩ x else 0
  have hmatch (i : U) : EqOn v (f i) (V i) := by
    intro x hx
    let j : U := ⟨x, hsub i hx⟩
    have hai : f i =ᵐ[volume.restrict (V i ∩ V j)] u :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hae i)
    have haj : f j =ᵐ[volume.restrict (V i ∩ V j)] u :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hae j)
    have he := Measure.eqOn_open_of_ae_eq (μ := volume) (haj.trans hai.symm)
      ((ho i).inter (ho j)) ((hc j).mono inter_subset_right) ((hc i).mono inter_subset_left)
    rw [show v x = f j x by simp only [v, j, dite_eq_left (hsub i hx)]]
    exact he ⟨hx, hi j⟩
  refine ⟨v, ?_, hmatch⟩
  obtain ⟨I, hI, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    V ho (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩)
  apply ae_mono (Measure.restrict_mono hcov le_rfl)
  apply (ae_restrict_biUnion_iff V hI _).mpr
  intro i _
  filter_upwards [hae i, ae_restrict_mem (ho i).measurableSet] with x hx hxV
  exact (hmatch i hxV).trans hx

end IsotropicDrift.Foundations.Scaling

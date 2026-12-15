/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.CutoffSupported
import IsotropicDrift.Proofs.Fill.BorelSetup
import IsotropicDrift.Proofs.Fill.CutoffMeasurable
import IsotropicDrift.Proofs.Fill.SamplingComponents
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Borel dependence of the fill cutoffs on a listed family of labels

For a measurable listing of finitely many labels with positive radii, the sampling balls, the
cutoffs `ξ_β`, representatives of their gradients and the event that all cutoffs are supported
depend measurably on the parameter (Section 8).
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {N : ℕ} {β : Fin N → X → Label d}

theorem measurable_fill_center (hβ : ∀ i, Measurable (β i)) (i : Fin N) :
    Measurable (fun x => (β i x).center) :=
  measurable_label_center.comp (hβ i)

/-- The physical radius `c r̂_β` of a listed label. -/
theorem measurable_fill_radius (hβ : ∀ i, Measurable (β i)) (i : Fin N) (c : ℝ) :
    Measurable (fun x => c * (cRad d * (β i x).radius)) :=
  ((measurable_label_radius.comp (hβ i)).const_mul (cRad d)).const_mul c

theorem fillBalls_range {X : Type*} {β : Fin N → X → Label d} (x : X) (c : ℝ) :
    fillBalls (range fun i => β i x) c =
      ⋃ i, eBall (β i x).center (c * (cRad d * (β i x).radius)) := by
  rw [fillBalls, biUnion_range]

/-- Membership of a point in the union of the sampling balls is a measurable event. -/
theorem measurableSet_mem_fillBalls (hβ : ∀ i, Measurable (β i)) (c : ℝ) :
    MeasurableSet {p : X × Vec d | p.2 ∈ fillBalls (range fun i => β i p.1) c} := by
  have he : {p : X × Vec d | p.2 ∈ fillBalls (range fun i => β i p.1) c} =
      ⋃ i, {p : X × Vec d | vecEuclideanNorm (p.2 - (β i p.1).center) <
        c * (cRad d * (β i p.1).radius)} := by
    ext p
    rw [mem_ofPred_eq, fillBalls_range (β := β), mem_iUnion, mem_iUnion]
    rfl
  rw [he]
  refine MeasurableSet.iUnion fun i => measurableSet_lt ?_ ?_
  · exact continuous_vecEuclideanNorm.measurable.comp
      (measurable_snd.sub ((measurable_fill_center hβ i).comp measurable_fst))
  · exact (measurable_fill_radius hβ i c).comp measurable_fst

private theorem measurableSet_mem_component (hβ : ∀ i, Measurable (β i))
    (hr : ∀ i x, 0 < (β i x).radius) {c : ℝ} (hc : 0 < c) (i k : Fin N) :
    MeasurableSet {x | (β k x).center ∈
      connectedComponentIn (fillBalls (range fun i => β i x) c) (β i x).center} := by
  have hpos (k : Fin N) (x : X) : 0 < c * (cRad d * (β k x).radius) :=
    mul_pos hc (mul_pos (by unfold cRad; positivity) (hr k x))
  have he : {x | (β k x).center ∈
      connectedComponentIn (fillBalls (range fun i => β i x) c) (β i x).center} =
      {x | Relation.ReflTransGen (fun k l =>
        (eBall (β k x).center (c * (cRad d * (β k x).radius)) ∩
          eBall (β l x).center (c * (cRad d * (β l x).radius))).Nonempty) i k} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, fillBalls_range (β := β)]
    exact fill_samplingBall_center_mem_component_iff (fun k => (β k x).center)
      (fun k => c * (cRad d * (β k x).radius)) (fun k => hpos k x) i k
  rw [he]
  refine measurableSet_fill_reachable _ (fun k l => ?_) i k
  exact measurableSet_fill_eBall_overlap _ _ _ _ (measurable_fill_center hβ k)
    (measurable_fill_center hβ l) (measurable_fill_radius hβ k c) (measurable_fill_radius hβ l c)

/-- The cutoffs of a listed family of labels are jointly measurable in the parameter and the
point. -/
theorem measurable_fill_cutoff (hβ : ∀ i, Measurable (β i))
    (hr : ∀ i x, 0 < (β i x).radius) (p₁ p₂ : ℝ) {p₃ p₄ : ℝ} (hp₃ : 0 ≤ p₃) (hp₄ : 0 < p₄)
    (i : Fin N) :
    Measurable (fun p : X × Vec d =>
      hierarchyFillCutoff (range fun k => β k p.1) p₁ p₂ p₃ p₄ (β i p.1) p.2) := by
  let b (k : Fin N) (x : X) : Vec d × ℝ := ((β k x).center, p₃ * (cRad d * (β k x).radius))
  let P (k : Fin N) : Set X :=
    {x | (β k x).generation < (β i x).generation} ∩
      {x | (β k x).center ∈
        connectedComponentIn (fillBalls (range fun i => β i x) p₄) (β i x).center}
  have hb (k : Fin N) : Measurable (b k) :=
    (measurable_fill_center hβ k).prodMk (measurable_fill_radius hβ k p₃)
  have hP (k : Fin N) : MeasurableSet (P k) :=
    (measurableSet_lt (measurable_label_generation.comp (hβ k))
      (measurable_label_generation.comp (hβ i))).inter
      (measurableSet_mem_component hβ hr hp₄ i k)
  have hF : Measurable[_, configSigma _] (fun x => (fun k => b k x) '' {k | x ∈ P k}) :=
    fill_measurable_config_image b hb
      (fun k l => measurableSet_eq_fun (hb k) (hb l)) P hP
  have hfree (x : X) : fillFreeBalls (range fun k => β k x) p₃ p₄ (β i x) =
      (fun k => b k x) '' {k | x ∈ P k} := by
    ext q
    constructor
    · rintro ⟨γ, ⟨⟨k, rfl⟩, hgen, hcomp⟩, rfl⟩
      exact ⟨k, ⟨hgen, hcomp⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨β k x, ⟨⟨k, rfl⟩, hk.1, hk.2⟩, rfl⟩
  have h := fillCutoff_measurable (fun x => (fun k => b k x) '' {k | x ∈ P k})
    (fun x => (β i x).center) (fun x => p₁ * (cRad d * (β i x).radius))
    (fun x => 0.99 * p₂ * (cRad d * (β i x).radius)) hF (fun x q hq => by
      obtain ⟨k, _, rfl⟩ := hq
      exact mul_nonneg hp₃ (mul_nonneg (by unfold cRad; positivity) (hr k x).le))
    (measurable_fill_center hβ i) (measurable_fill_radius hβ i p₁)
    (((measurable_label_radius.comp (hβ i)).const_mul (cRad d)).const_mul (0.99 * p₂))
  refine (Eq.subst (motive := Measurable) (funext fun p => ?_) h)
  change fillCutoff _ _ _ _ p.2 = fillCutoff
    (fillFreeBalls (range fun k => β k p.1) p₃ p₄ (β i p.1)) _ _ _ p.2
  rw [hfree]

/-- The cutoffs of a listed family are Lipschitz. -/
theorem fill_cutoff_lipschitz {X : Type*} {β : Fin N → X → Label d} (hr : ∀ i x, 0 < (β i x).radius) {p₁ p₂ : ℝ}
    (h₁₂ : p₁ < 0.99 * p₂) (p₃ p₄ : ℝ) (i : Fin N) (x : X) :
    ∃ L : ℝ, 0 ≤ L ∧
      EucLip L (hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x)) ∧
      ∀ y, vecEuclideanNorm (classicalGradient
        (hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x)) y) ≤ L := by
  have ha : 0 < cRad d * (β i x).radius := mul_pos (by unfold cRad; positivity) (hr i x)
  have hlt := mul_lt_mul_of_pos_right h₁₂ ha
  obtain ⟨hLip, _, _, _, hGrad⟩ := fillCutoff_ramp_bounds
    (fillFreeBalls (range fun k => β k x) p₃ p₄ (β i x)) (β i x).center hlt
  exact ⟨_, inv_nonneg.mpr (sub_nonneg.mpr hlt.le), hLip, hGrad⟩

/-- Jointly measurable representatives of the gradients of the cutoffs. -/
theorem exists_fill_cutoff_gradient (hβ : ∀ i, Measurable (β i))
    (hr : ∀ i x, 0 < (β i x).radius) {p₁ p₂ p₃ p₄ : ℝ} (h₁₂ : p₁ < 0.99 * p₂)
    (hp₃ : 0 ≤ p₃) (hp₄ : 0 < p₄) (i : Fin N) :
    ∃ G : X × Vec d → Vec d, Measurable G ∧ ∀ x, (fun y => G (x, y)) =ᵐ[volume]
      classicalGradient (hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x)) := by
  refine exists_fillCutoff_measurable_gradient _
    (measurable_fill_cutoff hβ hr p₁ p₂ hp₃ hp₄ i) fun x => ?_
  obtain ⟨L, hL, hLip, _⟩ := fill_cutoff_lipschitz (β := β) hr h₁₂ p₃ p₄ i x
  exact ⟨_, hLip.lipschitzWith hL⟩

private theorem eq_zero_outside_iff {f : Vec d → ℝ} (hf : Continuous f) {z : Vec d} {a : ℝ}
    (ha : 0 < a) {D : Set (Vec d)} (hD : Dense D) :
    (∀ y ∉ eBall z a, f y = 0) ↔ ∀ y ∈ D, a < vecEuclideanNorm (y - z) → f y = 0 := by
  constructor
  · intro h y _ hy
    exact h y (fun hm => lt_irrefl _ (hy.trans hm))
  · intro h y hy
    have hy' : a ≤ vecEuclideanNorm (y - z) := not_lt.mp hy
    let O : Set (Vec d) := {w | a < vecEuclideanNorm (w - z)}
    have hO : IsOpen O := isOpen_lt continuous_const
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    have hclosed : IsClosed {w | f w = 0} := isClosed_eq hf continuous_const
    have hsub : closure (O ∩ D) ⊆ {w | f w = 0} :=
      closure_minimal (fun w hw => h w hw.2 hw.1) hclosed
    have hyO : y ∈ closure O := by
      have ht : Tendsto (fun t : ℝ => z + t • (y - z)) (nhdsWithin 1 (Ioi 1)) (nhds y) := by
        have hc : Continuous (fun t : ℝ => z + t • (y - z)) := by fun_prop
        have h1 := hc.tendsto 1
        rw [one_smul, add_sub_cancel] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      change a < vecEuclideanNorm (z + t • (y - z) - z)
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos ht0]
      calc a ≤ vecEuclideanNorm (y - z) := hy'
        _ < t * vecEuclideanNorm (y - z) := lt_mul_of_one_lt_left (ha.trans_le hy') ht1
    exact hsub (closure_minimal (hD.open_subset_closure_inter hO) isClosed_closure hyO)

/-- The event that all cutoffs of a listed family are supported is measurable. -/
theorem measurableSet_fillCutoffSupported (hβ : ∀ i, Measurable (β i))
    (hr : ∀ i x, 0 < (β i x).radius) {p₁ p₂ p₃ p₄ : ℝ} (h₁₂ : p₁ < 0.99 * p₂)
    (hp₂ : 0 < p₂) (hp₃ : 0 ≤ p₃) (hp₄ : 0 < p₄) :
    MeasurableSet {x | FillCutoffSupported (range fun k => β k x) p₁ p₂ p₃ p₄} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  have he : {x | FillCutoffSupported (range fun k => β k x) p₁ p₂ p₃ p₄} =
      ⋂ i : Fin N, ⋂ y ∈ D, {x | p₂ * (cRad d * (β i x).radius) <
        vecEuclideanNorm (y - (β i x).center) →
          hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x) y = 0} := by
    ext x
    have h (i : Fin N) :
        (∀ y ∉ eBall (β i x).center (p₂ * (cRad d * (β i x).radius)),
          hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x) y = 0) ↔
        ∀ y ∈ D, p₂ * (cRad d * (β i x).radius) < vecEuclideanNorm (y - (β i x).center) →
          hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x) y = 0 := by
      obtain ⟨L, hL, hLip, _⟩ := fill_cutoff_lipschitz (β := β) hr h₁₂ p₃ p₄ i x
      exact eq_zero_outside_iff (z := (β i x).center) (hLip.continuous hL)
        (mul_pos hp₂ (mul_pos (show 0 < cRad d by unfold cRad; positivity) (hr i x))) hD
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hs i y hy
      exact (h i).mp (hs (β i x) ⟨i, rfl⟩) y hy
    · rintro hs _ ⟨i, rfl⟩
      exact (h i).mpr (hs i)
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter hDc fun y _ => ?_
  have h1 : MeasurableSet {x | p₂ * (cRad d * (β i x).radius) <
      vecEuclideanNorm (y - (β i x).center)} :=
    measurableSet_lt (measurable_fill_radius hβ i p₂)
      (continuous_vecEuclideanNorm.measurable.comp
        (measurable_const.sub (measurable_fill_center hβ i)))
  have h2 : MeasurableSet {x |
      hierarchyFillCutoff (range fun k => β k x) p₁ p₂ p₃ p₄ (β i x) y = 0} :=
    ((measurable_fill_cutoff hβ hr p₁ p₂ hp₃ hp₄ i).comp
      (measurable_id.prodMk measurable_const : Measurable fun x : X => (x, y)))
      (measurableSet_singleton 0)
  exact h1.imp h2

end IsotropicDrift.Construction

end

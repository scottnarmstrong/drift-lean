/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Foundations.Blackwell.Integrability
import IsotropicDrift.Foundations.Blackwell.RoughWeight
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Determined locally and globally Borel implies local (Section 6)

`measurable_realSigmaOn_of_determined`: a function on the realization space which is
`F_m(ℝ^d)`-measurable and which depends only on the restriction of `(a, b₀, …, b_m)` to an open
set `V` is `F_m(V)`-measurable. This is the measurability principle behind the (**Loc**) clauses
(Section 6, Section 11, Section 13).

The proof does not use analytic sets. A realization `ω` is replaced by the realization which
equals `ω` on `V` and a fixed one outside `V`. This map does not change the value of the
function, and it is measurable from `F_m(V)` to the countably many local integrals on which a
given event depends. When the coefficients are bounded (`Λ > 0`) any fixed realization can be
used outside `V`. In the degenerate case `Λ ≤ 0` the coefficient need not be locally integrable,
and the fixed realization is chosen so rough that every integral over a test set which leaves
`V` takes the junk value `0`.

No hypothesis on `Λ`, and no regularity of the target space, is needed.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {Lam : ℝ} {m : ℕ} {V : Set (PDE.Vec d)}

/-! ### Gluing two realizations along `V` -/

open scoped Classical in
/-- The realization which equals `ω` on `V`, through level `m`, and `out` elsewhere. -/
private noncomputable def blackwellGlue (V : Set (PDE.Vec d)) (hV : MeasurableSet V) (m : ℕ)
    (ω out : RealSpace d Lam) : RealSpace d Lam :=
  ⟨⟨V.piecewise ω.1.a out.1.a,
      fun k => if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k) else out.1.b k⟩, by
    refine ⟨AEStronglyMeasurable.piecewise hV ω.2.1.restrict out.2.1.restrict, ?_, ?_⟩
    · filter_upwards [ω.2.2.1, out.2.2.1] with x h1 h2
      by_cases hx : x ∈ V
      · simpa only [piecewise_eq_of_mem _ _ _ hx] using h1
      · simpa only [piecewise_eq_of_notMem _ _ _ hx] using h2
    · intro k K hK i
      by_cases hk : k ≤ m
      · have h : (fun x => (if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k)
            else out.1.b k) x i) =
            V.piecewise (fun x => ω.1.b k x i) (fun x => out.1.b k x i) := by
          funext x
          rw [ite_eq_left hk]
          by_cases hx : x ∈ V <;> simp [hx]
        change MemLp (fun x => (if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k)
            else out.1.b k) x i) (2 * d : ℕ) (volume.restrict K)
        rw [h]
        exact MemLp.piecewise hV ((ω.2.2.2 k K hK i).restrict V)
          ((out.2.2.2 k K hK i).restrict Vᶜ)
      · change MemLp (fun x => (if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k)
            else out.1.b k) x i) (2 * d : ℕ) (volume.restrict K)
        simp only [ite_eq_right hk]
        exact out.2.2.2 k K hK i⟩

private theorem blackwellGlue_a_ae (hV : MeasurableSet V) (ω out : RealSpace d Lam) :
    ω.1.a =ᵐ[volume.restrict V] (blackwellGlue V hV m ω out).1.a := by
  classical
  refine (ae_restrict_mem hV).mono fun x hx => ?_
  exact (piecewise_eq_of_mem _ _ _ hx).symm

private theorem blackwellGlue_b_ae (hV : MeasurableSet V) (ω out : RealSpace d Lam) {k : ℕ}
    (hk : k ≤ m) :
    ω.1.b k =ᵐ[volume.restrict V] (blackwellGlue V hV m ω out).1.b k := by
  classical
  refine (ae_restrict_mem hV).mono fun x hx => ?_
  change ω.1.b k x = (if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k) else out.1.b k) x
  rw [ite_eq_left hk, piecewise_eq_of_mem _ _ _ hx]

open scoped Classical in
/-- Integral of a glued scalar function, when both pieces are integrable. -/
private theorem blackwell_integral_piecewise (hV : MeasurableSet V) {E : Set (PDE.Vec d)}
    {f g : PDE.Vec d → ℝ} (hf : IntegrableOn f E volume) (hg : IntegrableOn g E volume) :
    ∫ x in E, V.piecewise f g x = (∫ x in V ∩ E, f x) + ∫ x in Vᶜ ∩ E, g x := by
  rw [integral_piecewise hV (Integrable.restrict hf) (Integrable.restrict hg),
    Measure.restrict_restrict hV, Measure.restrict_restrict hV.compl]

/-- A bounded Borel test set, cut down to `V`. -/
private def blackwellCut (hV : MeasurableSet V) (E : BoundedBorel (univ : Set (PDE.Vec d))) :
    BoundedBorel V :=
  ⟨V ∩ E.1, hV.inter E.2.1, E.2.2.1.subset inter_subset_right, inter_subset_left⟩

private theorem blackwellGlue_measurable_b (hV : MeasurableSet V) (out : RealSpace d Lam)
    (E : BoundedBorel (univ : Set (PDE.Vec d))) {k : ℕ} (hk : k ≤ m) (i : Fin d) :
    Measurable[realSigmaOn Lam m V]
      (fun ω => ∫ x in E.1, (blackwellGlue V hV m ω out).1.b k x i) := by
  classical
  have h : (fun ω : RealSpace d Lam => ∫ x in E.1, (blackwellGlue V hV m ω out).1.b k x i) =
      fun ω => (∫ x in (blackwellCut hV E).1, ω.1.b k x i) +
        ∫ x in Vᶜ ∩ E.1, out.1.b k x i := by
    funext ω
    have he : (fun x => (blackwellGlue V hV m ω out).1.b k x i) =
        V.piecewise (fun x => ω.1.b k x i) (fun x => out.1.b k x i) := by
      funext x
      change (if k ≤ m then V.piecewise (ω.1.b k) (out.1.b k) else out.1.b k) x i = _
      rw [ite_eq_left hk]
      by_cases hx : x ∈ V <;> simp [hx]
    rw [he]
    exact blackwell_integral_piecewise hV (integrableOn_realization_b ω k i E.2.2.1)
      (integrableOn_realization_b out k i E.2.2.1)
  rw [h]
  exact (measurable_realSigmaOn_integral_b (blackwellCut hV E) hk i).add measurable_const

open scoped Classical in
private theorem blackwellGlue_entry (hV : MeasurableSet V) (ω out : RealSpace d Lam)
    (i j : Fin d) :
    (fun x => (blackwellGlue V hV m ω out).1.a x i j) =
      V.piecewise (fun x => ω.1.a x i j) (fun x => out.1.a x i j) := by
  funext x
  change V.piecewise ω.1.a out.1.a x i j = _
  by_cases hx : x ∈ V <;> simp [hx]

/-- Bounded coefficients: the glued local integrals of `a` are `F_m(V)`-measurable. -/
private theorem blackwellGlue_measurable_a_of_pos (hLam : 0 < Lam) (hV : MeasurableSet V)
    (out : RealSpace d Lam) (E : BoundedBorel (univ : Set (PDE.Vec d))) (i j : Fin d) :
    Measurable[realSigmaOn Lam m V]
      (fun ω => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) := by
  classical
  have h : (fun ω : RealSpace d Lam => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) =
      fun ω => (∫ x in (blackwellCut hV E).1, ω.1.a x i j) +
        ∫ x in Vᶜ ∩ E.1, out.1.a x i j := by
    funext ω
    rw [blackwellGlue_entry]
    exact blackwell_integral_piecewise hV (integrableOn_realization_a hLam ω i j E.2.2.1)
      (integrableOn_realization_a hLam out i j E.2.2.1)
  rw [h]
  exact (measurable_realSigmaOn_integral_a (blackwellCut hV E) i j).add measurable_const

/-- Rough exterior coefficients: if `out.a` is not integrable on `E ∖ V` when this set has
positive measure, the glued local integrals of `a` over `E` are `F_m(V)`-measurable. -/
private theorem blackwellGlue_measurable_a_of_rough (hV : MeasurableSet V)
    (out : RealSpace d Lam) (E : BoundedBorel (univ : Set (PDE.Vec d))) (i j : Fin d)
    (hrough : volume (E.1 \ V) ≠ 0 →
      ¬ IntegrableOn (fun x => out.1.a x i j) (E.1 \ V) volume) :
    Measurable[realSigmaOn Lam m V]
      (fun ω => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) := by
  classical
  by_cases h0 : volume (E.1 \ V) = 0
  · have h : (fun ω : RealSpace d Lam => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) =
        fun ω => ∫ x in (blackwellCut hV E).1, ω.1.a x i j := by
      funext ω
      have hae : (V ∩ E.1 : Set (PDE.Vec d)) =ᵐ[volume] E.1 := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
        · rwa [inter_comm, sdiff_self_inter]
      change _ = ∫ x in V ∩ E.1, ω.1.a x i j
      rw [← setIntegral_congr_set hae]
      refine setIntegral_congr_fun (hV.inter E.2.1) fun x hx => ?_
      exact congrFun (congrFun (piecewise_eq_of_mem V ω.1.a out.1.a hx.1) i) j
    rw [h]
    exact measurable_realSigmaOn_integral_a (blackwellCut hV E) i j
  · have h : (fun ω : RealSpace d Lam => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) =
        fun _ => 0 := by
      funext ω
      refine integral_undef fun hint => hrough h0 ?_
      refine (IntegrableOn.mono_set hint sdiff_subset).congr_fun (fun x hx => ?_)
        (E.2.1.diff hV)
      exact congrFun (congrFun (piecewise_eq_of_notMem V ω.1.a out.1.a hx.2) i) j
    rw [h]
    exact measurable_const

/-! ### The rough exterior realization for `Λ ≤ 0` -/

/-- The sign matrix with symmetric part `Id`. -/
private def blackwellSignMatrix (d : ℕ) : PDE.Mat d :=
  Matrix.of fun i j => if i ≤ j then 1 else -1

private theorem blackwellSignMatrix_form (ξ : PDE.Vec d) :
    PDE.vecDot ξ (PDE.matVecMul (blackwellSignMatrix d) ξ) = PDE.vecNormSq ξ := by
  have hform : PDE.vecDot ξ (PDE.matVecMul (blackwellSignMatrix d) ξ) =
      ∑ i, ∑ j, ξ i * (blackwellSignMatrix d i j * ξ j) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hswap : ∑ i, ∑ j, ξ i * (blackwellSignMatrix d i j * ξ j) =
      ∑ i, ∑ j, ξ i * (blackwellSignMatrix d j i * ξ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsym : ∀ i j : Fin d, blackwellSignMatrix d i j + blackwellSignMatrix d j i =
      if i = j then 2 else 0 := by
    intro i j
    simp only [blackwellSignMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h), ite_eq_right h.ne]
      ring
    · subst h
      rw [ite_eq_left le_rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le, ite_eq_right h.ne']
      ring
  have htwo : (∑ i, ∑ j, ξ i * (blackwellSignMatrix d i j * ξ j)) +
      (∑ i, ∑ j, ξ i * (blackwellSignMatrix d j i * ξ j)) = 2 * PDE.vecNormSq ξ := by
    unfold PDE.vecNormSq PDE.vecDot
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    have : ∀ j, ξ i * (blackwellSignMatrix d i j * ξ j) +
        ξ i * (blackwellSignMatrix d j i * ξ j) = if i = j then 2 * (ξ i * ξ j) else 0 := by
      intro j
      calc _ = (blackwellSignMatrix d i j + blackwellSignMatrix d j i) * (ξ i * ξ j) := by
            ring
        _ = _ := by rw [hsym, ite_mul, zero_mul]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hform]
  linarith only [hswap, htwo]

/-- `g · M`, with `g ≥ 1` and `M` the sign matrix, is admissible when `Λ ≤ 0`. -/
private theorem blackwell_rough_elliptic (hLam : Lam ≤ 0) {g : ℝ} (hg : 1 ≤ g)
    (ξ : PDE.Vec d) :
    PDE.vecNormSq ξ ≤
        PDE.vecDot ξ (PDE.matVecMul (g • blackwellSignMatrix d) ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤
        PDE.vecDot ξ (PDE.matVecMul (g • blackwellSignMatrix d)⁻¹ ξ) := by
  have hform : ∀ v : PDE.Vec d,
      PDE.vecDot v (PDE.matVecMul (g • blackwellSignMatrix d) v) = g * PDE.vecNormSq v := by
    intro v
    rw [← blackwellSignMatrix_form v]
    unfold PDE.vecDot PDE.matVecMul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  refine ⟨?_, ?_⟩
  · rw [hform]
    exact le_mul_of_one_le_left (PDE.vecNormSq_nonneg ξ) hg
  · refine (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hLam)
      (PDE.vecNormSq_nonneg ξ)).trans ?_
    set A := g • blackwellSignMatrix d with hA
    have hdet : IsUnit A.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have h1 := hform v
      have h2 : PDE.matVecMul A v = 0 := hAv
      rw [h2] at h1
      have h3 : g * PDE.vecNormSq v = 0 := by
        rw [← h1]
        simp [PDE.vecDot]
      have h4 : ∑ k, v k * v k = 0 :=
        (mul_eq_zero.mp h3).resolve_left (by linarith only [hg])
      refine hv (funext fun k => ?_)
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (v k)).mp h4 k
          (Finset.mem_univ k))
    set η := PDE.matVecMul A⁻¹ ξ with hη
    have hAη : PDE.matVecMul A η = ξ := by
      change A.mulVec (A⁻¹.mulVec ξ) = ξ
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hcomm : PDE.vecDot ξ η = PDE.vecDot η (PDE.matVecMul A η) := by
      rw [hAη]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hform]
    exact mul_nonneg (zero_le_one.trans hg) (PDE.vecNormSq_nonneg η)

/-- For `Λ ≤ 0` and countably many test sets there is a realization whose entries `a_{ij}` are
integrable on no test set minus `V` of positive measure. -/
private theorem blackwell_exists_rough_realization (hd : 0 < d) (hLam : Lam ≤ 0)
    (hV : MeasurableSet V) {S : Set (BoundedBorel (univ : Set (PDE.Vec d)))}
    (hS : S.Countable) :
    ∃ out : RealSpace d Lam, ∀ E ∈ S, volume (E.1 \ V) ≠ 0 → ∀ i j,
      ¬ IntegrableOn (fun x => out.1.a x i j) (E.1 \ V) volume := by
  have : Countable S := hS.to_subtype
  obtain ⟨g, hg, hg1, hrough⟩ := Foundations.blackwell_exists_rough_weight hd
    (fun E : S => E.1.1 \ V) (fun E => E.1.2.1.diff hV)
  have hmem : InRealizationSpace Lam
      (⟨fun x => g x • blackwellSignMatrix d, fun _ _ => 0⟩ : Realization d) := by
    refine ⟨?_, Eventually.of_forall fun x ξ => blackwell_rough_elliptic hLam (hg1 x) ξ,
      fun k K _ i => MemLp.zero⟩
    have hc : Continuous fun t : ℝ => t • blackwellSignMatrix d :=
      continuous_id.smul continuous_const
    exact hc.comp_aestronglyMeasurable hg.aestronglyMeasurable
  refine ⟨⟨_, hmem⟩, fun E hE h0 i j hint => hrough ⟨E, hE⟩ h0 ?_⟩
  refine Integrable.mono hint hg.aestronglyMeasurable.restrict
    (Eventually.of_forall fun x => ?_)
  change ‖g x‖ ≤ ‖g x * blackwellSignMatrix d i j‖
  have h1 : ‖blackwellSignMatrix d i j‖ = 1 := by
    simp only [blackwellSignMatrix, Matrix.of_apply]
    split <;> simp
  rw [norm_mul, h1, mul_one]

/-! ### The principle -/

/-- Event form: an `F_m(ℝ^d)`-event which depends only on the restriction of
`(a, b₀, …, b_m)` to the measurable set `V` is an `F_m(V)`-event. -/
theorem measurableSet_realSigmaOn_of_determined (hV : MeasurableSet V)
    {A : Set (RealSpace d Lam)} (hA : MeasurableSet[realSigmaOn Lam m univ] A)
    (hdet : ∀ ω ω' : RealSpace d Lam, ω.1.a =ᵐ[volume.restrict V] ω'.1.a →
      (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict V] ω'.1.b k) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet[realSigmaOn Lam m V] A := by
  obtain ⟨S, hS, htest⟩ := blackwell_exists_countable_testSets hA
  rcases isEmpty_or_nonempty (RealSpace d Lam) with he | ⟨⟨ω₀⟩⟩
  · rw [eq_empty_of_isEmpty A]
    exact @MeasurableSet.empty _ (realSigmaOn Lam m V)
  obtain ⟨out, hout⟩ : ∃ out : RealSpace d Lam, ∀ E ∈ S, ∀ i j : Fin d,
      Measurable[realSigmaOn Lam m V]
        (fun ω => ∫ x in E.1, (blackwellGlue V hV m ω out).1.a x i j) := by
    by_cases hLam : 0 < Lam
    · exact ⟨ω₀, fun E _ i j => blackwellGlue_measurable_a_of_pos hLam hV ω₀ E i j⟩
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      exact ⟨ω₀, fun E _ i => i.elim0⟩
    obtain ⟨out, hrough⟩ := blackwell_exists_rough_realization hd (not_lt.mp hLam) hV hS
    exact ⟨out, fun E hE i j => blackwellGlue_measurable_a_of_rough hV out E i j
      fun h0 => hrough E hE h0 i j⟩
  have hpre : (fun ω => blackwellGlue V hV m ω out) ⁻¹' A = A := by
    ext ω
    exact (hdet ω (blackwellGlue V hV m ω out) (blackwellGlue_a_ae hV ω out)
      (fun k hk => blackwellGlue_b_ae hV ω out hk)).symm
  rw [← hpre]
  exact htest (realSigmaOn Lam m V) (fun ω => blackwellGlue V hV m ω out) hout
    (fun E _ k hk i => blackwellGlue_measurable_b hV out E hk i)

/-- **Determined locally and globally measurable implies local** (Section 6). If
`f` is `F_m(ℝ^d)`-measurable on the realization space and `f ω = f ω'` whenever
`(a, b₀, …, b_m)` agree a.e. on the open set `V`, then `f` is `F_m(V)`-measurable. -/
theorem measurable_realSigmaOn_of_determined {β : Type*} [MeasurableSpace β] (hV : IsOpen V)
    {f : RealSpace d Lam → β} (hf : Measurable[realSigmaOn Lam m univ] f)
    (hdet : ∀ ω ω' : RealSpace d Lam, ω.1.a =ᵐ[volume.restrict V] ω'.1.a →
      (∀ k ≤ m, ω.1.b k =ᵐ[volume.restrict V] ω'.1.b k) → f ω = f ω') :
    Measurable[realSigmaOn Lam m V] f := by
  intro s hs
  refine measurableSet_realSigmaOn_of_determined hV.measurableSet (hf hs) fun ω ω' ha hb => ?_
  rw [mem_preimage, mem_preimage, hdet ω ω' ha hb]

end IsotropicDrift.Construction

end

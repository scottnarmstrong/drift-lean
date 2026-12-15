/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.LipschitzFold
public import PDEFoundation.Sobolev.Trace.Chart.Facts
import PDEFoundation.Sobolev.Trace.Chart.AtlasChart
import PDEFoundation.Sobolev.Trace.Density.Chart
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reflection in a Lipschitz graph

Sections 2 and 4. Straightening by a graph shear preserves Lebesgue
measure even when the graph is only Lipschitz. Folding the normal coordinate
then gives multiplicity at most two on a symmetric chart.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE PDE.TraceLane MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ} {i : Fin (n + 1)} {γ : Vec n → ℝ} {s : ℝ}

private theorem graphMap_lipschitz {L : ℝ≥0} (hγ : LipschitzWith L γ) (hs : s ^ 2 = 1) :
    LipschitzWith (L + 1) (graphMap i γ s) := by
  have hsabs : |s| = 1 := by
    have h := sq_abs s
    nlinarith [abs_nonneg s]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_pi_le_iff (by positivity)]
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp only [graphMap, Fin.insertNth_apply_same, NNReal.coe_add, NNReal.coe_one]
    have hγ' := hγ.dist_le_mul x.1 y.1
    have hx : dist x.1 y.1 ≤ dist x y := (le_max_left _ _)
    have ht : dist x.2 y.2 ≤ dist x y := (le_max_right _ _)
    rw [Real.dist_eq] at hγ' ht ⊢
    rw [show γ x.1 + s * x.2 - (γ y.1 + s * y.2) =
      (γ x.1 - γ y.1) + s * (x.2 - y.2) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, hsabs, one_mul, add_mul, one_mul]
    exact add_le_add (hγ'.trans (mul_le_mul_of_nonneg_left hx NNReal.zero_le_coe)) ht
  · intro k
    simp only [graphMap, Fin.insertNth_apply_succAbove]
    have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x.1 y.1)).mp le_rfl k
    exact (h.trans ((le_max_left _ _))).trans (by
      simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
      exact le_add_of_nonneg_left (by positivity))

private theorem graphMapInv_lipschitz {L : ℝ≥0} (hγ : LipschitzWith L γ) (hs : s ^ 2 = 1) :
    LipschitzWith (1 + L) (graphMapInv i γ s) := by
  have hsabs : |s| = 1 := by
    have h := sq_abs s
    nlinarith [abs_nonneg s]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).mp le_rfl
  have hhor : dist (fun j => x (i.succAbove j)) (fun j => y (i.succAbove j)) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => hxy _
  change max _ _ ≤ _
  apply max_le
  · exact hhor.trans (by
      simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
      exact le_add_of_nonneg_right (by positivity))
  · simp only [graphMapInv, NNReal.coe_add, NNReal.coe_one]
    have hγ' := (hγ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hhor NNReal.zero_le_coe)
    have hi := hxy i
    rw [Real.dist_eq] at hγ' hi ⊢
    rw [← mul_sub, abs_mul, hsabs, one_mul, show x i - γ (fun j => x (i.succAbove j)) -
      (y i - γ fun j => y (i.succAbove j)) =
        (x i - y i) - (γ (fun j => x (i.succAbove j)) - γ fun j => y (i.succAbove j)) by ring,
      add_mul, one_mul]
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; exact add_le_add hi hγ')

private def absVert (z : Vec n × ℝ) : Vec n × ℝ := (z.1, |z.2|)

private theorem absVert_lipschitz : LipschitzWith 1 (@absVert n) := by
  have h : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  have hf : LipschitzWith 1 (Prod.fst : Vec n × ℝ → Vec n) := LipschitzWith.prod_fst
  have ht : LipschitzWith 1 (Prod.snd : Vec n × ℝ → ℝ) := LipschitzWith.prod_snd
  have hh := hf.prodMk (h.comp ht)
  rw [one_mul, sup_idem] at hh
  exact hh

private def graphEquiv {L : ℝ≥0} (hγ : LipschitzWith L γ) (hs : s ^ 2 = 1) :
    (Vec n × ℝ) ≃ₜ Vec (n + 1) where
  toFun := graphMap i γ s
  invFun := graphMapInv i γ s
  left_inv := graphMapInv_graphMap hs
  right_inv := graphMap_graphMapInv hs
  continuous_toFun := (graphMap_lipschitz hγ hs).continuous
  continuous_invFun := (graphMapInv_lipschitz hγ hs).continuous

private theorem map_graph_fold_le {V W : Set (Vec (n + 1))} {a : ℝ} {Q : Set (Vec n)}
    (T : Vec (n + 1) ≃L[ℝ] Vec (n + 1)) (hT : MeasurePreserving T volume volume)
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hs : s ^ 2 = 1)
    (hW : W = Set.image (T ∘ graphMap i γ s) (Q ×ˢ Ioo (-a) a))
    (hV : V ∩ W = Set.image (T ∘ graphMap i γ s) (Q ×ˢ Ioo 0 a)) :
    Measure.map (T ∘ graphMap i γ s ∘ absVert ∘ graphMapInv i γ s ∘ T.symm) (volumeOn W)
      ≤ (2 : ℝ≥0∞) • volumeOn V := by
  let E : MeasurableEquiv (Vec n × ℝ) (Vec (n + 1)) :=
    ((graphEquiv hγ hs (i := i)).trans T.toHomeomorph).toMeasurableEquiv
  let μ : Measure (Vec n × ℝ) := volume.prod volume
  have hE : MeasurePreserving E μ volume :=
    hT.comp (measurePreserving_graphMap hs hγ.continuous.measurable)
  let N : (Vec n × ℝ) → Vec n × ℝ := Prod.map id Neg.neg
  have hN : MeasurePreserving N μ μ :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hM : MeasurePreserving (E ∘ N ∘ E.symm) volume volume :=
    hE.comp (hN.comp (MeasurePreserving.symm E hE))
  let F : Vec (n + 1) → Vec (n + 1) := E ∘ absVert ∘ E.symm
  have hF : Measurable F :=
    hE.measurable.comp ((absVert_lipschitz (n := n)).continuous.measurable.comp E.symm.measurable)
  let Z : Set (Vec (n + 1)) := Set.image E (univ ×ˢ ({0} : Set ℝ))
  have hZ : volume Z = 0 := by
    have hvol := hE.measure_preimage_equiv Z
    rw [E.preimage_image] at hvol
    rw [← hvol, Measure.prod_prod, measure_singleton, mul_zero]
  apply Measure.le_iff.2
  intro A hA
  change Measure.map F (volumeOn W) A ≤ _
  rw [Measure.map_apply hF hA, volumeOn, Measure.restrict_apply (hF hA),
    Measure.smul_apply, volumeOn, Measure.restrict_apply hA]
  have hsub : (F ⁻¹' A) ∩ W ⊆ ((A ∩ V) ∪ (E ∘ N ∘ E.symm) ⁻¹' (A ∩ V)) ∪ Z := by
    intro x hx
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := hW ▸ hx.2
    have hFval : F (E (y, t)) = E (y, |t|) := by
      simp only [F, Function.comp_apply, MeasurableEquiv.symm_apply_apply, absVert]
    have ht' : E (y, t) = T (graphMap i γ s (y, t)) := rfl
    have hxA : E (y, |t|) ∈ A := by
      have he : F (T (graphMap i γ s (y, t))) ∈ A := hx.1
      rwa [← ht', hFval] at he
    change T (graphMap i γ s (y, t)) ∈ _
    rw [← ht']
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hta : -t < a := by
        have h := hy.2.1
        change -a < t at h
        linarith
      have hv : E (y, -t) ∈ V :=
        (show E (y, -t) ∈ V ∩ W from hV.symm ▸
          mem_image_of_mem (T ∘ graphMap i γ s) ⟨hy.1, neg_pos.mpr ht, hta⟩).1
      rw [abs_of_neg ht] at hxA
      exact Or.inl (Or.inr (by
        simp only [mem_preimage, Function.comp_apply, MeasurableEquiv.symm_apply_apply, N,
          Prod.map_apply, id_eq]
        exact ⟨hxA, hv⟩))
    · subst t
      exact Or.inr (mem_image_of_mem _ ⟨mem_univ _, rfl⟩)
    · have hv : E (y, t) ∈ V :=
        (show E (y, t) ∈ V ∩ W from hV.symm ▸
          mem_image_of_mem (T ∘ graphMap i γ s) ⟨hy.1, ht, hy.2.2⟩).1
      rw [abs_of_pos ht] at hxA
      exact Or.inl (Or.inl ⟨hxA, hv⟩)
  calc
    _ ≤ volume (((A ∩ V) ∪ (E ∘ N ∘ E.symm) ⁻¹' (A ∩ V)) ∪ Z) := measure_mono hsub
    _ ≤ _ := by
      refine (measure_union_le _ _).trans ?_
      rw [hZ, add_zero, smul_eq_mul, two_mul]
      exact (measure_union_le _ _).trans (add_le_add_right (hM.measure_preimage_le _) _)

/-- The ambient even fold in a graph chart, expressed in its linear frame. -/
@[expose] def graphFold (T : Vec (n + 1) ≃L[ℝ] Vec (n + 1)) (i : Fin (n + 1))
    (γ : Vec n → ℝ) (s : ℝ) : Vec (n + 1) → Vec (n + 1) :=
  T ∘ graphMap i γ s ∘ (fun z => (z.1, |z.2|)) ∘ graphMapInv i γ s ∘ T.symm

/-- The concrete even fold in a Lipschitz graph chart extends Sobolev functions
to the open symmetric chart, with value multiplicity at most two. -/
theorem exists_w1p_extension_graph_chart {V W : Set (Vec (n + 1))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (hin : HasLocalInwardDirections V)
    (T : Vec (n + 1) ≃L[ℝ] Vec (n + 1)) (hT : MeasurePreserving T volume volume)
    {a : ℝ} {Q : Set (Vec n)} (hWopen : IsOpen W) {L : ℝ≥0}
    (hγ : LipschitzWith L γ) (hs : s ^ 2 = 1)
    (hW : W = Set.image (T ∘ graphMap i γ s) (Q ×ˢ Ioo (-a) a))
    (hside : V ∩ W = Set.image (T ∘ graphMap i γ s) (Q ×ˢ Ioo 0 a))
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction V (ENNReal.ofReal p)) :
    ∃ v : W1pFunction W (ENNReal.ofReal p),
      v.toFun = u.toFun ∘ graphFold T i γ s ∧
      (∀ x j, v.grad x j = vecDot (u.grad (graphFold T i γ s x))
        (fderiv ℝ (graphFold T i γ s) x (basisVec j))) ∧
      EqOn v.toFun u.toFun (V ∩ W) ∧ EqOn v.grad u.grad (V ∩ W) ∧
      eLpNorm v.toFun (ENNReal.ofReal p) (volumeOn W) ≤
        (2 : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) ∧
      ∀ j, eLpNorm (fun x => v.grad x j) (ENNReal.ofReal p) (volumeOn W) ≤
        (ENNReal.ofReal (Real.sqrt ((n + 1 : ℕ) : ℝ) * (‖T.toContinuousLinearMap‖₊ * ((L + 1) * (1 + L)) * ‖T.symm.toContinuousLinearMap‖₊)) *
          (2 : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) := by
  let F := T ∘ graphMap i γ s ∘ absVert ∘ graphMapInv i γ s ∘ T.symm
  have hfold : LipschitzWith ((L + 1) * (1 + L))
      (graphMap i γ s ∘ absVert ∘ graphMapInv i γ s) := by
    simpa only [one_mul] using (graphMap_lipschitz hγ hs (i := i)).comp
      (absVert_lipschitz.comp (graphMapInv_lipschitz hγ hs))
  have hFL : LipschitzWith
      (‖T.toContinuousLinearMap‖₊ * ((L + 1) * (1 + L)) * ‖T.symm.toContinuousLinearMap‖₊) F :=
    (T.toContinuousLinearMap.lipschitzWith.comp hfold).comp T.symm.toContinuousLinearMap.lipschitzWith
  have hfix : EqOn F id (V ∩ W) := by
    intro x hx
    rw [hside] at hx
    obtain ⟨⟨y, t⟩, hy, rfl⟩ := hx
    simp only [F, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      graphMapInv_graphMap hs, absVert, abs_of_pos hy.2.1, id_eq]
  exact exists_w1p_extension_of_lipschitz_fold hV hb hin hWopen hFL hfix
    (C := 2) (by simpa only [ENNReal.coe_ofNat] using map_graph_fold_le T hT hγ hs hW hside) hp u

/-- A symmetric cylinder in which the domain is the upper side of a Lipschitz
graph in a volume-preserving linear frame. -/
structure LipschitzGraphChart {n : ℕ} (V : Set (Vec (n + 1))) where
  frame : Vec (n + 1) ≃L[ℝ] Vec (n + 1)
  frame_measurePreserving : MeasurePreserving frame volume volume
  axis : Fin (n + 1)
  sign : ℝ
  sign_sq : sign ^ 2 = 1
  profile : Vec n → ℝ
  lip : ℝ≥0
  profile_lipschitz : LipschitzWith lip profile
  base : Set (Vec n)
  base_open : IsOpen base
  height : ℝ
  height_pos : 0 < height
  upper_side : V ∩ Set.image (frame ∘ graphMap axis profile sign) (base ×ˢ Ioo (-height) height) =
    Set.image (frame ∘ graphMap axis profile sign) (base ×ˢ Ioo 0 height)

namespace LipschitzGraphChart

variable {V : Set (Vec (n + 1))}

/-- The open cylinder of a Lipschitz graph chart. -/
@[expose] def cylinder (A : LipschitzGraphChart V) : Set (Vec (n + 1)) :=
  Set.image (A.frame ∘ graphMap A.axis A.profile A.sign) (A.base ×ˢ Ioo (-A.height) A.height)

private def equiv (A : LipschitzGraphChart V) : (Vec n × ℝ) ≃ₜ Vec (n + 1) :=
  (graphEquiv (i := A.axis) A.profile_lipschitz A.sign_sq).trans A.frame.toHomeomorph

/-- The symmetric cylinder is open. -/
theorem isOpen_cylinder (A : LipschitzGraphChart V) : IsOpen A.cylinder :=
  A.equiv.isOpenMap _ (A.base_open.prod isOpen_Ioo)

/-- A chart yields an inward translation at each frontier point it covers. -/
theorem exists_inward_direction (A : LipschitzGraphChart V) {x : Vec (n + 1)}
    (hx : x ∈ frontier V) (hxA : x ∈ A.cylinder) :
    ∃ (O : Set (Vec (n + 1))) (e : Vec (n + 1)) (δ : ℝ),
      IsOpen O ∧ x ∈ O ∧ 0 < δ ∧
        ∀ y ∈ closure V ∩ O, ∀ t : ℝ, 0 < t → t < δ → y + t • e ∈ V := by
  let O := Set.image A.equiv (A.base ×ˢ Ioo (-(A.height / 2)) (A.height / 2))
  have hOp : IsOpen O := A.equiv.isOpenMap _ (A.base_open.prod isOpen_Ioo)
  have hOA : O ⊆ A.cylinder := by
    rintro _ ⟨⟨z, t⟩, hz, rfl⟩
    exact ⟨(z, t), ⟨hz.1, by linarith [hz.2.1, A.height_pos],
      by linarith [hz.2.2, A.height_pos]⟩, rfl⟩
  have hclosure : closure V ∩ A.cylinder ⊆ Set.image A.equiv (univ ×ˢ Ici (0 : ℝ)) := by
    refine A.isOpen_cylinder.closure_inter.trans (closure_minimal ?_ ?_)
    · rw [show V ∩ A.cylinder = _ from A.upper_side]
      change Set.image A.equiv (A.base ×ˢ Ioo 0 A.height) ⊆ Set.image A.equiv (univ ×ˢ Ici 0)
      exact image_mono (fun _ h => ⟨mem_univ _, h.2.1.le⟩)
    · exact A.equiv.isClosedMap _ (isClosed_univ.prod isClosed_Ici)
  have hxO : x ∈ O := by
    have hx' : x ∈ Set.image A.equiv (A.base ×ˢ Ioo (-A.height) A.height) := hxA
    obtain ⟨⟨z, t⟩, hz, hzx⟩ := hx'
    obtain ⟨w, hw, he⟩ := hclosure ⟨frontier_subset_closure hx, hxA⟩
    have hq : w = (z, t) := A.equiv.injective (he.trans hzx.symm)
    subst w
    have hxt : 0 ≤ t := hw.2
    have htn : ¬ 0 < t := by
      intro ht
      have hu : IsOpen (V ∩ A.cylinder) := by
        rw [show V ∩ A.cylinder = _ from A.upper_side]
        exact A.equiv.isOpenMap _ (A.base_open.prod isOpen_Ioo)
      have hmem : x ∈ V ∩ A.cylinder := by
        rw [show V ∩ A.cylinder = _ from A.upper_side, ← hzx]
        exact mem_image_of_mem A.equiv ⟨hz.1, ht, hz.2.2⟩
      exact hx.2 (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (hu.mem_nhds hmem) inter_subset_left))
    have heq : t = 0 := le_antisymm (not_lt.mp htn) hxt
    exact ⟨(z, t), ⟨hz.1, by rw [heq]; constructor <;> linarith [A.height_pos]⟩, hzx⟩
  refine ⟨O, A.frame (A.sign • basisVec A.axis), A.height / 2, hOp, hxO,
    half_pos A.height_pos, ?_⟩
  intro y hy τ hτ hτa
  have hyA : y ∈ closure V ∩ A.cylinder := ⟨hy.1, hOA hy.2⟩
  obtain ⟨⟨z, t⟩, hz, rfl⟩ := hy.2
  obtain ⟨w, hw, he⟩ := hclosure hyA
  have hq : w = (z, t) := A.equiv.injective he
  subst w
  have ht : 0 ≤ t := hw.2
  change A.frame (graphMap A.axis A.profile A.sign (z, t)) +
    τ • A.frame (A.sign • basisVec A.axis) ∈ V
  rw [← map_smul, ← map_add, ← graphMap_add_right]
  exact (show A.frame (graphMap A.axis A.profile A.sign (z, t + τ)) ∈ V ∩ A.cylinder from
    A.upper_side.symm ▸ mem_image_of_mem (A.frame ∘ graphMap A.axis A.profile A.sign)
      ⟨hz.1, by linarith, by linarith [hz.2.2]⟩).1

end LipschitzGraphChart

/-- Every frontier point lies in a chart with a Lipschitz graph in some frame. -/
@[expose] def HasLipschitzGraphBoundary {n : ℕ} (V : Set (Vec (n + 1))) : Prop :=
  ∀ x ∈ frontier V, ∃ A : LipschitzGraphChart V, x ∈ A.cylinder

/-- Graph-chart domains satisfy the local inward-shift criterion for density. -/
theorem HasLipschitzGraphBoundary.hasLocalInwardDirections {V : Set (Vec (n + 1))}
    (hV : HasLipschitzGraphBoundary V) : HasLocalInwardDirections V := by
  intro x hx
  obtain ⟨A, hA⟩ := hV x hx
  exact A.exists_inward_direction hx hA

/-- EllipticRegularityLean's smooth graph charts give Lipschitz charts for any C¹ boundary. -/
theorem hasLipschitzGraphBoundary_of_hasC1Boundary {V : Set (Vec (n + 1))}
    (hV : IsOpen V) (hc : HasC1Boundary V) : HasLipschitzGraphBoundary V := by
  intro x hx
  obtain ⟨A, hxA⟩ := exists_graphChart hV hc hx
  let B : LipschitzGraphChart V := {
    frame := ContinuousLinearEquiv.refl ℝ _
    frame_measurePreserving := MeasurePreserving.id _
    axis := A.i
    sign := A.sgn
    sign_sq := A.sgn_sq
    profile := A.γ
    lip := ⟨A.L * Real.sqrt n, by positivity [A.L_nonneg]⟩
    profile_lipschitz := LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.dist_eq, dist_eq_norm]
      exact (A.γ_lip y z).trans <| by
        change A.L * vecEuclideanNorm (y - z) ≤ (A.L * Real.sqrt n) * ‖y - z‖
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _) A.L_nonneg
    base := euclideanBall A.c A.r
    base_open := isOpen_euclideanBall _ _
    height := A.a
    height_pos := A.a_pos
    upper_side := A.inter_eq }
  exact ⟨B, hxA⟩

/-- The restrictions of ambient compact smooth functions are dense in H¹ on a
bounded Lipschitz graph domain, with convergence of values and Euclidean gradients. -/
theorem exists_tendsto_compact_smooth_approx_h1 {V : Set (Vec (n + 1))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (hc : HasLipschitzGraphBoundary V)
    (u : H1Function V) :
    ∃ φ : ℕ → Vec (n + 1) → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧
      (∀ k, HasCompactSupport (φ k)) ∧
      Tendsto (fun k => w1pPairNorm V 2 (φ k - u.toFun) (classicalGradient (φ k) - u.grad))
        atTop (𝓝 0) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let v : W1pFunction V (ENNReal.ofReal 2) := h2.symm ▸ u.toW1pFunction
  have hv : v.toFun = u.toFun ∧ v.grad = u.grad := by
    unfold v
    generalize ENNReal.ofReal (2 : ℝ) = q at h2 ⊢
    subst q
    exact ⟨rfl, rfl⟩
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hs hcmp hlt using fun k : ℕ => exists_compact_smooth_approx_of_local_inward_directions
    hV hb hc.hasLocalInwardDirections (by norm_num : (1 : ℝ) ≤ 2) v (hε k)
  refine ⟨φ, hs, hcmp, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) fun k => ?_
  simpa only [hv.1, hv.2] using (hlt k).le

end IsotropicDrift.Foundations.Extension

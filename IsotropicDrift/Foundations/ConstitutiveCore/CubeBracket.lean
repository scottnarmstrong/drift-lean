/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutPairing
public import IsotropicDrift.Foundations.ConstitutiveCore.StripGeometry
public import IsotropicDrift.Frozen.Defs.IsSolZero
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.CoarseGrained.Inversion

/-!
# Splitting the one-cube constitutive bracket

On the portion of a retained cube outside its saturated strip, both
fill corrections cancel and the two coefficients agree. The remaining
term is the dual minimizer residual (Section 11).
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U Q : Set (Vec d)} {kit : Kit d}

private theorem setIntegral_const_vecDot_grad (hQ : Bornology.IsBounded Q)
    (e : Vec d) (φ : H10Function Q) :
    ∫ x in Q, vecDot e (φ.grad x) = 0 := by
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  simp only [vecDot]
  rw [integral_finsetSum _ (fun i _ => ((φ.gradMemL2 i).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, setIntegral_grad_h10_eq_zero hQ φ, mul_zero,
    Finset.sum_const_zero]

/-- An admissible current at normal load `e) annihilates zero-trace
gradients (Section 11). -/
theorem setIntegral_admissible_current_grad_zero (hQ : Bornology.IsBounded Q)
    (e : Vec d) {j : Vec d → Vec d} (hj : IsSolZero Q j) (φ : H10Function Q) :
    ∫ x in Q, vecDot (e + j x) (φ.grad x) = 0 := by
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  have he : MemVectorL2On Q (fun _ => e) := fun i => memLp_const (e i)
  have hx (x : Vec d) : vecDot (e + j x) (φ.grad x) =
      vecDot e (φ.grad x) + vecDot (j x) (φ.grad x) := add_dotProduct _ _ _
  simp only [hx]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2On he φ.gradMemL2)
    (integrableOn_vecDot_of_memVectorL2On hj.1 φ.gradMemL2),
      setIntegral_const_vecDot_grad hQ e φ, hj.2 φ.toH1Function, add_zero]

private theorem fillBalls_three_subset_ten (hH : IsAdmissibleHierarchy p.S N H) :
    fillBalls H 3.6 ⊆ fillBalls H 10 := by
  intro x hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
  exact (show vecEuclideanNorm (x - β.center) < 3.6 * (cRad d * β.radius) from hxβ).trans
    (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))

private theorem no_ten_mem_of_uStar_eq_zero (hH : IsAdmissibleHierarchy p.S N H)
    (hu : uStar H U = 0) {x : Vec d} (hx : x ∈ U) : x ∉ fillBalls H 10 := by
  intro ht
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp ht
  have he := expanded_radius_le_uStar hH hβ ⟨x, hxβ, hx⟩
  rw [hu] at he
  exact (expanded_radius_pos hH hβ).not_ge he

/-- The exact integral identity in the strip step at Section 11. -/
theorem setIntegral_constitutive_bracket_split
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U)
    (hUb : Bornology.IsBounded U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep)
    (G V W : H1Function U) (hw : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hW : W.toFun = fun x => G x + cutFill kit H U (fun y => V y - G y) x)
    {c : Vec d → Mat d} {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U))
    (hq : VecMemLp 2 U (fun x => matVecMul (c x) (V.grad x)))
    (heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (c x) (V.grad x)) (φ.grad x) = ∫ x in U, F x * φ x)
    {y : Vec d} {l σ : ℝ} (hQU : cube y l ⊆ U) (w : H1Function (cube y l))
    (e : Vec d) {j : Vec d → Vec d} (hj : IsSolZero (cube y l) j) :
    let Q := cube y l
    let B := faceModified p.K H Q σ c
    let s := (p.K.rSep + 4) * uStar H U
    let M := Q ∩ saturateTen H (Q ∩ faceStrip Q s)
    let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F
    let J := fun x => e + j x
    (∫ x in Q, vecDot (qhat x) (w.grad x) - vecDot (J x) (W.grad x)) =
      (∫ x in Q \ M, vecDot (V.grad x) (matVecMul (B x).transpose (w.grad x) - J x)) +
      ∫ x in M, vecDot (qhat x) (w.grad x) - vecDot (J x) (W.grad x) := by
  intro Q B s M qhat J
  let q := fun x => matVecMul (c x) (V.grad x)
  let S := saturateTen H (Q ∩ faceStrip Q s)
  let E := Q \ M
  have hQo : IsOpen Q := PoincareForms.isOpen_cube y l
  have hQb := (PoincareForms.isOpenBoundedConvexDomain_cube y l).isBoundedDomain.isBounded
  have hS : IsOpen S :=
    isOpen_saturateTen (hQo.inter (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hM : MeasurableSet M := (hQo.inter hS).measurableSet
  have hE : MeasurableSet E := hQo.measurableSet.diff hM
  have hEQ : E ⊆ Q := sdiff_subset
  have hEU : E ⊆ U := hEQ.trans hQU
  have hRs : 0 < p.K.rSep + 4 := by
    have h : 0 ≤ 24 * cRad d := by unfold cRad; positivity
    linarith only [h.trans p.K.rSep_ge]
  have hSat : ∀ x ∈ E, x ∈ fillBalls H 10 → connectedComponentIn (fillBalls H 10) x ⊆ E := by
    intro x hx xH
    by_cases hu : uStar H U = 0
    · exact (no_ten_mem_of_uStar_eq_zero hH hu (hEU hx) xH).elim
    · have hs : 0 < s := mul_pos hRs (lt_of_le_of_ne (uStar_nonneg hH) (Ne.symm hu))
      have hx' : x ∈ Q \ S := ⟨hx.1, fun hh => hx.2 ⟨hx.1, hh⟩⟩
      exact fun z hz => by
        have h := comp_subset_cube_sdiff_saturateTen hs hx' xH hz
        exact ⟨h.1, fun hh => h.2 hh.2⟩
  obtain ⟨hqhat, _, hqp⟩ := constitutiveQhat_weak_and_local_pairing hH hU.1 hUb hsupp hflat hq hF heq
  have hQPair := hqp hE hEU hEQ (fun x hx hxH _ => hSat x hx hxH) w
  have hJ0 : ∀ φ : H10Function Q, ∫ x in Q, vecDot (J x) (φ.grad x) = 0 :=
    setIntegral_admissible_current_grad_zero hQb e hj
  have hJPair := setIntegral_cutFill_change_eq_zero hstand hfill hH hU hfin G V W hw hW
    hE hEU hQo hEQ (fun x hx hxH z hz => hSat x hx (fillBalls_three_subset_ten hH hxH)
      (connectedComponentIn_mono _ (fillBalls_three_subset_ten hH) hz.2)) hJ0
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQb.measure_lt_top.ne
  have hJ : MemVectorL2On Q J := fun i => (memLp_const (e i)).add (hj.1 i)
  have hiq (v : Vec d → Vec d) (hv : MemVectorL2On U v) :
      IntegrableOn (fun x => vecDot (v x) (w.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2On (fun i => (hv i).mono_measure
      (Measure.restrict_mono_set volume hQU)) w.gradMemL2
  have hiJ (v : H1Function U) : IntegrableOn (fun x => vecDot (J x) (v.grad x)) Q :=
    integrableOn_vecDot_of_memVectorL2On hJ (fun i => (v.gradMemL2 i).mono_measure
      (Measure.restrict_mono_set volume hQU))
  have hpJ : (∫ x in E, vecDot (J x) (W.grad x)) = ∫ x in E, vecDot (J x) (V.grad x) := by
    simp only [show ∀ x, vecDot (J x) (W.grad x - V.grad x) =
      vecDot (J x) (W.grad x) - vecDot (J x) (V.grad x) from fun _ => dotProduct_sub _ _ _] at hJPair
    rw [integral_sub ((hiJ W).mono_set hEQ) ((hiJ V).mono_set hEQ)] at hJPair
    exact sub_eq_zero.mp hJPair
  have hB : EqOn B c E := by
    intro x hx
    apply faceModified_eq_of_away_from_frontier hH hQU
    intro b hb
    apply le_of_not_gt
    intro hdist
    exact hx.2 ⟨hx.1, Or.inl ⟨hx.1, mem_iUnion₂.mpr ⟨b, hb, hdist⟩⟩⟩
  have hext : EqOn (fun x => vecDot (V.grad x) (matVecMul (B x).transpose (w.grad x) - J x))
      (fun x => vecDot (q x) (w.grad x) - vecDot (J x) (V.grad x)) E := by
    intro x hx
    dsimp only []
    rw [hB hx]
    change V.grad x ⬝ᵥ ((c x)ᵀ *ᵥ w.grad x - J x) =
      ((c x) *ᵥ V.grad x) ⬝ᵥ w.grad x - J x ⬝ᵥ V.grad x
    rw [dotProduct_sub, dotProduct_comm (V.grad x) (J x), dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]
  have heInt := setIntegral_congr_fun (μ := volume) hE hext
  have hInt : IntegrableOn (fun x => vecDot (qhat x) (w.grad x) - vecDot (J x) (W.grad x)) Q :=
    (hiq qhat hqhat).sub (hiJ W)
  rw [← integral_inter_add_sdiff hM hInt, add_comm]
  rw [inter_eq_right.mpr (show M ⊆ Q from inter_subset_left), heInt]
  rw [integral_sub ((hiq qhat hqhat).mono_set hEQ) ((hiJ W).mono_set hEQ),
    integral_sub ((hiq q hq).mono_set hEQ) ((hiJ V).mono_set hEQ), hQPair, hpJ]

end IsotropicDrift.Foundations.ConstitutiveCore

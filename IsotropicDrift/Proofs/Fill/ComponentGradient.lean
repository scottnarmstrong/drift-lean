/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentSobolev
import IsotropicDrift.Proofs.Fill.BallOscillation
import IsotropicDrift.Proofs.Fill.GradientComposition
import IsotropicDrift.Proofs.Fill.GradientUniform
import IsotropicDrift.Proofs.Fill.LocalOscillation
import IsotropicDrift.Proofs.Fill.HierarchyL2
import IsotropicDrift.Proofs.Fill.FieldStep
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry

/-!
# The whole-component Lipschitz estimate

The range of each input iterate on a sampling ball is controlled
by the original data on a slightly larger ball. At each point
only one cutoff gradient contributes to the final gradient bound.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isOpen_fillBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- The whole-component fill has a dimensional essential supremum bound
on its weak gradient, independent of the number of generations. -/
theorem hierarchyComponentFill_gradient_top (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        let D := fillBalls (↑I) 3.6
        ∀ (w v : H1Function D), v.toFun = hierarchyComponentFill I n D w →
          vecLpNorm ⊤ D v.grad ≤ ENNReal.ofReal C * vecLpNorm ⊤ D w.grad := by
  obtain ⟨C₀, hC₀, hOsc⟩ := exists_fillBall_oscillation (d := d) (by omega)
  let K : ℝ := (0.99 * 3.46 - 3.30)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; norm_num
  let C := 1 + (2 * C₀ * 3.59) * K
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyFillCutoff_bounds hd) (hierarchyFill_radius_gap hd))
  intro _ _ _ hSep ⟨hCut, hGap⟩ n H I hH hI D w v hv
  by_cases hfin : vecLpNorm ⊤ D w.grad = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hC)).ne']
    exact le_top
  let l := (vecLpNorm ⊤ D w.grad).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have hD := isOpen_fillBalls (↑I : Set (Label d)) 3.6
  have hDfin := volume_fillBalls_ne_top I.finite_toSet 3.6
  let : IsFiniteMeasure (volumeOn D) := isFiniteMeasure_restrict.mpr hDfin
  let r := fun β : Label d => cRad d * β.radius
  let a := fun β : Label d => (r β).toNNReal
  let A := fun β => eAnnulus β.center (3.30 * r β) (3.58 * r β)
  let B := fun β => eBall β.center (3.58 * r β)
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 3.30 3.46 3.50 3.58
  let M := fun β u => integralAverage (A β) u
  let F := fun β u => fillScalarStep (ξ β) (M β u) u
  let z := fillThrough I F
  have hcd : 0 < cRad d := by unfold cRad; positivity
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β := mul_pos hcd (hH.1.1 _ (hI hβ)).1
  have ha (β : Label d) (hβ : β ∈ I) : (a β : ℝ) = r β := Real.coe_toNNReal _ (hr β hβ).le
  have hA (β : Label d) (hβ : β ∈ I) : A β ⊆ B β ∧ 0 < volume (A β) ∧ volume (A β) ≠ ∞ := by
    have hh : 0 < 3.30 * r β := mul_pos (by norm_num) (hr β hβ)
    have hg : 3.30 * r β < 3.58 * r β := mul_lt_mul_of_pos_right (by norm_num) (hr β hβ)
    refine ⟨fun _ hx => hx.2, (Foundations.Neumann.isOpen_roundAnnulus ..).measure_pos volume
      (Foundations.Neumann.roundAnnulus_nonempty (by omega) _ hh.le hg), ?_⟩
    exact ne_top_of_le_ne_top (volume_eBall_ne_top _ _) (measure_mono (fun _ hx => hx.2 : A β ⊆ B β))
  have hDball (β : Label d) (hβ : β ∈ I) {p : ℝ} (hp : p ≤ 3.6) :
      eBall β.center (p * r β) ⊆ D := fun _ hx =>
    mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (_ - β.center) < p * r β from hx).trans_le
      (mul_le_mul_of_nonneg_right hp (hr β hβ).le)⟩
  have hcut (β : Label d) (hβ : β ∈ I) := hCut n H (↑I) hH hI I.finite_toSet
    3.30 3.46 3.50 3.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hL (β : Label d) (hβ : β ∈ I) :
      0 ≤ (0.99 * 3.46 * r β - 3.30 * r β)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
  have hξOff (β : Label d) (hβ : β ∈ I) (x : Vec d) (hx : x ∉ B β) : ξ β x = 0 := by
    apply (hcut β hβ).2.2.2.2.1
    exact fun hy => hx ((show vecEuclideanNorm (x - β.center) < 3.46 * r β from hy).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
  have hξA (β : Label d) (hβ : β ∈ I) (x : Vec d) (hx : x ∉ A β) :
      classicalGradient (ξ β) x = 0 :=
    fillCutoff_gradient_eq_zero_off_annulus (hr β hβ).le (by norm_num)
      (hcut β hβ).2.1 (hcut β hβ).2.2.1 (hcut β hβ).2.2.2.2.1 x hx
  have hDisj (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hne : β ≠ γ) (hj : β.generation = γ.generation) : Disjoint (B β) (B γ) :=
    fillSamplingBalls_disjoint hH ((mul_le_mul_of_nonneg_right (by norm_num : (3.58 : ℝ) ≤ 9)
      hcd.le).trans hSep) (hI hβ) (hI hγ) hne hj
  obtain ⟨u, hu⟩ := FillIIInput.exists_exact_extension w (Or.inl rfl)
  have huGrad := fillGrad_ae_eq_of_toFun_ae_eq hD u w (by
    apply ae_restrict_of_forall_mem hD.measurableSet
    intro x hx
    rw [hu, indicator_of_mem hx])
  let Z := fun (β : Label d) => z β.generation u
  let G := fun β x => (M β (Z β) - Z β x) • classicalGradient (ξ β) x
  let W := fun β (Y : Vec d → Vec d) x => (1 - ξ β x) • Y x + G β x
  have hStage (j : ℕ) :
      ∃ t : H1Function D, t.toFun = z j u ∧ t.grad = fillThrough I W j u.grad := by
    apply fillThrough_gradient I F W u ?_ j
    intro j β hβ hj t ht
    have hSupp (x : Vec d) (hx : x ∈ tsupport (ξ β)) :
        x ∈ eBall β.center (3.50 * r β) :=
      ((hcut β hβ).2.2.2.1 hx).trans_lt (mul_lt_mul_of_pos_right (by norm_num) (hr β hβ))
    have hCompact : HasCompactSupport (ξ β) := by
      have hp : 0 ≤ 3.46 * r β := mul_nonneg (by norm_num) (hr β hβ).le
      have he : closedEBall β.center (3.46 * r β) = euclideanClosedBall β.center (3.46 * r β) := by
        ext x
        exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hp).symm
      exact (isCompact_euclideanClosedBall _ hp).of_isClosed_subset isClosed_closure
        ((hcut β hβ).2.2.2.1.trans he.subset)
    obtain ⟨f, hf, hgrad, _⟩ := fillScalarStep_h1 hD t (M β t) (hcut β hβ).1
      (hL β hβ) (hcut β hβ).2.1 hCompact (fun x hx => hDball β hβ (by norm_num) (hSupp x hx))
    refine ⟨f, hf, ?_⟩
    have hzt : t.toFun = Z β := ht.trans (congrArg (fun k => z k u) hj.symm)
    change f.grad = fun x => (1 - ξ β x) • t.grad x + G β x
    rw [hgrad]
    funext x
    change (1 - ξ β x) • t.grad x + (M β t.toFun - t.toFun x) • classicalGradient (ξ β) x =
      (1 - ξ β x) • t.grad x + (M β (Z β) - Z β x) • classicalGradient (ξ β) x
    rw [hzt]
  obtain ⟨t, ht, hGt⟩ := hStage (n + 1)
  have hMean (f : Vec d → ℝ) (j : ℕ) :
      fillScalarThrough I ξ M j f = fillScalarThrough I ξ (componentFillMean D) j f := by
    classical
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [fillScalarThrough, fillThrough] at ih ⊢
      funext x
      rw [ih]
      simp only [fillGeneration]
      apply congrArg (_ + ·)
      apply Finset.sum_congr rfl
      intro β hβ
      have hβ' := (Finset.mem_filter.mp hβ).1
      rw [componentFillMean, ite_eq_left
        (closedFillBall_subset_componentUnion hβ' (hH.1.1 _ (hI hβ')).1)]
  have hEq : t.toFun = v.toFun := by
    rw [ht, hv, hu]
    exact hMean _ _
  have hGv := fillGrad_ae_eq_of_toFun_ae_eq hD v t (Eventually.of_forall fun x => congrFun hEq.symm x)
  have hBound : ∀ᵐ x ∂volumeOn D, vecEuclideanNorm (u.grad x) ≤ l := by
    have hm := w.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable
    have hh := ENNReal.ae_le_essSup (μ := volumeOn D) (fun x => ‖vecEuclideanNorm (w.grad x)‖ₑ)
    change ∀ᵐ x ∂volumeOn D, ‖vecEuclideanNorm (w.grad x)‖ₑ ≤
      eLpNormEssSup (fun x => vecEuclideanNorm (w.grad x)) (volumeOn D) at hh
    rw [← eLpNorm_exponent_top hm] at hh
    filter_upwards [hh, huGrad] with x hx he
    have hb := ENNReal.toReal_mono hfin hx
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), ← he] at hb
    exact hb
  have hErr (β : Label d) (hβ : β ∈ I) :
      ∀ᵐ x ∂volumeOn D, vecEuclideanNorm (G β x) ≤ (2 * C₀ * 3.59) * K * l := by
    let T := eBall β.center (3.59 * r β)
    let U := eBall β.center (3.58 * r β + 2 * 3.58 * fillRadiusSum I a β.generation)
    have hBudget : fillRadiusSum I a β.generation ≤ ((1 / 10000) / (1 - 1 / 10000)) * r β := by
      have hb := fillRadiusSum_le I a (by norm_num : 0 ≤ (1 / 10000 : ℝ)) (by norm_num)
        (fun σ hσ τ hτ hj => by
          rw [ha σ hσ, ha τ hτ]
          exact hGap n H hH σ (hI hσ) τ (hI hτ) hj) β.generation hβ le_rfl
      simpa only [ha β hβ] using hb
    have hUT : U ⊆ T := by
      intro x hx
      change vecEuclideanNorm (x - β.center) < 3.59 * r β
      change vecEuclideanNorm (x - β.center) < _ at hx
      have he := (hr β hβ).le
      linarith only [hx, hBudget, he]
    have hTD : T ⊆ D := hDball β hβ (by norm_num)
    let uT := u.restrict (isOpen_fillBall _ _) hTD
    obtain ⟨m, hInt⟩ := hOsc β.center (mul_pos (by norm_num : 0 < (3.59 : ℝ)) (hr β hβ))
      uT l hl (ae_restrict_of_ae_restrict_of_subset hTD hBound)
    have hInput : ∀ j, ∀ γ ∈ I, IntegrableOn (z j u) (A γ) := by
      intro j γ hγ
      obtain ⟨g, hg, _⟩ := hStage j
      rw [← hg]
      exact (g.memL2.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono_set volume ((hA γ hγ).1.trans (hDball γ hγ (by norm_num))))
    have hLocal := fillScalarThrough_local_interval I a (p := 3.58) (by norm_num) ξ A
      (fun γ hγ => by rw [ha γ hγ]; exact hA γ hγ)
      (fun γ hγ => (hcut γ hγ).2.1)
      (fun γ hγ => by rw [ha γ hγ]; exact hξOff γ hγ)
      (fun γ hγ σ hσ => by rw [ha γ hγ, ha σ hσ]; exact hDisj γ hγ σ hσ)
      u hInput β.center (3.58 * r β) β.generation
      (ae_restrict_of_ae_restrict_of_subset hUT hInt)
    have hIn := ae_restrict_of_ae_restrict_of_subset (hA β hβ).1 hLocal
    have hAvg := fillAverage_mem_Icc (hA β hβ).2.1 (hA β hβ).2.2 (hInput _ β hβ) hIn
    have hAn : (volumeOn D).restrict (A β) = volumeOn (A β) :=
      Measure.restrict_restrict_of_subset ((hA β hβ).1.trans (hDball β hβ (by norm_num)))
    have hLoc : ∀ᵐ x ∂volumeOn D, x ∈ A β →
        Z β x ∈ Icc (m - C₀ * (3.59 * r β) * l) (m + C₀ * (3.59 * r β) * l) := by
      have hm : MeasurableSet (A β) := (Foundations.Neumann.isOpen_roundAnnulus ..).measurableSet
      apply (ae_restrict_iff' hm).mp
      rwa [hAn]
    filter_upwards [hLoc] with x hx
    by_cases hxA : x ∈ A β
    · have hdif : |M β (Z β) - Z β x| ≤ (2 * C₀ * 3.59) * r β * l := by
        have h₁ := (hx hxA).1
        have h₂ := (hx hxA).2
        exact abs_le.mpr ⟨by linarith only [h₁, h₂, hAvg.1, hAvg.2],
          by linarith only [h₁, h₂, hAvg.1, hAvg.2]⟩
      have hgrad : vecEuclideanNorm (classicalGradient (ξ β) x) ≤ K / r β := by
        have hh := (hcut β hβ).2.2.2.2.2.1 x
        change vecEuclideanNorm (classicalGradient (ξ β) x) ≤
          (0.99 * 3.46 * r β - 3.30 * r β)⁻¹ at hh
        rwa [← sub_mul, mul_inv, ← div_eq_mul_inv] at hh
      change vecEuclideanNorm ((M β (Z β) - Z β x) • classicalGradient (ξ β) x) ≤ _
      rw [vecEuclideanNorm_smul]
      refine (mul_le_mul hdif hgrad (vecEuclideanNorm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀)
          (by norm_num)) (hr β hβ).le) hl)).trans_eq ?_
      field_simp [(hr β hβ).ne']
    · change vecEuclideanNorm ((M β (Z β) - Z β x) • classicalGradient (ξ β) x) ≤ _
      rw [hξA β hβ x hxA, smul_zero, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      positivity
  have hUnique (x : Vec d) (β : Label d) (hβ : β ∈ I) (γ : Label d) (hγ : γ ∈ I)
      (hβ' : G β x ≠ 0) (hγ' : G γ x ≠ 0) : β = γ := by
    have hMem (τ : Label d) (hτ : τ ∈ I) (h : G τ x ≠ 0) : x ∈ A τ :=
      by
        by_contra hx
        exact h (by simp only [G, hξA τ hτ x hx, smul_zero])
    have hEarlier (σ : Label d) (hσ : σ ∈ I) (τ : Label d) (hτ : τ ∈ I)
        (hgen : σ.generation < τ.generation) (hσx : G σ x ≠ 0) : G τ x = 0 := by
      have hm : x ∈ eBall σ.center (3.50 * r σ) := by
        by_contra hn
        have he := (hcut σ hσ).2.2.2.2.1 x (fun hx' => hn
          ((show vecEuclideanNorm (x - σ.center) < 3.46 * r σ from hx').trans_le
            (mul_le_mul_of_nonneg_right (by norm_num) (hr σ hσ).le)))
        have hg : classicalGradient (ξ σ) x = 0 :=
          fillGradient_eq_zero_of_cutoff_eq_zero (fun y => ((hcut σ hσ).2.1 y).1) he
        exact hσx (by simp only [G, hg, smul_zero])
      obtain ⟨k, hk⟩ := fillCutoff_constant_on_earlier (by norm_num : (3.46 : ℝ) ≤ 3.58)
        (by norm_num : (3.50 : ℝ) ≤ 3.58) (by norm_num : (0 : ℝ) < 3.58)
        hσ hτ hgen (hr σ hσ) (hr τ hτ) (hcut τ hτ).2.2.2.2.1 (hcut τ hτ).2.2.2.2.2.2
      have hg : classicalGradient (ξ τ) x = 0 := fillGradient_eq_zero_of_eqOn (isOpen_fillBall _ _) hm
        (fun y hy => (hk y hy).trans (hk x hm).symm)
      simp only [G, hg, smul_zero]
    rcases lt_trichotomy β.generation γ.generation with h | h | h
    · exact (hγ' (hEarlier β hβ γ hγ h hβ')).elim
    · by_contra hne
      exact Set.disjoint_left.mp (hDisj β hβ γ hγ hne h) ((hA β hβ).1 (hMem β hβ hβ')) ((hA γ hγ).1 (hMem γ hγ hγ'))
    · exact (hβ' (hEarlier γ hγ β hβ h hγ')).elim
  have hPoint : ∀ᵐ x ∂volumeOn D, vecEuclideanNorm (v.grad x) ≤ C * l := by
    filter_upwards [hBound, hGv, I.eventually_all.mpr hErr] with x hx he hg
    rw [he, hGt]
    have h := fillThrough_gradient_uniform I B ξ G
      (fun β hβ y hy => ⟨hξOff β hβ y hy,
        by simp only [G, hξA β hβ y (fun hm => hy ((hA β hβ).1 hm)), smul_zero]⟩)
      hDisj u.grad x hx (by positivity : 0 ≤ (2 * C₀ * 3.59) * K * l)
      (fun β hβ => (hcut β hβ).2.1 x) hg (hUnique x) (n + 1)
    exact h.trans_eq (by dsimp [C]; ring)
  rw [vecLpNorm, eLpNorm_exponent_top v.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable]
  have he : eLpNormEssSup (fun x => vecEuclideanNorm (v.grad x)) (volumeOn D) ≤ ENNReal.ofReal (C * l) := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hPoint] with x hx
    rwa [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  refine he.trans_eq ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans hC), ENNReal.ofReal_toReal hfin]

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.ChildBounds
import IsotropicDrift.Foundations.GradientCore.ChildIteration
import IsotropicDrift.Foundations.GradientCore.Depth
import IsotropicDrift.Foundations.GradientCore.Cutoff
import IsotropicDrift.Foundations.GradientCore.GradientOutput

/-! # Iteration of the parent estimate for an increasing pair -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem ballEnergy_indicator_eq_of_subset (f : Vec d → Vec d)
    {W : Set (Vec d)} {x : Vec d} {r : ℝ} (h : eBall x r ⊆ W) :
    ballEnergy (W.indicator f) x r = ballEnergy f x r := by
  unfold ballEnergy
  congr 1
  apply setLIntegral_congr_fun (isOpen_eBall x r).measurableSet
  intro y hy
  change ENNReal.ofReal (vecNormSq (W.indicator f y)) = _
  rw [indicator_of_mem (h hy)]

private theorem indicator_density_integrable (f : Vec d → Vec d)
    {U : Set (Vec d)} (hU : MeasurableSet U)
    (hf : Integrable (fun x => vecNormSq (f x)) volume) :
    Integrable (fun x => vecNormSq (U.indicator f x)) volume := by
  apply (hf.indicator hU).congr
  apply ae_of_all
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    change _ = vecNormSq (U.indicator f x)
    rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    change 0 = vecNormSq (U.indicator f x)
    rw [indicator_of_notMem hx]
    simp [vecNormSq_eq_sum_sq]

private theorem sum_child_combined {ι : Type*} {E J : ι → ℝ≥0∞}
    {bE bJ m F : ℝ≥0∞} (hE : ∑' i, E i ≤ m * (bE + bJ))
    (hJ : ∑' i, J i ≤ F * bJ) :
    ∑' i, (E i + J i) ≤ (m + F) * (bE + bJ) := by
  rw [ENNReal.tsum_add, add_mul]
  exact add_le_add hE (hJ.trans (mul_le_mul_right le_add_self F))

/-- The increasing-pair moment bound of Section 8.
The parent bound is e.grad.O with E(O) and J(O) exactly as in Section 8.
The retained child attachments are from Section 7, and the
increasing-pair buffer and separation are from Section 7 and Section 8.
The degree loss is exponential in (n+10)^2. -/
theorem increasing_gradient_moment_of_parent_bound (hd : 3 ≤ d) {C : ℝ} (hC : 1 ≤ C) :
    ∃ L : ℕ, ∀ (n : ℕ), 8 ≤ n → ∀ (y : Vec d) (R : ℝ), 0 < R →
    ∀ (Us : Set (LBall d)) (V : Set (Vec d)) (p : Vec d → Vec d) (G : Vec d → ℝ≥0∞),
      MeasurableSet V →
      Integrable (fun x => vecNormSq (p x)) volume →
      AEMeasurable G (volume.restrict (eBall y (2 * R))) →
      (∀ D ∈ Us, 0 < D.radius) →
      (∀ D ∈ Us, D.label.generation ∈ Icc 9 (n + 1)) →
      (∀ D ∈ Us, eBall D.center ((1 + muStage d n / 4) * D.radius) ⊆ V) →
      (∀ B ∈ Us, ∀ D ∈ Us, B.label.generation < D.label.generation → B.radius ≤ D.radius) →
      (∀ B ∈ Us, ∀ D ∈ Us, B ≠ D → B.label.generation = D.label.generation →
        (6 * (cRad d * cAttach d) + 2) * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center)) →
      (∀ o : Vec d, ∀ s : ℝ, 0 < s → (ballsMeeting (eBall o (2 * s)) Us).Finite) →
      (∀ o : Vec d, ∀ s : ℝ, 0 < s → eBall o (2 * s) ⊆ eBall y (2 * R) →
        ∃ I : Finset (LBall d),
          (∀ A ∈ I, 0 < A.radius ∧ ∃ D ∈ ballsMeeting (eBall o (2 * s)) Us,
            A.radius ≤ 2 * (cRad d * cAttach d) * D.radius ∧
            vecEuclideanNorm (A.center - D.center) ≤ 3 * (cRad d * cAttach d) * D.radius) ∧
          let l := obstacleCutoff I LBall.center LBall.radius
          let f := (eBall o (2 * s)).indicator p
          (∫⁻ x in eBall o (1.5 * s), (truncatedBallMaximal f l x) ^ d) ≤
            ENNReal.ofReal C * (volume (eBall o s) * ballEnergy p o (2 * s) ^ d +
              ∫⁻ x in eBall o (2 * s), G x)) →
      (∫⁻ x in eBall y R \ V, ENNReal.ofReal (vecNormSq (p x)) ^ d) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (L * (n + 10) ^ 2)) *
          (volume (eBall y R) * ballEnergy p y (2 * R) ^ d + ∫⁻ x in eBall y (2 * R), G x) := by
  classical
  obtain ⟨C₁, hC₁, hcover⟩ := exists_gradient_children_bounds hd
  let C₀ := C * max 1 C₁
  have hC₀₁ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hC (le_max_left _ _)
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans hC₀₁
  have hCcomp : C ≤ C₀ := le_mul_of_one_le_right (zero_le_one.trans hC) (le_max_left _ _)
  obtain ⟨L, hL⟩ := stage_factor_le_two_pow d hC₀
  refine ⟨L, ?_⟩
  intro n hn y R hR Us V p G hV hp hG hpos hgen hbuf horder hsep hfin hparent
  let Cₐ := cRad d * cAttach d
  let M := C₀ * (muStage d n)⁻¹ ^ (d ^ 2)
  let Q := (11 : ℝ) ^ d * n
  let K : ℝ≥0∞ := ENNReal.ofReal (M + Q)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM : 0 ≤ M := by dsimp [M, muStage]; positivity
  have hK : 1 ≤ K := by
    have hQ₁ : 1 ≤ Q := by
      dsimp only [Q]
      apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      exact_mod_cast (show 1 ≤ n by omega)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hQ₁.trans (le_add_of_nonneg_left hM))
  let β := {q : Vec d × ℝ // 0 < q.2 ∧ eBall q.1 (2 * q.2) ⊆ eBall y (2 * R)}
  let U₂ (b : β) := eBall b.val.1 (2 * b.val.2)
  let U₁ (b : β) := eBall b.val.1 b.val.2
  let out (b : β) := U₁ b \ V
  let Jb (b : β) := (hfin b.val.1 b.val.2 b.property.1).toFinset
  let depth (b : β) := (Jb b).sup (fun D => D.label.generation - 8)
  let E (b : β) := volume (U₁ b) * ballEnergy p b.val.1 (2 * b.val.2) ^ d
  let J (b : β) := ∫⁻ x in U₂ b, G x
  let cost (b : β) := E b + J b
  let integrand (x : Vec d) := ENNReal.ofReal (vecNormSq (p x)) ^ d
  have hmem (b : β) (D : LBall d) :
      D ∈ Jb b ↔ D ∈ ballsMeeting (U₂ b) Us := Set.Finite.mem_toFinset _
  have hstep (b : β) : ∃ (W : Set (Vec d)) (T : Set (Vec d)) (next : T → β),
      T.Countable ∧ out b ⊆ W ∪ (⋃ j : T, out (next j)) ∧
      (∫⁻ x in W, integrand x) ≤ ENNReal.ofReal C₀ * cost b ∧
      (∀ j : T, depth (next j) < depth b) ∧
      (∑' j : T, cost (next j)) ≤ K * cost b := by
    let o := b.val.1
    let s := b.val.2
    have hs := b.property.1
    have hsub := b.property.2
    have hU₂ := (isOpen_eBall o (2 * s)).measurableSet
    let f := (U₂ b).indicator p
    obtain ⟨I, hret, hmom⟩ := hparent o s hs hsub
    let l := obstacleCutoff I LBall.center LBall.radius
    obtain ⟨T, B, _, hcount, hcov, hgeom, hE, hJ⟩ :=
      hcover n o s V (Jb b) I
        (fun D hD => hpos D ((hmem b D).mp hD).1)
        (fun D hD => ((hmem b D).mp hD).2)
        (fun D hD => hbuf D ((hmem b D).mp hD).1)
        (fun D hD => hgen D ((hmem b D).mp hD).1)
        (fun B hB D hD => horder B ((hmem b B).mp hB).1 D ((hmem b D).mp hD).1)
        (fun B hB D hD => hsep B ((hmem b B).mp hB).1 D ((hmem b D).mp hD).1)
        (fun A hA => by
          obtain ⟨hApos, D, hD, hrad, hdis⟩ := hret A hA
          exact ⟨hApos, D, (hmem b D).mpr hD, hrad, hdis⟩)
        f G (hG.mono_measure (Measure.restrict_mono hsub le_rfl))
    let t (j : T) := muStage d n * (B j).radius / 2000
    have hdℝ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have ht (j : T) : 0 < t j := by
      have h := hpos (B j) ((hmem b _).mp (hgeom j).2.1).1
      dsimp [t, muStage]
      positivity
    have hdil (j : T) : 2 * (5 * t j) = 10 * t j := by ring
    let next (j : T) : β := ⟨(j, 5 * t j), mul_pos (by norm_num) (ht j),
      (show eBall (j : Vec d) (2 * (5 * t j)) ⊆ U₂ b by rw [hdil]; exact (hgeom j).1).trans hsub⟩
    let W := {x | l x = 0} ∩ out b
    have hW₀ : W ⊆ U₂ b := fun x hx =>
      (show vecEuclideanNorm (x - o) < s from hx.2.1).trans_le (by linarith only [hs])
    have hcov' : out b ⊆ W ∪ ⋃ j : T, out (next j) := by
      intro x hx
      by_cases hx0 : l x = 0
      · exact Or.inl ⟨hx0, hx⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ⟨hx, bot_lt_iff_ne_bot.mpr hx0⟩)
        exact Or.inr (mem_iUnion.mpr ⟨j, hj, hx.2⟩)
    have hDrop (j : T) : depth (next j) < depth b := by
      have hBj := (hmem b (B j)).mp (hgeom j).2.1
      have hmin := (hgen (B j) hBj.1).1
      have hBd : (B j).label.generation - 8 ≤ depth b :=
        Finset.le_sup (f := fun D => D.label.generation - 8) (hgeom j).2.1
      have hN : depth (next j) ≤ (B j).label.generation - 9 := by
        apply Finset.sup_le
        intro D hD
        have hm := (hmem (next j) D).mp hD
        have hm' : (D.ball ∩ eBall (j : Vec d) (10 * t j)).Nonempty := by
          have h := hm.2
          change (D.ball ∩ eBall (j : Vec d) (2 * (5 * t j))).Nonempty at h
          rwa [hdil] at h
        have hg := (hgeom j).2.2 D ((hmem b D).mpr
          ⟨hm.1, hm'.mono (inter_subset_inter_right _ (hgeom j).1)⟩) hm'
        omega
      omega
    have hW : (∫⁻ x in W, integrand x) ≤ ENNReal.ofReal C₀ * cost b := by
      have hf := indicator_density_integrable p hU₂ hp
      have hl := obstacle_cutoff_lipschitz I LBall.center LBall.radius
      have hmeas : MeasurableSet {x | l x = 0} := by
        have hlc : Continuous l := by
          rw [Metric.continuous_iff]
          intro x ε hε
          let c := Real.sqrt (d : ℝ)
          have hc : 0 < c := Real.sqrt_pos.mpr hdℝ
          refine ⟨8 * ε / c, by positivity, fun w hw => ?_⟩
          rw [NNReal.dist_eq]
          have hb := hl w x
          have hn : vecEuclideanNorm (w - x) ≤ c * ‖w - x‖ :=
            vecEuclideanNorm_le_sqrt_natCast_mul_norm _
          rw [dist_eq_norm] at hw
          have hsmall := mul_lt_mul_of_pos_left hw hc
          have he : c * (8 * ε / c) = 8 * ε := by field_simp [hc.ne']
          rw [he] at hsmall
          linarith only [hb, hn, hsmall]
        exact (isClosed_singleton.preimage hlc).measurableSet
      have hdom := sampled_gradient_moment_le hd f l {x | l x = 0} o s d hs hmeas hf
        (fun x hx => hx.1)
      have he : (∫⁻ x in W, integrand x) =
          ∫⁻ x in W, ENNReal.ofReal (vecNormSq (f x)) ^ d := by
        apply setLIntegral_congr_fun (hmeas.inter ((isOpen_eBall o s).measurableSet.diff hV))
        intro x hx
        dsimp only [integrand, f]
        rw [indicator_of_mem (hW₀ hx)]
      rw [he]
      refine ((lintegral_mono_set (fun x (hx : x ∈ W) => show x ∈ {x | l x = 0} ∩ eBall o s from
        ⟨hx.1, hx.2.1⟩)).trans hdom).trans ?_
      rw [show (3 / 2 : ℝ) = 1.5 by norm_num]
      exact hmom.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCcomp) _)
    have hEt : ∑' j : T, E (next j) ≤ ENNReal.ofReal M * cost b := by
      have he (j : T) : E (next j) =
          volume (eBall (j : Vec d) (5 * t j)) * ballEnergy f (j : Vec d) (10 * t j) ^ d := by
        dsimp only [E, next, U₁, Subtype.coe_mk]
        rw [hdil, ballEnergy_indicator_eq_of_subset p (hgeom j).1]
      simp_rw [he]
      refine hE.trans ((mul_le_mul_right hmom _).trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_left
      have hμi : 0 ≤ (muStage d n)⁻¹ := by unfold muStage; positivity
      rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (pow_nonneg hμi _))]
      apply ENNReal.ofReal_le_ofReal
      have h' := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) C₁) (zero_le_one.trans hC)
      dsimp only [M, C₀]
      exact (by
        calc
          _ = (C * C₁) * (muStage d n)⁻¹ ^ (d ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h' (by dsimp [muStage]; positivity))
    have hJt : ∑' j : T, J (next j) ≤ ENNReal.ofReal Q * J b := by
      have he (j : T) : J (next j) = ∫⁻ x in eBall (j : Vec d) (10 * t j), G x := by
        dsimp only [J, U₂, next, Subtype.coe_mk]
        rw [hdil]
      simp_rw [he]
      dsimp only [Q]
      rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    refine ⟨W, T, next, hcount, hcov', hW, hDrop, ?_⟩
    rw [show K = ENNReal.ofReal M + ENNReal.ofReal Q from ENNReal.ofReal_add hM hQ]
    exact sum_child_combined hEt hJt
  let root : β := ⟨(y, R), hR, subset_rfl⟩
  have hdepth : depth root + 1 ≤ n := by
    have hh : depth root ≤ n + 1 - 8 := by
      apply Finset.sup_le fun D hD => ?_
      exact Nat.sub_le_sub_right (hgen D ((hmem root D).mp hD).1).2 _
    omega
  have hgrad := gradient_integral_le_of_children out depth cost integrand (ENNReal.ofReal C₀) K hK hstep root
  have hstage : ENNReal.ofReal C₀ * n * K ^ n ≤ ENNReal.ofReal ((2 : ℝ) ^ (L * (n + 10) ^ 2)) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hC₀,
      ← ENNReal.ofReal_pow (add_nonneg hM hQ), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hL n)
  have hdepthE : ((depth root + 1 : ℕ) : ℝ≥0∞) ≤ n := by exact_mod_cast hdepth
  have hD : depth root ≤ n := by omega
  have hCstage := (mul_le_mul' (mul_le_mul_right hdepthE (ENNReal.ofReal C₀))
    (pow_le_pow_right' hK hD)).trans hstage
  exact hgrad.trans (mul_le_mul_left hCstage _)

end IsotropicDrift.Foundations.GradientCore

end

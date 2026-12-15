/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletDrift.CutoffSobolev
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
import IsotropicDrift.Foundations.DirichletDrift.Absorb
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DirichletDrift.CutoffTail
import IsotropicDrift.Foundations.DirichletDrift.TailBounds
import IsotropicDrift.Foundations.DirichletCore.DriftInequality

/-!
# The drift estimate for a fixed cutoff

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDrift

open Classical in
theorem drift_estimate_core (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cs Cb cD : ℝ, 0 ≤ Cs ∧ 0 ≤ Cb ∧ 0 < cD ∧ ∀ {CP : ℝ}, 0 ≤ CP → ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
      (xU : Vec d) {R : ℝ}, 0 < R →
      let U := cube xU R
      IsAdmissibleHierarchy p.S n H →
      Bornology.IsBounded
        (⋃ y ∈ fillBalls H 3.6 ∩ U, connectedComponentIn (fillBalls H 3.6) y) →
      ∀ {gap : ℝ}, 0 ≤ gap → gap ≤ 1 / 100 →
      (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
        cRad d * β.radius ≤ gap * (cRad d * γ.radius)) →
      ∀ {κ : KitConstants d} {kit : Kit d}, FillIISpec κ p kit.fillComp → κ.Standing p →
      ∀ {r M L : ℝ}, 0 < r → 8 * uStar H U < r → 1 ≤ M → 1 ≤ L →
      κ.C ^ (n + 1) ≤ M → L ^ 2 * r ≤ R →
      ∀ (centers : Finset (Vec d)) {rs : ℝ}, 0 < rs → rs ≤ R →
      ∀ {ψ : Vec d → ℝ}, EucLip rs⁻¹ ψ → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      (∀ x, vecEuclideanNorm (classicalGradient ψ x) ≤ rs⁻¹) →
      (∀ x ∈ fillBalls H 3.6, classicalGradient ψ x = 0) →
      (∀ x ∈ closure (⋃ o ∈ centers, eBall o rs), ψ x = 0) →
      (∀ x ∈ fillBalls H 3.6,
        ¬Disjoint (connectedComponentIn (fillBalls H 3.6) x) (closure (⋃ o ∈ centers, eBall o rs)) →
          ψ x = 0) →
      (∀ x ∉ (⋃ o ∈ centers, eBall o (4 * rs)), ψ x = 1) →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      (∀ᵐ x ∂volume.restrict (U \ (⋃ o ∈ centers, eBall o rs)), ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ {b : Vec d → Vec d}, MemDriftLpOn U b →
      ∀ {q f : Vec d → ℝ}, MemLp (fun x => q x * f x) 2 (volume.restrict U) →
      ∀ (z : H10Function U) (V : H1Function U),
      IsWeakSolution U c b (fun x => q x * f x - vecDot (b x) (V.grad x)) z.toH1Function →
      ∀ {Γ : ℝ}, 0 ≤ Γ → (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |z.toFun x| ≤ 2 * Γ) →
      ∀ {μ G : ℝ},
      (¬ f =ᵐ[volume.restrict U] 0 →
        centers = ∅ ∧ 0 < μ ∧ 0 ≤ G ∧
        |∫ x in U, q x * (f x * z.toFun x)| ≤
          CP * (R * μ * Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (z.grad x)) +
            (1 + 5) * G * Real.sqrt (∫ x in U, z.toFun x ^ 2))) →
      let C := Cb + CP * (1 + 6 * Cs)
      let T := (eLpNorm ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
        (fun x => fluxMagnitude (c x) (b x))) (driftExponent d) (volume.restrict U)).toReal
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if f =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G)
      M * (Real.sqrt R * T) ≤ cD →
      (eLpNorm z.toFun 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * (Real.sqrt R * T) * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨Cs, hCs, hSob⟩ := exists_cutoff_sobolev_bound d hd
  let Ω := (volume (eBall (0 : Vec d) 1)).toReal
  let C₀ := Real.sqrt (Ω * 4 ^ d)
  let Cb := 12 * Cs ^ 2 + 12 * Cs + (28 * Cs + 2) * C₀
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hCb : 0 ≤ Cb := by positivity
  refine ⟨Cs, Cb, 1 / (4 * (Cs + 1)), hCs, hCb, by positivity, ?_⟩
  intro CP hCP p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk hscale
    centers rs hrs hrsR ψ hψ hRange hgle hgrad hzero hpiece hone c k B hk₀ hc hOff hFloor b hb q f hF
    z V hz Γ hΓ0 hΓ μ G hsrc C T Vₑ Sf hMT
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hUb : Bornology.IsBounded U :=
    (PoincareForms.isOpenBoundedConvexDomain_cube xU R).isBoundedDomain.isBounded
  set Bs := ⋃ o ∈ centers, eBall o rs with hBs
  have hBo : IsOpen Bs := isOpen_biUnion fun o _ => ConstitutiveCore.isOpen_eBall o _
  have hOffψ := cutoff_grad_off_plateaux (hierarchy_radius_nonneg hH) hgrad hOff hU
  obtain ⟨_, hYmem, _, _⟩ := drift_cutoff_energy_bounds hU hc hk₀ z (inv_nonneg.mpr hrs.le) hψ
    hRange hOffψ
  have hI := cutoff_drift_test_energy_le hd hU hUb hc hk₀ hb hBo.measurableSet hF z V hz
    (inv_nonneg.mpr hrs.le) hψ hRange (fun x hx => hzero x (subset_closure hx)) hOffψ
  have hFl : ∀ᵐ x ∂volume.restrict (U \ closure Bs), ∀ v : Vec d,
      vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right subset_closure) hFloor
  have hS := hSob xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale hk₀ hc hOff
    hFl z (inv_nonneg.mpr hrs.le) hψ hRange hgrad hpiece
  obtain ⟨hY1, hZ1⟩ := cutoff_tail_bounds z hrs centers hψ hRange hgle hone
    hYmem.aestronglyMeasurable hΓ0 hΓ
  dsimp only at hI hS
  obtain ⟨hS1, hS2⟩ := hS
  have hCs1 : 0 ≤ Cs := hCs
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hTn : 0 ≤ T := ENNReal.toReal_nonneg
  have hV0 : 0 ≤ Vₑ := Real.sqrt_nonneg _
  have hσ := Real.sqrt_nonneg R
  have hSf0 : 0 ≤ Sf := by
    by_cases hf0 : f =ᵐ[volume.restrict U] 0
    · simp [Sf, hf0]
    · obtain ⟨_, hμ, hG, _⟩ := hsrc hf0
      have := zero_le_one.trans hL
      have hCnn : 0 ≤ C := by simp only [C]; positivity
      simp only [Sf, hf0, ↓reduceIte]
      positivity
  have hIle : |∫ x in U, q x * f x * (ψ x ^ 2 * z.toFun x)| ≤ Sf *
      (eLpNorm (fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)) 2
        (volume.restrict U)).toReal := by
    by_cases hf0 : f =ᵐ[volume.restrict U] 0
    · have h0 : (∫ x in U, q x * f x * (ψ x ^ 2 * z.toFun x)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hf0] with x hx
        simp [hx]
      simp [Sf, hf0, h0]
    · obtain ⟨hce, hμ, hG, hpair⟩ := hsrc hf0
      have hψ1 : ∀ x, ψ x = 1 := fun x => hone x (by simp [hce])
      have hBe : Bs = ∅ := by rw [hBs, hce]; simp
      rw [hBe, sdiff_empty] at hFloor
      have hSfe : Sf = C * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G) := by
        simp [Sf, hf0]
      have hIeq : (∫ x in U, q x * f x * (ψ x ^ 2 * z.toFun x)) =
          ∫ x in U, q x * (f x * z.toFun x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hψ1 x]; ring)
      have hAeq : (eLpNorm (fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)) 2
          (volume.restrict U)).toReal =
          (eLpNorm (fun x => formMagnitude (symmPart (c x)) (z.grad x)) 2
            (volume.restrict U)).toReal := by simp only [hψ1, one_mul]
      have hfm := (memLp_formMagnitude_energy hc hk₀.le z.gradMemL2).1
      have hGz : Real.sqrt (∫ x in U, vecNormSq (z.grad x)) ≤ L *
          (eLpNorm (fun x => formMagnitude (symmPart (c x)) (z.grad x)) 2
            (volume.restrict U)).toReal := by
        have hp : ∀ᵐ x ∂volume.restrict U, ‖vecEuclideanNorm (z.grad x)‖ ≤
            L * ‖formMagnitude (symmPart (c x)) (z.grad x)‖ := by
          filter_upwards [hFloor] with x hx
          rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
            Real.norm_of_nonneg (show 0 ≤ formMagnitude (symmPart (c x)) (z.grad x) from
              Real.sqrt_nonneg _)]
          exact hx _
        have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          z.gradMemL2.memLp_vecEuclideanNorm.aestronglyMeasurable hp 2
        have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfm.eLpNorm_ne_top) h
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hL)] at ht
        exact (euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq z.gradMemL2).symm.le.trans ht
      have hYz : (eLpNorm (fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x)) 2
          (volume.restrict U)).toReal = 0 := by
        refine le_antisymm ?_ ENNReal.toReal_nonneg
        have := hY1
        simpa [hce] using this
      have hZz : Real.sqrt (∫ x in U, z.toFun x ^ 2) ≤ Cs * M * R *
          (eLpNorm (fun x => formMagnitude (symmPart (c x)) (z.grad x)) 2
            (volume.restrict U)).toReal := by
        have h : (eLpNorm (fun x => ψ x * z.toFun x) 2 (volume.restrict U)).toReal ≤
            Cs * M * R * ((eLpNorm (fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)) 2
              (volume.restrict U)).toReal + 2 * (eLpNorm (fun x => |z.toFun x| *
                vecEuclideanNorm (classicalGradient ψ x)) 2 (volume.restrict U)).toReal) := hS1
        have hw : (eLpNorm (fun x => ψ x * z.toFun x) 2 (volume.restrict U)).toReal =
            (eLpNorm z.toFun 2 (volume.restrict U)).toReal := by simp only [hψ1, one_mul]
        rw [hw, hAeq, hYz, mul_zero, add_zero] at h
        have hz2 := z.toH1Function.memL2
        have e : (eLpNorm z.toFun 2 (volume.restrict U)).toReal =
            Real.sqrt (∫ x in U, z.toFun x ^ 2) := by
          rw [← toReal_eLpNorm_two_sq_eq_integral_sq hz2, Real.sqrt_sq ENNReal.toReal_nonneg]
        rw [← e]
        exact h
      have hCle : CP * (1 + 6 * Cs) ≤ C := by
        simp only [C]
        linarith only [hCb]
      have hX : 0 ≤ μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G := by
        have := zero_le_one.trans hL
        positivity
      have hSg : CP * (1 + 6 * Cs) * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G) ≤ Sf := by
        rw [hSfe]
        have h := mul_le_mul_of_nonneg_right hCle (mul_nonneg (mul_nonneg hM0 hR.le) hX)
        calc _ = CP * (1 + 6 * Cs) * (M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G)) := by ring
          _ ≤ C * (M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) + G)) := h
          _ = _ := by ring
      rw [hIeq, hAeq]
      exact hpair.trans (source_algebra hCP hCs1 hM hR.le hμ.le
        (zero_le_one.trans hL) (Real.sqrt_nonneg _) hG ENNReal.toReal_nonneg hGz hZz hSg)
  have hAle := absorb_of_sobolev ENNReal.toReal_nonneg ENNReal.toReal_nonneg hV0 hTn hSf0 hCs1 hM0
    hMT hI hS2 hIle
  have hZ : (eLpNorm z.toFun 2 (volume.restrict U)).toReal ≤
      (eLpNorm (fun x => ψ x * z.toFun x) 2 (volume.restrict U)).toReal +
      (eLpNorm (fun x => z.toFun x - ψ x * z.toFun x) 2 (volume.restrict U)).toReal := by
    have hψL : MemLp ψ ⊤ (volume.restrict U) :=
      memLp_top_of_bound (hψ.continuous (inv_nonneg.mpr hrs.le)).aestronglyMeasurable 1
        (.of_forall fun x => (Real.norm_of_nonneg (hRange x).1).trans_le (hRange x).2)
    have hw : MemLp (fun x => ψ x * z.toFun x) 2 (volume.restrict U) :=
      hψL.fun_mul z.toH1Function.memL2
    have hg : MemLp (fun x => z.toFun x - ψ x * z.toFun x) 2 (volume.restrict U) :=
      z.toH1Function.memL2.sub hw
    have h := eLpNorm_add_le (p := (2 : ℝ≥0∞)) (μ := volume.restrict U)
      (f := fun x => ψ x * z.toFun x) (g := fun x => z.toFun x - ψ x * z.toFun x)
      (by norm_num)
    have he : (fun x => ψ x * z.toFun x) + (fun x => z.toFun x - ψ x * z.toFun x) = z.toFun := by
      funext x; simp
    rw [he] at h
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hw.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
    rwa [ENNReal.toReal_add hw.eLpNorm_ne_top hg.eLpNorm_ne_top] at this
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ, Θ = Real.sqrt (centers.card * ((volume (eBall (0 : Vec d) 1)).toReal *
      (4 * rs) ^ d)) := ⟨_, rfl⟩
  rw [← hΘdef] at hY1 hZ1
  have hΘ0 : 0 ≤ Θ := hΘdef ▸ Real.sqrt_nonneg _
  have hΘeq : rs⁻¹ * Θ = C₀ * (Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1)) := by
    rw [hΘdef, sqrt_cover_eq _ hrs, Real.rpow_sub_one hrs.ne']
    field_simp
    rfl
  have hE : 0 ≤ Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hrs.le _)
  have hΘle : Θ ≤ R * (rs⁻¹ * Θ) := by
    have h : Θ = rs * (rs⁻¹ * Θ) := by rw [← mul_assoc, mul_inv_cancel₀ hrs.ne', one_mul]
    calc Θ = rs * (rs⁻¹ * Θ) := h
      _ ≤ R * (rs⁻¹ * Θ) :=
        mul_le_mul_of_nonneg_right hrsR (mul_nonneg (inv_nonneg.mpr hrs.le) hΘ0)
  have hCC : 12 * Cs ^ 2 + 12 * Cs + (28 * Cs + 2) * C₀ ≤ C := by
    have : 0 ≤ CP * (1 + 6 * Cs) := mul_nonneg hCP (by positivity)
    simp only [C]
    linarith only [this]
  have hfin := assemble_drift (Vv := Vₑ) (Sg := Sf) (Cs := Cs) (M := M) (R := R) (Γ := Γ)
    (C₀ := C) (K := C₀) (ϑ := Real.sqrt R * T) hV0 hSf0 hCs1 hM hR hΓ0 hE
    (mul_nonneg hσ hTn) hC₀ hΘeq hAle hS1 hZ hZ1 hΘle hY1 hCC
  calc _ ≤ _ := hfin
    _ = _ := by ring

end IsotropicDrift.Foundations.DirichletDrift

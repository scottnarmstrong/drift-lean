/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentSobolev
public import IsotropicDrift.Foundations.Extension.JohnNorm

/-!
# Scale-uniform extension from a whole component

Section 4 of an earlier version. Center at the component mean, apply the
inhomogeneous reflected extension and restore the mean globally.
The gradient and the radius-scaled centered value are bounded solely
by the interior gradient.
-/

public section

open Set Metric PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Extension

private theorem exists_dist_eq_of_root_ball {d : ℕ} (hd : 0 < d) {V : Set (Vec d)}
    (a : Vec d) {b : ℝ} (hb : 0 < b) (hdepth : b ≤ infDist a Vᶜ) :
    ∃ x ∈ V, ∃ y ∈ V, dist x y = b := by
  let i : Fin d := ⟨0, hd⟩
  let z := (b / 2) • basisVec i
  have hn : ‖basisVec i‖ = 1 := by simp [basisVec, Pi.norm_single]
  have hz : ‖z‖ = b / 2 := by
    dsimp [z]
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  have hx : a + z ∈ ball a b := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hz]
    linarith
  have hy : a - z ∈ ball a b := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hz]
    linarith
  have hin : ball a b ⊆ V := (ball_subset_ball hdepth).trans ball_infDist_compl_subset
  refine ⟨a + z, hin hx, a - z, hin hy, ?_⟩
  rw [dist_eq_norm, show a + z - (a - z) = (2 : ℝ) • z by module,
    norm_smul, hz, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The whole-component extension of Section 4 of an earlier version for bounded uniform-path
domains with smooth density. The input uses the sup-metric form of the
root radius and path estimates. The constants precede the domain, radius,
charts and data. -/
theorem exists_component_extension (n : ℕ) {A κ M p : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hM : 0 ≤ M) (hp : 1 < p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {V : Set (Vec (n + 1))} {a : Vec (n + 1)} {b : ℝ},
      IsOpen V → Bornology.IsBounded V → HasLocalInwardDirections V →
      volume (frontier V) = 0 → HasUniformPaths V A κ →
      a ∈ V → 0 < b → b ≤ infDist a Vᶜ → (∀ x ∈ V, dist x a ≤ M * b) →
      ∃ E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ] (Vec (n + 1) → ℝ),
        (∀ u c, u.toFun = (fun _ => c) → E u = (fun _ => c)) ∧
        ∀ u, EqOn (E u) u.toFun V ∧
          ∃ G : Vec (n + 1) → Vec (n + 1),
            HasWeakGradientOn univ (E u) G ∧ EqOn G u.grad V ∧
            eLpNorm (fun x => vecEuclideanNorm (G x)) (ENNReal.ofReal p) volume +
                (ENNReal.ofReal b)⁻¹ *
                  eLpNorm (fun x => E u x - integralAverage V u.toFun) (ENNReal.ofReal p) volume ≤
              C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) ∧
            ∀ B : Set (Vec (n + 1)), IsOpen B → Bornology.IsBounded B →
              ∃ w : W1pFunction B (ENNReal.ofReal p), w.toFun = E u ∧ w.grad = G := by
  let q := ENNReal.ofReal p
  let d := n + 1
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ q) := ⟨hq⟩
  let D := A * M + 1
  let c := κ / (2 * D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_one (by positivity)).mpr (by
    dsimp [D]
    linarith [mul_nonneg hA hM])
  obtain ⟨CP, hCP, hP⟩ := exists_eLpNorm_sub_average_le_of_john_paths n hc hc₁ hp
  obtain ⟨Cv, Cg, Cu, hCv, hCg, hCu, hJ⟩ := exists_w1p_reflected_extension n hA hκ hκ₁ hp
  let B := (Cu + Cv) * CP * ENNReal.ofReal D
  have hB : B < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hCu, hCv⟩) hCP) ENNReal.ofReal_lt_top
  refine ⟨Cg + B, ENNReal.add_lt_top.mpr ⟨hCg, hB⟩, ?_⟩
  intro V a b hV hbnd hin hfront hpath ha hb hbdepth hrad
  have hVt : volume V ≠ ⊤ := measure_ne_top_of_subset subset_closure hbnd.isCompact_closure.measure_ne_top
  have hV₀ : 0 < volume V := hV.measure_pos _ ⟨a, ha⟩
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr hVt
  have hVreal : 0 < (volume V).toReal := ENNReal.toReal_pos hV₀.ne' hVt
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_of_root_ball (Nat.succ_pos _) a hb hbdepth
  have hne : V.Nonempty := ⟨a, ha⟩
  have hxyne : x ≠ y := dist_pos.mp (hxy.symm ▸ hb)
  obtain ⟨WI, WE, R, hExt⟩ := hJ hV hbnd hpath hin hfront hx hy hxyne
  have hjohn : HasJohnPaths V a (D * b) c :=
    hasJohnPaths_of_uniformPaths hb hA hM hκ hκ₁ ha hbdepth hrad hpath
  let F := reflectedExtend WI WE (dist x y) R
  let m := fun u : W1pFunction V q => integralAverage V u.toFun
  have hm_add (u v : W1pFunction V q) : m (u + v) = m u + m v := by
    dsimp only [m, integralAverage]
    rw [W1pFunction.add_toFun, integral_add (u.memLp.integrable hq) (v.memLp.integrable hq), mul_add]
  have hm_smul (r : ℝ) (u : W1pFunction V q) : m (r • u) = r * m u := by
    change integralAverage V (r • u.toFun) = _
    rw [integralAverage]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    dsimp only [m, integralAverage]
    ring
  have hsub (u : W1pFunction V q) : u.subAverage.toFun = fun z => u.toFun z - m u := by
    funext z
    exact u.subAverage_apply z
  have hs_add (u v : W1pFunction V q) :
      (u + v).subAverage.toFun = u.subAverage.toFun + v.subAverage.toFun := by
    funext z
    rw [hsub, hsub, hsub, Pi.add_apply, hm_add]
    change (u.toFun z + v.toFun z) - (m u + m v) = _
    ring
  have hs_smul (r : ℝ) (u : W1pFunction V q) :
      (r • u).subAverage.toFun = r • u.subAverage.toFun := by
    funext z
    rw [hsub, hsub, Pi.smul_apply, hm_smul]
    change r * u.toFun z - r * m u = r * (u.toFun z - m u)
    ring
  let E : W1pFunction V q →ₗ[ℝ] (Vec d → ℝ) := {
    toFun := fun u => F u.subAverage.toFun + fun _ => m u
    map_add' := fun u v => by
      simp only [hs_add, hm_add]
      dsimp only [F]
      rw [reflectedExtend_add WI WE (dist x y) R hne
        (u.subAverage.memLp.integrable hq) (v.subAverage.memLp.integrable hq)]
      funext z
      simp only [Pi.add_apply]
      ring
    map_smul' := fun r u => by
      simp only [hs_smul, hm_smul, F, reflectedExtend_smul]
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add] }
  refine ⟨E, ?_, ?_⟩
  · intro u r hu
    have hm : m u = r := by
      rw [show m u = integralAverage V u.toFun from rfl, hu, integralAverage, setIntegral_const, smul_eq_mul]
      change (volume V).toReal⁻¹ * ((volume V).toReal * r) = _
      rw [← mul_assoc, inv_mul_cancel₀ hVreal.ne', one_mul]
    have hz : u.subAverage.toFun = 0 := by rw [hsub, hu, hm]; exact funext fun _ => sub_self _
    have hz' : F 0 = 0 := by
      simpa only [zero_smul] using reflectedExtend_smul WI WE (dist x y) R 0 u.toFun
    funext z
    change F u.subAverage.toFun z + m u = r
    rw [hz, hz', Pi.zero_apply, hm, zero_add]
  · intro u
    obtain ⟨w, hwval, hwV, hwG, hwL, hwgrad⟩ := hExt u.subAverage
    have hEw : E u = w.toFun + fun _ => m u := by
      change F u.subAverage.toFun + (fun _ => m u) = _
      rw [hwval]
    have hEon : EqOn (E u) u.toFun V := by
      intro z hz
      rw [hEw, Pi.add_apply, hwV hz, hsub]
      exact sub_add_cancel _ _
    have hweak : HasWeakGradientOn univ (E u) w.grad := by
      have hcweak : HasWeakGradientOn univ (fun _ : Vec d => m u) (0 : Vec d → Vec d) := by
        convert HasWeakGradientOn.of_contDiff (U := (univ : Set (Vec d)))
          (f := fun _ : Vec d => m u) contDiff_const using 1
        funext z i
        change 0 = (fderiv ℝ (fun _ : Vec d => m u) z) (basisVec i)
        rw [fderiv_const_apply, zero_apply]
      rw [hEw]
      have hn := w.hasWeakGradient.add hcweak w.locallyIntegrable_toFun (locallyIntegrable_const (m u))
        w.locallyIntegrable_grad (fun _ => locallyIntegrable_const (0 : ℝ))
      simpa only [add_zero] using hn
    refine ⟨hEon, w.grad, hweak, ?_, ?_, ?_⟩
    · intro z hz
      rw [hwG hz, W1pFunction.subAverage_grad]
    · have hv : (fun z => E u z - integralAverage V u.toFun) = w.toFun := by
        funext z
        rw [hEw, Pi.add_apply]
        exact add_sub_cancel_right _ _
      rw [hv]
      let X := eLpNorm (fun z => vecEuclideanNorm (u.grad z)) q (volumeOn V)
      let Y := eLpNorm u.subAverage.toFun q (volumeOn V)
      let b' := ENNReal.ofReal b
      have hb'₀ : b' ≠ 0 := fun h => hb.not_ge (ENNReal.ofReal_eq_zero.mp h)
      have hb'inv : b'⁻¹ * b' = 1 := ENNReal.inv_mul_cancel hb'₀ ENNReal.ofReal_ne_top
      rw [hxy] at hwgrad
      simp only [W1pFunction.subAverage_grad] at hwgrad
      have hsum := add_le_add hwgrad (mul_le_mul_right hwL b'⁻¹)
      refine hsum.trans ?_
      have hnorm : Y ≤ (CP * ENNReal.ofReal D * b') * X := by
        have h := hP hV hbnd hin ha (mul_pos hD hb) hjohn u
        rw [show (fun z => u.toFun z - integralAverage V u.toFun) = u.subAverage.toFun
          from (hsub u).symm] at h
        rw [ENNReal.ofReal_mul hD.le] at h
        exact h.trans_eq (by dsimp only [b', X]; ac_rfl)
      change Cg * X + (Cu * b'⁻¹) * Y + b'⁻¹ * (Cv * Y) ≤ (Cg + B) * X
      calc
        _ = Cg * X + ((Cu + Cv) * b'⁻¹) * Y := by
          rw [add_mul (Cu) Cv, add_mul (Cu * b'⁻¹) (Cv * b'⁻¹)]
          ac_rfl
        _ ≤ Cg * X + ((Cu + Cv) * b'⁻¹) * ((CP * ENNReal.ofReal D * b') * X) :=
          add_le_add le_rfl (mul_le_mul_right hnorm _)
        _ = _ := by
          rw [add_mul Cg B]
          have he :
              ((Cu + Cv) * b'⁻¹) * ((CP * ENNReal.ofReal D * b') * X) =
                (Cu + Cv) * CP * ENNReal.ofReal D * X * (b'⁻¹ * b') := by ac_rfl
          rw [he, hb'inv, mul_one]
    · intro B hB hbndB
      have hBt : volume B ≠ ⊤ :=
        measure_ne_top_of_subset subset_closure hbndB.isCompact_closure.measure_ne_top
      have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hBt
      let wB := w.restrict hB (subset_univ B)
      have hwB : MemLpOn B q (E u) := by
        rw [hEw]
        exact wB.memLp.add (memLp_const (m u))
      exact ⟨⟨E u, w.grad, hwB, wB.gradMemLp, hweak.restrict hB (subset_univ B)⟩, rfl, rfl⟩

end IsotropicDrift.Foundations.Extension

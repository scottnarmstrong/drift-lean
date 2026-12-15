/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ComponentGluing
public import IsotropicDrift.Foundations.Extension.ComponentNorm
public import IsotropicDrift.Foundations.Extension.Density
import PDEFoundation.Sobolev.W1p.Closure

/-!
# Uniform inhomogeneous Sobolev extension from a component

Section 4 of an earlier version. The first-order reflected extension acts on
a uniform component with constants independent of the wall charts.
The charts enter through qualitative density for the weak-gradient limit.
-/

public section

open MeasureTheory Set PDE PDE.Gehring Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

private theorem gradMemLp_of_norm {d : ℕ} {E : Set (Vec d)} {f : Vec d → ℝ} {p : ℝ≥0∞}
    (h : MemLp (fun x => vecEuclideanNorm (classicalGradient f x)) p (volumeOn E)) :
    GradMemLpOn E p (classicalGradient f) := by
  intro i
  apply h.mono (measurable_fderiv_apply_const ℝ f (basisVec i)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm (classicalGradient f x) i

private theorem tendsto_zero_of_mul_inv_nat {f : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C < ⊤) (h : ∀ k, f k ≤ C * ((k : ℝ≥0∞))⁻¹) :
    Tendsto f atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC.ne)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) h

/-- Uniform first-order, inhomogeneous Jones estimates for a bounded
component with uniform paths and an ambient smooth density interface.
The component scale in the derivative estimate is the separation of the
two specified interior points. -/
theorem exists_w1p_reflected_extension (n : ℕ) {A κ p : ℝ}
    (hA : 0 ≤ A) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hp : 1 < p) :
    ∃ Cv Cg Cu : ℝ≥0∞, Cv < ⊤ ∧ Cg < ⊤ ∧ Cu < ⊤ ∧
      ∀ {V : Set (Vec (n + 1))}, IsOpen V → Bornology.IsBounded V →
        HasUniformPaths V A κ → HasLocalInwardDirections V → volume (frontier V) = 0 →
        ∀ {a b : Vec (n + 1)}, a ∈ V → b ∈ V → a ≠ b →
        ∃ (WI : WhitneyCover V 4) (WE : WhitneyCover (closure V)ᶜ 4)
          (R : {i : WE.ι // 24 * WE.side i ≤ dist a b} → WI.ι),
          ∀ u : W1pFunction V (ENNReal.ofReal p),
            ∃ w : W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p),
              w.toFun = reflectedExtend WI WE (dist a b) R u.toFun ∧
              EqOn w.toFun u.toFun V ∧ EqOn w.grad u.grad V ∧
              eLpNorm w.toFun (ENNReal.ofReal p) volume ≤
                Cv * eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) ∧
              eLpNorm (fun x => vecEuclideanNorm (w.grad x)) (ENNReal.ofReal p) volume ≤
                Cg * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) +
                  (Cu * (ENNReal.ofReal (dist a b))⁻¹) *
                    eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) := by
  let d := n + 1
  let q := ENNReal.ofReal p
  let U : Set (Vec d) := univ
  have hd : 0 < d := Nat.zero_lt_succ n
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨Cv, Cg, Cu, hCv, hCg, hCu, hR⟩ := exists_reflectedExtend_norm_bounds d hd hA hκ hκ₁ hp
  refine ⟨1 + Cv, 1 + Cg, Cu, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCv⟩,
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCg⟩, hCu, ?_⟩
  intro V hV hbnd hpath hin hfront a b ha hb hab
  have hne : V.Nonempty := ⟨a, ha⟩
  have hVn : Vᶜ.Nonempty := by
    by_contra h
    have he : V = (univ : Set (Vec d)) := eq_univ_iff_forall.mpr fun x => by
      by_contra hx
      exact h ⟨x, hx⟩
    have hUb : Bornology.IsBounded (univ : Set (Vec d)) := he ▸ hbnd
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact NormedSpace.unbounded_univ ℝ (Vec d) hUb
  have hvol : volume V ≠ ⊤ := measure_ne_top_of_subset subset_closure hbnd.isCompact_closure.measure_ne_top
  have : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_restrict.mpr hvol
  let E := (closure V)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hEn : Eᶜ.Nonempty := by dsimp [E]; rw [compl_compl]; exact hne.closure
  obtain ⟨WI⟩ := exists_whitneyCover hd hV hbnd (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨WE⟩ := exists_whitneyCover_of_compl_nonempty hd hE hEn (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨R, href, hnorm⟩ := hR hV hvol hpath hVn WI WE ha hb hab
  refine ⟨WI, WE, R, fun u => ?_⟩
  let s := dist a b
  have hs : 0 < s := dist_pos.mpr hab
  let C₀ := Cu * (ENNReal.ofReal s)⁻¹
  have hC₀ : C₀ < ⊤ := ENNReal.mul_lt_top hCu
    (ENNReal.inv_lt_top.mpr (by dsimp [s]; positivity))
  have hdisj : Disjoint V E := disjoint_left.mpr fun x hx hxE => hxE (subset_closure hx)
  have hnull : volume (U \ (V ∪ E)) = 0 := by
    apply measure_mono_null _ hfront
    intro x hx
    have hc : x ∈ closure V := by
      by_contra h; exact hx.2 (Or.inr h)
    rw [hV.frontier_eq]
    exact ⟨hc, fun h => hx.2 (Or.inl h)⟩
  let F (v : W1pFunction V q) := reflectedExtend WI WE s R v.toFun
  let G (v : W1pFunction V q) := reflectedGradient WI WE s R v.toFun v.grad
  have hFV (v : W1pFunction V q) : EqOn (F v) v.toFun V :=
    fun _ hx => reflectedExtend_eq WI WE s R (subset_closure hx)
  have hGV (v : W1pFunction V q) : EqOn (G v) v.grad V :=
    fun _ hx => ite_eq_left (subset_closure hx)
  have hGE (v : W1pFunction V q) : EqOn (G v) (classicalGradient (F v)) E :=
    fun _ hx => ite_eq_right hx
  have hFbound (v : W1pFunction V q) :
      eLpNorm (F v) q (volumeOn U) ≤ (1 + Cv) * eLpNorm v.toFun q (volumeOn V) := by
    refine (eLpNorm_le_add_of_cover hq hV.measurableSet hE.measurableSet
      (subset_univ _) (subset_univ _) hdisj hnull).trans ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet (fun _ hx => hFV v hx)),
      add_mul, one_mul]
    exact add_le_add_right (hnorm v).1 _
  have hGbound (v : W1pFunction V q) :
      eLpNorm (fun x => vecEuclideanNorm (G v x)) q (volumeOn U) ≤
        (1 + Cg) * eLpNorm (fun x => vecEuclideanNorm (v.grad x)) q (volumeOn V) +
          C₀ * eLpNorm v.toFun q (volumeOn V) := by
    refine (eLpNorm_le_add_of_cover hq hV.measurableSet hE.measurableSet
      (subset_univ _) (subset_univ _) hdisj hnull).trans ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hGV v hx))),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hE.measurableSet
        (fun _ hx => congrArg vecEuclideanNorm (hGE v hx))), add_mul, one_mul, add_assoc]
    exact add_le_add_right (hnorm v).2 _
  have hFm (v : W1pFunction V q) : MemLp (F v) q (volumeOn U) := memLp_iff.mpr
    ((hFbound v).trans_lt (ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCv⟩) v.memLp.eLpNorm_lt_top))
  have hEgrad (v : W1pFunction V q) : GradMemLpOn E q (classicalGradient (F v)) := by
    apply gradMemLp_of_norm
    refine memLp_iff.mpr ((hnorm v).2.trans_lt ?_)
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hCg v.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_lt_top,
        ENNReal.mul_lt_top hC₀ v.memLp.eLpNorm_lt_top⟩
  have hGm (v : W1pFunction V q) : GradMemLpOn U q (G v) := by
    intro i
    apply memLp_iff.mpr
    refine (eLpNorm_le_add_of_cover hq hV.measurableSet hE.measurableSet
      (subset_univ _) (subset_univ _) hdisj hnull).trans_lt ?_
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet
        (fun _ hx => congrArg (· i) (hGV v hx))),
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hE.measurableSet
        (fun _ hx => congrArg (· i) (hGE v hx)))]
    exact ENNReal.add_lt_top.mpr ⟨(v.gradMemLp i).eLpNorm_lt_top, (hEgrad v i).eLpNorm_lt_top⟩
  have hFlin (v w : W1pFunction V q) : F (v - w) = F v - F w :=
    reflectedExtend_sub WI WE s R hne (v.memLp.integrable hq) (w.memLp.integrable hq)
  have hDiff (v : W1pFunction V q) : ∀ᵐ x ∂volumeOn E, DifferentiableAt ℝ (F v) x :=
    ae_differentiableAt_of_locally_lipschitz (fun x hx =>
      exists_lipschitzOnWith_reflectedExtend_near WI WE s R v.toFun hne hx)
  have hGlin (v w : W1pFunction V q) : G (v - w) =ᵐ[volumeOn U] G v - G w := by
    rw [volumeOn, Measure.restrict_univ]
    have hv := (ae_restrict_iff' hE.measurableSet).mp (hDiff v)
    have hw := (ae_restrict_iff' hE.measurableSet).mp (hDiff w)
    filter_upwards [hv, hw] with x hxv hxw
    by_cases hx : x ∈ closure V
    · simp only [G, reflectedGradient, ite_eq_left hx, Pi.sub_apply, W1pFunction.sub_grad]
    · have hxE : x ∈ E := hx
      rw [Pi.sub_apply, hGE _ hxE, hGE _ hxE, hGE _ hxE]
      funext i
      simp only [classicalGradient_apply, hFlin, fderiv_sub (hxv hxE) (hxw hxE), sub_apply, Pi.sub_apply]
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hφc herr using fun k : ℕ =>
    exists_compact_smooth_approx_of_local_inward_directions hV hbnd hin hp.le u (hε k)
  let v (k : ℕ) := W1pFunction.ofContDiff hV ((hφ k).of_le (by simp)) (hφc k) q
  have hweakv (k : ℕ) : HasWeakGradientOn U (F (v k)) (G (v k)) :=
    hasWeakGradientOn_reflectedExtend_of_contDiff hV hne hfront WI WE hs R
      (fun i => (href i).2) ENNReal.ofReal_ne_top ((hφ k).of_le (by simp)) (hφc k)
      ((hFm (v k)).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) (hEgrad (v k))
  have hvalue : Tendsto (fun k => eLpNorm (F (v k) - F u) q (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_zero_of_mul_inv_nat (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCv⟩)
    intro k
    rw [← hFlin]
    exact (hFbound (v k - u)).trans (mul_le_mul_right (le_self_add.trans (herr k).le) _)
  have hgradient (i : Fin d) : Tendsto
      (fun k => eLpNorm (fun x => G (v k) x i - G u x i) q (volumeOn U)) atTop (𝓝 0) := by
    have hC : 1 + Cg + C₀ < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCg⟩, hC₀⟩
    apply tendsto_zero_of_mul_inv_nat hC
    intro k
    have he : (fun x => G (v k) x i - G u x i) =ᵐ[volumeOn U] fun x => G (v k - u) x i :=
      (hGlin (v k) u).symm.mono fun _ hx => congrArg (· i) hx
    rw [eLpNorm_congr_ae he]
    have hcoord : eLpNorm (fun x => G (v k - u) x i) q (volumeOn U) ≤
        eLpNorm (fun x => vecEuclideanNorm (G (v k - u) x)) q (volumeOn U) := by
      apply eLpNorm_mono_real ((hGm (v k - u) i).aestronglyMeasurable)
      intro x
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm (G (v k - u) x) i
    refine (hcoord.trans (hGbound (v k - u))).trans ?_
    rw [add_mul (1 + Cg) C₀]
    exact add_le_add (mul_le_mul_right (le_add_self.trans (herr k).le) _)
      (mul_le_mul_right (le_self_add.trans (herr k).le) _)
  have hweak := HasWeakGradientOn.of_tendsto_eLpNorm (hFm u) (hGm u)
    (fun k => hFm (v k)) (fun k => hGm (v k)) hweakv hvalue hgradient
  refine ⟨⟨F u, G u, hFm u, hGm u, hweak⟩, rfl, hFV u, hGV u, ?_, ?_⟩
  · simpa only [U, volumeOn, Measure.restrict_univ] using hFbound u
  · simpa only [U, volumeOn, Measure.restrict_univ] using hGbound u

end IsotropicDrift.Foundations.Extension

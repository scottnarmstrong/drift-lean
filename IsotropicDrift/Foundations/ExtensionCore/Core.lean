/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Local
public import IsotropicDrift.Foundations.ExtensionCore.Covariance
public import IsotropicDrift.Construction.KitClearing
import Mathlib.Basic.ENNReal.BigOperators

/-!
# The conditional extension theorem

Proposition `p.extension`, Section 8. The constant is uniform over
the fixed obstacles, target balls, and data. It depends on the
dimension and the dimensional constants in Section 8.
The geometry supplied to the analytic proof consists of the nonempty
exterior (Section 8), its density (Section 8), the depth bound
(Section 8), coverage by the retained balls (Section 8), and the null
boundary (Section 8). The Sobolev conclusions preserve the exterior
value and gradient, hence the exterior trace as described at Section 8.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory
open scoped ENNReal BigOperators

variable {d : ℕ}

private theorem extExponent_real_lt (hd : 3 ≤ d) {p : ℝ≥0∞} (hp : p ∈ extExponents d) :
    (3 / 2 : ℝ) < p.toReal := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [extExponents, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [ENNReal.toReal_ofNat]; norm_num
  · rw [ENNReal.toReal_natCast]; push_cast; linarith only [hd']
  · rw [ENNReal.toReal_natCast]; push_cast; linarith only [hd']

private theorem extExponent_ne_top {p : ℝ≥0∞} (hp : p ∈ extExponents d) : p ≠ ⊤ := by
  simp only [extExponents, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · exact ENNReal.natCast_ne_top _
  · exact ENNReal.natCast_ne_top _

private theorem integrable_exterior_data {Bs : Set (Label d)} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Vec d → ℝ} (hu : MemLp u q (volumeOn (obstacleSet Bs)ᶜ))
    {x : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn u (euclideanBall x r ∩ (obstacleSet Bs)ᶜ) := by
  have : IsFiniteMeasure (volumeOn (euclideanBall x r ∩ (obstacleSet Bs)ᶜ)) :=
    isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top (volume_euclideanBall_ne_top x hr) (measure_mono inter_subset_left))
  exact (hu.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable hq

/-- Common constant for pairs of value and gradient exponents. -/
private theorem extension_core_mixed (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Bs : Set (Label d)},
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
        exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius) →
      (∀ (z : Vec d) (r : ℝ), 0 < r →
        ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
          (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
            (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
              ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
      (∀ x ∈ interior (obstacleSet Bs), ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius)) →
      volume (frontier (obstacleSet Bs)) = 0 →
      let K := obstacleSet Bs
      let E := Kᶜ
      let T := extend Bs
      (∀ u, EqOn (T u) u E) ∧
      (∀ a : ℝ, T (fun _ => a) = fun _ => a) ∧
      (∀ p ∈ extExponents d, ∀ u v : W1pFunction E p, ∀ a : ℝ,
        T (u.toFun + a • v.toFun) = T u + a • T v) ∧
      (∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ v x : Vec d, ∀ u : Vec d → ℝ,
        extend ((fun β : Label d =>
          (⟨matVecMul O β.center + v, β.radius, β.generation⟩ : Label d)) '' Bs)
          (fun y => u (matVecMul O.transpose (y - v))) (matVecMul O x + v) = T u x) ∧
      (∀ p ∈ extExponents d, ∀ q ∈ extExponents d, ∀ u : W1pFunction E p,
        GradMemLpOn E q u.grad →
        ∃ w : W1pFunction (univ : Set (Vec d)) p,
          w.toFun = T u ∧ EqOn w.toFun u.toFun E ∧ EqOn w.grad u.grad E ∧
          GradMemLpOn (univ : Set (Vec d)) q w.grad ∧
          vecLpNorm q univ w.grad ≤ ENNReal.ofReal C * vecLpNorm q E u.grad ∧
          eLpNorm w p volume ≤ ENNReal.ofReal C * eLpNorm u p (volumeOn E)) ∧
      (∀ (z : Vec d) (R : ℝ), 0 < R →
        (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall z R).Nonempty →
          β.radius ≤ etaExt d * R) →
        let B := eBall z R
        let V := eBall z (1.05 * R) \ K
        (∀ u v : Vec d → ℝ, u =ᵐ[volumeOn V] v → T u =ᵐ[volumeOn B] T v) ∧
        (∀ p ∈ extExponents d, ∀ q ∈ extExponents d, ∀ u : W1pFunction V p,
          GradMemLpOn V q u.grad →
          ∃ w : W1pFunction B p,
            w.toFun = T u ∧ EqOn w.toFun u.toFun (B \ K) ∧ EqOn w.grad u.grad (B \ K) ∧
            GradMemLpOn B q w.grad ∧
            vecLpNorm q B w.grad ≤ ENNReal.ofReal C * vecLpNorm q V u.grad ∧
            eLpNorm w p (volumeOn B) ≤ ENNReal.ofReal C * eLpNorm u p (volumeOn V))) := by
  classical
  let Q := ↥(extExponents d)
  have hfin : (extExponents d).Finite := by
    simp only [extExponents, finite_insert, finite_singleton]
  let : Fintype Q := hfin.fintype
  let g (i : Q × Q) :=
    extension_global hd hθ hP (extExponent_real_lt hd i.1.2) (extExponent_real_lt hd i.2.2)
  let l (i : Q × Q) :=
    extension_local hd hθ hP (extExponent_real_lt hd i.1.2) (extExponent_real_lt hd i.2.2)
  let Cg (i : Q × Q) : ℝ≥0∞ := (g i).choose
  let Cl (i : Q × Q) : ℝ≥0∞ := (l i).choose
  let C := ∑ i : Q × Q, (Cg i + Cl i)
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.add_lt_top.mpr ⟨(g i).choose_spec.1, (l i).choose_spec.1⟩
  have hs (i : Q × Q) : Cg i + Cl i ≤ C :=
    Finset.single_le_sum (f := fun j => Cg j + Cl j) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hCg (i : Q × Q) : Cg i ≤ C := le_self_add.trans (hs i)
  have hCl (i : Q × Q) : Cl i ≤ C := le_add_self.trans (hs i)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro Bs hne hdens hdepth hclear hcover hwall
  dsimp only
  rw [ENNReal.ofReal_toReal hC.ne]
  refine ⟨fun u _ hx => extend_eq Bs u hx, extend_const hne hθ hdens, ?_, ?_, ?_, ?_⟩
  · intro p hp u v a
    have hp₁ : 1 ≤ p := by
      rw [← ENNReal.ofReal_toReal (extExponent_ne_top hp)]
      exact ENNReal.one_le_ofReal.mpr (by linarith only [extExponent_real_lt hd hp])
    apply extend_linear hne _ _ a
    · intro x _
      exact integrable_exterior_data hp₁ u.memLp (mul_nonneg (by norm_num)
        (exteriorDepth_nonneg hne x))
    · intro x _
      exact integrable_exterior_data hp₁ v.memLp (mul_nonneg (by norm_num)
        (exteriorDepth_nonneg hne x))
  · exact fun O hO v x u => extend_covariant Bs u hO v x
  · intro p hp q hq
    let i : Q × Q := (⟨p, hp⟩, ⟨q, hq⟩)
    have h := (g i).choose_spec.2 hne hwall hdens hclear
    have hc := hCg i
    change (g i).choose ≤ C at hc
    generalize (g i).choose = c at h hc
    change (∀ u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p.toReal), _) at h
    rw [ENNReal.ofReal_toReal (extExponent_ne_top hp), ENNReal.ofReal_toReal (extExponent_ne_top hq)] at h
    intro u hu
    obtain ⟨w, hw, _, hwe, hwg, hgm, hG, hL⟩ := h u hu
    exact ⟨w, hw, hwe, hwg, hgm, hG.trans (mul_le_mul_left hc _),
      hL.trans (mul_le_mul_left hc _)⟩
  · intro z R hR hsmall
    refine ⟨fun _ _ => extend_locality hd hne hwall hcover hdepth hR hsmall, ?_⟩
    intro p hp q hq
    let i : Q × Q := (⟨p, hp⟩, ⟨q, hq⟩)
    have h := (l i).choose_spec.2 hne hwall hdens hclear hcover hdepth z R hR hsmall
    have hc := hCl i
    change (l i).choose ≤ C at hc
    generalize (l i).choose = c at h hc
    change (∀ u : W1pFunction (eBall z (1.05 * R) \ obstacleSet Bs) (ENNReal.ofReal p.toReal), _) at h
    rw [ENNReal.ofReal_toReal (extExponent_ne_top hp), ENNReal.ofReal_toReal (extExponent_ne_top hq)] at h
    intro u hu
    obtain ⟨w, hw, _, hwe, hwg, hgm, hG, hL⟩ := h u hu
    exact ⟨w, hw, hwe, hwg, hgm, hG.trans (mul_le_mul_left hc _),
      hL.trans (mul_le_mul_left hc _)⟩

/-- Conditional form of Proposition `p.extension` (Section 8), with the
inputs identified in Section 8, and Section 8.
The same dimensional constant serves both (i) and (ii). The trace is
expressed by equality of the restricted Sobolev representatives. -/
theorem extension_core (hd : 3 ≤ d) {θ P : ℝ} (hθ : 0 < θ) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Bs : Set (Label d)},
      (obstacleSet Bs)ᶜ.Nonempty →
      (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
      (∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
        exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius) →
      (∀ (z : Vec d) (r : ℝ), 0 < r →
        ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
          (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
            (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
              ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
      (∀ x ∈ interior (obstacleSet Bs), ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius)) →
      volume (frontier (obstacleSet Bs)) = 0 →
      let K := obstacleSet Bs
      let E := Kᶜ
      let T := extend Bs
      (∀ u, EqOn (T u) u E) ∧
      (∀ a : ℝ, T (fun _ => a) = fun _ => a) ∧
      (∀ p ∈ extExponents d, ∀ u v : W1pFunction E p, ∀ a : ℝ,
        T (u.toFun + a • v.toFun) = T u + a • T v) ∧
      (∀ O : Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ v x : Vec d, ∀ u : Vec d → ℝ,
        extend ((fun β : Label d =>
          (⟨matVecMul O β.center + v, β.radius, β.generation⟩ : Label d)) '' Bs)
          (fun y => u (matVecMul O.transpose (y - v))) (matVecMul O x + v) = T u x) ∧
      (∀ p ∈ extExponents d, ∀ u : W1pFunction E p,
        ∃ w : W1pFunction (univ : Set (Vec d)) p,
          w.toFun = T u ∧ EqOn w.toFun u.toFun E ∧ EqOn w.grad u.grad E ∧
          vecLpNorm p univ w.grad ≤ ENNReal.ofReal C * vecLpNorm p E u.grad ∧
          eLpNorm w p volume ≤ ENNReal.ofReal C * eLpNorm u p (volumeOn E)) ∧
      (∀ p ∈ extExponents d, p ≠ 2 → ∀ u : H1Function E, VecMemLp p E u.grad →
        ∃ w : H1Function (univ : Set (Vec d)),
          w.toFun = T u ∧ vecLpNorm p univ w.grad ≤ ENNReal.ofReal C * vecLpNorm p E u.grad) ∧
      (∀ (z : Vec d) (R : ℝ), 0 < R →
        (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall z R).Nonempty →
          β.radius ≤ etaExt d * R) →
        let B := eBall z R
        let V := eBall z (1.05 * R) \ K
        (∀ u v : Vec d → ℝ, u =ᵐ[volumeOn V] v → T u =ᵐ[volumeOn B] T v) ∧
        (∀ p ∈ extExponents d, ∀ u : W1pFunction V p,
          ∃ w : W1pFunction B p,
            w.toFun = T u ∧ EqOn w.toFun u.toFun (B \ K) ∧ EqOn w.grad u.grad (B \ K) ∧
            vecLpNorm p B w.grad ≤ ENNReal.ofReal C * vecLpNorm p V u.grad ∧
            eLpNorm w p (volumeOn B) ≤ ENNReal.ofReal C * eLpNorm u p (volumeOn V)) ∧
        (∀ p ∈ extExponents d, p ≠ 2 → ∀ u : H1Function V, VecMemLp p V u.grad →
          ∃ w : H1Function B, w.toFun = T u ∧
            vecLpNorm p B w.grad ≤ ENNReal.ofReal C * vecLpNorm p V u.grad)) := by
  obtain ⟨C, hC, h⟩ := extension_core_mixed hd hθ hP
  refine ⟨C, hC, ?_⟩
  intro Bs hne hdens hdepth hclear hcover hwall
  obtain ⟨he, hc, hl, hcov, hg, hlocal⟩ := h (Bs := Bs) hne hdens hdepth hclear hcover hwall
  have h₂ : (2 : ℝ≥0∞) ∈ extExponents d := mem_insert _ _
  refine ⟨he, hc, hl, hcov, ?_, ?_, ?_⟩
  · intro p hp u
    obtain ⟨w, hw, hwe, hwg, _, hD, hL⟩ := hg p hp p hp u u.gradMemLp
    exact ⟨w, hw, hwe, hwg, hD, hL⟩
  · intro p hp _ u hu
    obtain ⟨w, hw, _, _, _, hD, _⟩ := hg 2 h₂ p hp u.toW1pFunction hu
    exact ⟨w.toH1Function, hw, hD⟩
  · intro z R hR hsmall
    obtain ⟨hdep, hloc⟩ := hlocal z R hR hsmall
    refine ⟨hdep, ?_, ?_⟩
    · intro p hp u
      obtain ⟨w, hw, hwe, hwg, _, hD, hL⟩ := hloc p hp p hp u u.gradMemLp
      exact ⟨w, hw, hwe, hwg, hD, hL⟩
    · intro p hp _ u hu
      obtain ⟨w, hw, _, _, _, hD, _⟩ := hloc 2 h₂ p hp u.toW1pFunction hu
      exact ⟨w.toH1Function, hw, hD⟩

end IsotropicDrift.Foundations.ExtensionCore

end

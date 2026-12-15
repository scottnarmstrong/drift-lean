/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletDrift.DriftSource
public import IsotropicDrift.Foundations.DirichletDrift.NormalizedDrift
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.DirichletCore.ExceptionalCover
import IsotropicDrift.Foundations.DirichletCore.Difference
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The drift estimate (e.end.drift)

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDrift

/-- Weak solutions depend on the representative of the gradient only. -/
theorem isWeakSolution_congr_grad {d : ℕ} {U : Set (Vec d)} {a : Vec d → Mat d}
    {b : Vec d → Vec d} {f : Vec d → ℝ} {u v : H1Function U}
    (h : u.grad =ᵐ[volume.restrict U] v.grad) (hu : IsWeakSolution U a b f u) :
    IsWeakSolution U a b f v := by
  intro φ
  obtain ⟨h1, h2, h3, h4⟩ := hu φ
  have e1 : (fun x => vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) =ᵐ[volume.restrict U]
      (fun x => vecDot (matVecMul (a x) (v.grad x)) (φ.grad x)) :=
    h.mono fun x hx => by simp only [hx]
  have e2 : (fun x => vecDot (b x) (u.grad x) * φ.toFun x) =ᵐ[volume.restrict U]
      (fun x => vecDot (b x) (v.grad x) * φ.toFun x) :=
    h.mono fun x hx => by simp only [hx]
  refine ⟨h1.congr_fun_ae e1, h2.congr_fun_ae e2, h3, ?_⟩
  rw [← integral_congr_ae e1, ← integral_congr_ae e2]
  exact h4

open Classical in
/-- The drift estimate e.end.drift (Section 15), for a Hölder source. -/
theorem end_drift_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C cD : ℝ, 0 ≤ C ∧ 0 < cD ∧ ∀ (K : DimensionalConstants d) {α : ℝ}, 1 < α →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
      ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → m₀ ≤ p.S.mBase →
      ∀ {n : ℕ} {H : Set (Label d)} (xU : Vec d) {R : ℝ}, 0 < R →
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
      (∀ β ∈ H, 3.6 * (cRad d * β.radius) ≤ rs / 30) →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      (∀ᵐ x ∂volume.restrict (U \ (⋃ o ∈ centers, eBall o rs)), ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ {b : Vec d → Vec d}, MemDriftLpOn U b →
      ∀ {ϱ f : Vec d → ℝ} {ϱbar : ℝ},
        MemLp (fun x => (ϱ x - ϱbar) * f x) 2 (volume.restrict U) →
      ∀ (uG V G : H1Function U), SameTrace uG G → SameTrace V G →
      IsWeakSolution U c b (fun x => ϱ x * f x) uG →
      IsWeakSolution U c 0 (fun x => ϱbar * f x) V →
      ∀ {Γ : ℝ}, 0 ≤ Γ →
      (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |uG.toFun x| ≤ Γ ∧ |V.toFun x| ≤ Γ) →
      ∀ {μ s : ℝ},
      (¬ f =ᵐ[volume.restrict U] 0 →
        centers = ∅ ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧
        ENNReal.ofReal R⁻¹ * negNorm U (fun x => ϱ x - ϱbar) ≤ ENNReal.ofReal μ ∧
        MemLp (fun x => ϱ x - ϱbar) ⊤ (volume.restrict U) ∧
        Real.sqrt (∫ x in U, (ϱ x - ϱbar) ^ 2) ≤ 5 * Real.sqrt (volume.real U) ∧
        holderSeminorm (closure U) s f < ⊤) →
      let ϑ := R * (avgLpNorm (driftExponent d) U ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
        (fun x => fluxMagnitude (c x) (b x)))).toReal
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if f =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) +
          μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) * Real.sqrt (volume.real U))
      M * ϑ ≤ cD →
      (eLpNorm (uG - V).toFun 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * ϑ * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨C, cD, hC, hcD, hMain⟩ := exists_drift_estimate d hd
  refine ⟨C, cD, hC, hcD, ?_⟩
  intro K α hα hSep
  obtain ⟨m₀, hcover⟩ := exists_hierarchy_exceptional_cutoff hd hα hSep
  refine ⟨m₀, ?_⟩
  intro p hK hA hm n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk
    hscale centers rs hrs hrsR hradc c k B hk₀ hc hOff hFloor b hb ϱ f ϱbar hF uG V G huGt hVt huG hV
    Γ hΓ0 hΓ μ s hsrc ϑ Vₑ Sf hMϑ
  obtain ⟨ψ, hLip, hRange, hgle, hgrad, hzero, hpiece, hone⟩ :=
    hcover p hK hA hm n H hH centers hrs hradc
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hUb : Bornology.IsBounded U :=
    (PoincareForms.isOpenBoundedConvexDomain_cube xU R).isBoundedDomain.isBounded
  obtain ⟨⟨z, hzv, hzg⟩, hdiff⟩ := weakSolution_sub_driftFree hd hU hUb hb huGt hVt huG hV
  have hz : IsWeakSolution U c b
      (fun x => (ϱ x - ϱbar) * f x - vecDot (b x) (V.grad x)) z.toH1Function :=
    isWeakSolution_congr_grad hzg.symm hdiff
  have hΓz : centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |z.toFun x| ≤ 2 * Γ := by
    intro hne
    filter_upwards [hzv, hΓ hne] with x h1 h2
    rw [h1]
    change |uG.toFun x - V.toFun x| ≤ 2 * Γ
    calc _ ≤ |uG.toFun x| + |V.toFun x| := abs_sub _ _
      _ ≤ 2 * Γ := by linarith only [h2.1, h2.2]
  have hT : ϑ = Real.sqrt R * (eLpNorm ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
      (fun x => fluxMagnitude (c x) (b x))) (driftExponent d) (volume.restrict U)).toReal :=
    mul_avgLpNorm_drift_eq (by omega) xU hR _
  have h := hMain xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale centers hrs hrsR
    hLip hRange hgle hgrad hzero hpiece hone hk₀ hc hOff hFloor hb (q := fun x => ϱ x - ϱbar)
    (f := f) hF z V hz hΓ0 hΓz hsrc
  dsimp only at h
  have h2 := h (by rw [← hT]; exact hMϑ)
  rw [← eLpNorm_congr_ae hzv, hT]
  exact h2


open Classical in
/-- The drift estimate e.end.drift for an `H¹` source (`s = 1`). -/
theorem end_drift_bound_h1 (d : ℕ) (hd : 3 ≤ d) :
    ∃ C cD : ℝ, 0 ≤ C ∧ 0 < cD ∧ ∀ (K : DimensionalConstants d) {α : ℝ}, 1 < α →
      90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep →
      ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → m₀ ≤ p.S.mBase →
      ∀ {n : ℕ} {H : Set (Label d)} (xU : Vec d) {R : ℝ}, 0 < R →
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
      (∀ β ∈ H, 3.6 * (cRad d * β.radius) ≤ rs / 30) →
      ∀ {c : Vec d → Mat d} {k B : ℝ}, 0 < k → RoughDrift.IsBoundedCoercive c U k B →
      (∀ᵐ x ∂volume.restrict (U \ fillBalls H 3.20),
        (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
          3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2) →
      (∀ᵐ x ∂volume.restrict (U \ (⋃ o ∈ centers, eBall o rs)), ∀ v : Vec d,
        vecEuclideanNorm v ≤ L * formMagnitude (symmPart (c x)) v) →
      ∀ {b : Vec d → Vec d}, MemDriftLpOn U b →
      ∀ {ϱ : Vec d → ℝ} {ϱbar : ℝ} (f : H1Function U),
        MemLp (fun x => (ϱ x - ϱbar) * f.toFun x) 2 (volume.restrict U) →
      ∀ (uG V G : H1Function U), SameTrace uG G → SameTrace V G →
      IsWeakSolution U c b (fun x => ϱ x * f.toFun x) uG →
      IsWeakSolution U c 0 (fun x => ϱbar * f.toFun x) V →
      ∀ {Γ : ℝ}, 0 ≤ Γ →
      (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |uG.toFun x| ≤ Γ ∧ |V.toFun x| ≤ Γ) →
      ∀ {μ : ℝ},
      (¬ f.toFun =ᵐ[volume.restrict U] 0 →
        centers = ∅ ∧ 0 < μ ∧
        ENNReal.ofReal R⁻¹ * negNorm U (fun x => ϱ x - ϱbar) ≤ ENNReal.ofReal μ ∧
        MemLp (fun x => ϱ x - ϱbar) ⊤ (volume.restrict U)) →
      let ϑ := R * (avgLpNorm (driftExponent d) U ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
        (fun x => fluxMagnitude (c x) (b x)))).toReal
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if f.toFun =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, f.toFun x ^ 2) +
          μ * (R * Real.sqrt (∫ x in U, vecNormSq (f.grad x))))
      M * ϑ ≤ cD →
      (eLpNorm (uG - V).toFun 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * ϑ * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨C, cD, hC, hcD, hMain⟩ := exists_drift_estimate_h1 d hd
  refine ⟨C, cD, hC, hcD, ?_⟩
  intro K α hα hSep
  obtain ⟨m₀, hcover⟩ := exists_hierarchy_exceptional_cutoff hd hα hSep
  refine ⟨m₀, ?_⟩
  intro p hK hA hm n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk
    hscale centers rs hrs hrsR hradc c k B hk₀ hc hOff hFloor b hb ϱ ϱbar f hF uG V G huGt hVt huG hV
    Γ hΓ0 hΓ μ hsrc ϑ Vₑ Sf hMϑ
  obtain ⟨ψ, hLip, hRange, hgle, hgrad, hzero, hpiece, hone⟩ :=
    hcover p hK hA hm n H hH centers hrs hradc
  have hU : IsOpen U := PoincareForms.isOpen_cube xU R
  have hUb : Bornology.IsBounded U :=
    (PoincareForms.isOpenBoundedConvexDomain_cube xU R).isBoundedDomain.isBounded
  obtain ⟨⟨z, hzv, hzg⟩, hdiff⟩ := weakSolution_sub_driftFree hd hU hUb hb huGt hVt huG hV
  have hz : IsWeakSolution U c b
      (fun x => (ϱ x - ϱbar) * f x - vecDot (b x) (V.grad x)) z.toH1Function :=
    isWeakSolution_congr_grad hzg.symm hdiff
  have hΓz : centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |z.toFun x| ≤ 2 * Γ := by
    intro hne
    filter_upwards [hzv, hΓ hne] with x h1 h2
    rw [h1]
    change |uG.toFun x - V.toFun x| ≤ 2 * Γ
    calc _ ≤ |uG.toFun x| + |V.toFun x| := abs_sub _ _
      _ ≤ 2 * Γ := by linarith only [h2.1, h2.2]
  have hT : ϑ = Real.sqrt R * (eLpNorm ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
      (fun x => fluxMagnitude (c x) (b x))) (driftExponent d) (volume.restrict U)).toReal :=
    mul_avgLpNorm_drift_eq (by omega) xU hR _
  have h := hMain xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale centers hrs hrsR
    hLip hRange hgle hgrad hzero hpiece hone hk₀ hc hOff hFloor hb (q := fun x => ϱ x - ϱbar)
    f hF z V hz hΓ0 hΓz hsrc
  dsimp only at h
  have h2 := h (by rw [← hT]; exact hMϑ)
  rw [← eLpNorm_congr_ae hzv, hT]
  exact h2

end IsotropicDrift.Foundations.DirichletDrift

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletDrift.DriftEstimate
public import IsotropicDrift.Frozen.Defs.NegNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
import IsotropicDrift.Foundations.DirichletCore.HolderSource
import IsotropicDrift.Foundations.Strips.SourceProduct

/-!
# The drift estimate for the two source classes

The paper, Section 15. A Hölder source is paired with
the fluctuation `ϱ - ϱ̄` through the library mollification estimate; an `H¹` source (with `s = 1`)
through the zero-trace product `f z ∈ W^{1,1}_0` and the negative-norm duality.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.DirichletCore

namespace IsotropicDrift.Foundations.DirichletDrift

open Classical in
/-- The drift estimate for a Hölder source (`f ∈ C^{0,s}`). -/
theorem exists_drift_estimate (d : ℕ) (hd : 3 ≤ d) :
    ∃ C cD : ℝ, 0 ≤ C ∧ 0 < cD ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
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
      ∀ {μ s : ℝ},
      (¬ f =ᵐ[volume.restrict U] 0 →
        centers = ∅ ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧
        ENNReal.ofReal R⁻¹ * negNorm U q ≤ ENNReal.ofReal μ ∧
        MemLp q ⊤ (volume.restrict U) ∧
        Real.sqrt (∫ x in U, q x ^ 2) ≤ 5 * Real.sqrt (volume.real U) ∧
        holderSeminorm (closure U) s f < ⊤) →
      let T := (eLpNorm ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
        (fun x => fluxMagnitude (c x) (b x))) (driftExponent d) (volume.restrict U)).toReal
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if f =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, f x ^ 2) +
          μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) * Real.sqrt (volume.real U))
      M * (Real.sqrt R * T) ≤ cD →
      (eLpNorm z.toFun 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * (Real.sqrt R * T) * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨Cs, Cb, cD, hCs, hCb, hcD, hcore⟩ := drift_estimate_core d hd
  obtain ⟨CH, hCH, hHold⟩ := exists_holder_density_pairing_bound d
  refine ⟨Cb + CH * (1 + 6 * Cs), cD, by positivity, hcD, ?_⟩
  intro p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk hscale
    centers rs hrs hrsR ψ hψ hRange hgle hgrad hzero hpiece hone c k B hk₀ hc hOff hFloor b hb q f hF
    z V hz Γ hΓ0 hΓ μ s hsrc T Vₑ Sf hMT
  have hsrc' : ¬ f =ᵐ[volume.restrict U] 0 → centers = ∅ ∧ 0 < μ ∧
      0 ≤ μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) * Real.sqrt (volume.real U) ∧
      |∫ x in U, q x * (f x * z.toFun x)| ≤
        CH * (R * μ * Real.sqrt (∫ x in U, f x ^ 2) * Real.sqrt (∫ x in U, vecNormSq (z.grad x)) +
          (1 + 5) * (μ ^ s * (R ^ s * (holderSeminorm U s f).toReal) * Real.sqrt (volume.real U)) *
            Real.sqrt (∫ x in U, z.toFun x ^ 2)) := by
    intro hf0
    obtain ⟨hce, hμ, hμ1, hs, hs1, hneg, hqTop, hq2, hfH⟩ := hsrc hf0
    refine ⟨hce, hμ, by positivity, ?_⟩
    have hH := hHold xU hR hμ hμ1 hs hs1 (K := 5) (by norm_num) hqTop hneg hq2 hfH z
    refine hH.trans (le_of_eq ?_)
    ring
  exact hcore hCH xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale centers hrs hrsR
    hψ hRange hgle hgrad hzero hpiece hone hk₀ hc hOff hFloor hb hF z V hz hΓ0 hΓ hsrc' hMT

open Classical in
/-- The `H¹` source version of the drift estimate (`s = 1`, `𝓕 |U|^{1/2} = R ‖∇f‖`). -/
theorem exists_drift_estimate_h1 (d : ℕ) (hd : 3 ≤ d) :
    ∃ C cD : ℝ, 0 ≤ C ∧ 0 < cD ∧ ∀ {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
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
      ∀ {q : Vec d → ℝ} (fh : H1Function U),
        MemLp (fun x => q x * fh.toFun x) 2 (volume.restrict U) →
      ∀ (z : H10Function U) (V : H1Function U),
      IsWeakSolution U c b (fun x => q x * fh.toFun x - vecDot (b x) (V.grad x)) z.toH1Function →
      ∀ {Γ : ℝ}, 0 ≤ Γ → (centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |z.toFun x| ≤ 2 * Γ) →
      ∀ {μ : ℝ},
      (¬ fh.toFun =ᵐ[volume.restrict U] 0 →
        centers = ∅ ∧ 0 < μ ∧
        ENNReal.ofReal R⁻¹ * negNorm U q ≤ ENNReal.ofReal μ ∧
        MemLp q ⊤ (volume.restrict U)) →
      let T := (eLpNorm ((U \ (⋃ o ∈ centers, eBall o rs)).indicator
        (fun x => fluxMagnitude (c x) (b x))) (driftExponent d) (volume.restrict U)).toReal
      let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
      let Sf := if fh.toFun =ᵐ[volume.restrict U] 0 then 0 else
        C * M * R * (μ * L * Real.sqrt (∫ x in U, fh.toFun x ^ 2) +
          μ * (R * Real.sqrt (∫ x in U, vecNormSq (fh.grad x))))
      M * (Real.sqrt R * T) ≤ cD →
      (eLpNorm z.toFun 2 (volume.restrict U)).toReal ≤
        C * M ^ 2 * R * (Real.sqrt R * T) * Vₑ + C * M * R * Sf +
        C * M * R * Real.sqrt centers.card * rs ^ ((d : ℝ) / 2 - 1) * Γ := by
  obtain ⟨Cs, Cb, cD, hCs, hCb, hcD, hcore⟩ := drift_estimate_core d hd
  refine ⟨Cb + 1 * (1 + 6 * Cs), cD, by positivity, hcD, ?_⟩
  intro p n H xU R hR U hH hAb gap hg hg' hgap κ kit hfill hStanding r M L hr hrad hM hL hk hscale
    centers rs hrs hrsR ψ hψ hRange hgle hgrad hzero hpiece hone c k B hk₀ hc hOff hFloor b hb q fh hF
    z V hz Γ hΓ0 hΓ μ hsrc T Vₑ Sf hMT
  have hsrc' : ¬ fh.toFun =ᵐ[volume.restrict U] 0 → centers = ∅ ∧ 0 < μ ∧
      0 ≤ μ * (R * Real.sqrt (∫ x in U, vecNormSq (fh.grad x))) ∧
      |∫ x in U, q x * (fh.toFun x * z.toFun x)| ≤
        1 * (R * μ * Real.sqrt (∫ x in U, fh.toFun x ^ 2) *
            Real.sqrt (∫ x in U, vecNormSq (z.grad x)) +
          (1 + 5) * (μ * (R * Real.sqrt (∫ x in U, vecNormSq (fh.grad x)))) *
            Real.sqrt (∫ x in U, z.toFun x ^ 2)) := by
    intro hf0
    obtain ⟨hce, hμ, hneg, hqTop⟩ := hsrc hf0
    refine ⟨hce, hμ, by positivity, ?_⟩
    have hH := Strips.abs_integral_source_mul_le_of_negNorm_le xU hR hμ.le q hqTop hneg fh z
    have h1 : 0 ≤ R * μ * Real.sqrt (∫ x in U, vecNormSq (fh.grad x)) *
        Real.sqrt (∫ x in U, z.toFun x ^ 2) := by positivity
    refine hH.trans ?_
    nlinarith only [h1]
  exact hcore (CP := 1) zero_le_one xU hR hH hAb hg hg' hgap hfill hStanding hr hrad hM hL hk hscale
    centers hrs hrsR hψ hRange hgle hgrad hzero hpiece hone hk₀ hc hOff hFloor hb hF z V hz hΓ0 hΓ
    hsrc' hMT

end IsotropicDrift.Foundations.DirichletDrift

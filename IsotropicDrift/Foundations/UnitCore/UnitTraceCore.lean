/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.W1p.Local
import IsotropicDrift.Foundations.UnitCore.CapacityApplication
public import IsotropicDrift.Foundations.UnitCore.CoefficientExtension
import IsotropicDrift.Foundations.UnitCore.ForcingApplication
import IsotropicDrift.Foundations.UnitCore.HarmonicSplit
import IsotropicDrift.Foundations.UnitCore.PositiveSolution
import IsotropicDrift.Foundations.UnitCore.ProfileBound
import IsotropicDrift.Foundations.UnitCore.RepairContainments
import IsotropicDrift.Foundations.UnitCore.RepairObservation
import IsotropicDrift.Foundations.UnitCore.RepairScales
import IsotropicDrift.Foundations.UnitCore.ShellApplication
import IsotropicDrift.Foundations.UnitCore.WellPosed
import IsotropicDrift.Proofs.Hierarchy.Scales
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Sobolev.H1.Mean

/-!
# The internal unit-trace theorem

Lemma l.unit in Section 13, from the geometric and
quantitative consequences in the paper, (T2)–(T3) in the paper,
and the coefficient hypotheses used in the paper. The local
Harnack inputs are the three applications of t.harnack
(Section 4) in the paper.
The exterior Sobolev input is e.rep.sob (Section 13).
The obstacle inclusions from p.fixed(b) are explicit.

The proof uses weak zero-trace tests, positive shifts, interior Morrey,
and padded conductor supersolutions. 
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.UnitCore

open Construction RoughDrift

private theorem ballUnion_mono_factor {d : ℕ} {L : Set (Label d)} {a b : ℝ}
    (hab : a ≤ b) (hL : ∀ β ∈ L, 0 < β.radius) : ballUnion a L ⊆ ballUnion b L := by
  intro x hx
  obtain ⟨β, hβ, h⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < a * β.radius from h).trans_le
    (mul_le_mul_of_nonneg_right hab (hL β hβ).le)⟩

private theorem weak_solution_congr_coeff {d : ℕ} {U : Set (Vec d)}
    {a b : CoeffField d} {F : Vec d → Vec d} {u : H1Function U}
    (h : a =ᵐ[volumeOn U] b) (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 F) :
    IsWeakDivergenceFormH10SolutionOn b U u 0 F := by
  intro φ
  obtain ⟨hi, he⟩ := hu φ
  have hflux : (fun x => vecDot (matVecMul (a x) (u.grad x)) (φ.grad x)) =ᵐ[volumeOn U]
      (fun x => vecDot (matVecMul (b x) (u.grad x)) (φ.grad x)) :=
    h.mono fun x hx => congrArg (fun A => vecDot (matVecMul A (u.grad x)) (φ.grad x)) hx
  exact ⟨⟨hi.flux_integrable.congr hflux, hi.source_integrable, hi.forcing_integrable⟩,
    (integral_congr_ae hflux).symm.trans he⟩

/-- The trace problem and estimates (i), (ii) of l.unit, with raw repair
data and the local Harnack and exterior Sobolev inputs recorded above.
The dimensional constants precede the hierarchy scales and all repair
data. The profile is the one in Section 13. -/
theorem unit_trace_core (d : ℕ) (hd : 3 ≤ d) (CH Λ C_count : ℝ)
    (hCH : 0 ≤ CH) (hΛ : 0 ≤ Λ) (hC_count : 0 ≤ C_count) :
    ∃ C_shell C : ℝ, 2 ≤ C_shell ∧ 0 ≤ C ∧
    ForHierarchyScales d fun K α S =>
    C_shell ≤ K.cShell →
    ∀ n : ℕ, 8 ≤ n →
    ∀ old : Set (Label d), IsAdmissibleHierarchy S n old →
    ∀ (z : Vec d) (R : ℝ) (N J W₀ : ℕ), 0 < R → 0 < N → N ≤ W₀ → J ≤ W₀ →
    ∀ (y : Fin N → Vec d) (ρ : Fin N → ℝ) (c : Fin J → Vec d) (t : Fin J → ℝ) (f : Fin N → Fin J),
      let r := S.r n
      let T := S.r (n + 1)
      let τ := K.tau α
      let L := S.bigL (n + 1)
      let ε := S.eps (n + 1)
      let H₀ := 2 * K.cShell
      let hat := fun j => cRad d * t j
      let W := euclideanBall z (2 * R)
      let H := ⋃ i, euclideanClosedBall (y i) (3.5 * ρ i)
      let G := ⋃ j, euclideanBall (c j) (4 * hat j)
      let Ω := W \ H
      let Ω₀ := W \ ⋃ i, euclideanClosedBall (y i) (ρ i)
      let X := W \ ⋃ j, euclideanBall (c j) (1.01 * t j)
      let profile := fun x : Vec d =>
        H₀ ^ N * (∑ i, (ρ i / vecEuclideanNorm (x - y i)) ^ (d - 2)) +
          r ^ (-(2.05 * τ)) * (∑ j, (min 1 (4 * hat j / vecEuclideanNorm (x - c j))) ^ (d - 2))
      R ≤ T → (W₀ : ℝ) ≤ C_count * Real.log r → H₀ ^ W₀ ≤ r ^ (0.0005 * τ) →
      (∀ i, 0 < ρ i ∧ ρ i ≤ r ^ (1 - 1.97 * τ)) → (∀ j, 0 < t j) →
      (∀ j, 4 * hat j ≤ 0.01 * r ^ (-(2.25 * τ)) * T) →
      (∀ i, euclideanBall (y i) (r ^ (0.20 * τ) * ρ i) ⊆ euclideanClosedBall (c (f i)) (t (f i))) →
      (∀ j, euclideanClosedBall (c j) (4 * hat j) ⊆ euclideanClosedBall z R) →
      (∀ i j, i ≠ j → 6 * (ρ i + ρ j) < vecEuclideanNorm (y i - y j)) →
      (∀ j k, j ≠ k → K.rSep * (t j + t k) < vecEuclideanNorm (c j - c k)) →
      (∀ β ∈ old, ∀ j, cRad d * β.radius ≤ r ^ (-(0.25 * τ)) * t j) →
    ∀ O : Set (Vec d), MeasurableSet O → ballUnion 2.50 old ⊆ O → O ⊆ ballUnion 2.6 old →
      (∀ i, ∀ x ∈ O ∩ (euclideanClosedBall (y i) (4 * ρ i) \ euclideanBall (y i) (2 * ρ i)),
        ∀ v ∈ connectedComponentIn O x, ∀ w ∈ connectedComponentIn O x,
          vecEuclideanNorm (v - w) ≤ min (gammaStar S) (S.r (n + 1 - 9) ^ (-(0.25 * τ))) * ρ i) →
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Oᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Oᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → AEStronglyMeasurable a (volumeOn W) →
      (∀ᵐ x ∂volumeOn W, ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
      (∀ᵐ x ∂volumeOn W, ∀ ξ, κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
      (∀ᵐ x ∂volumeOn W, x ∉ ballUnion 1.60 old → ∀ ξ,
        (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ) →
      (∀ x ∈ W, ∃ s b : ℝ, 0 < s ∧ 0 < b ∧ euclideanBall x s ⊆ W ∧
        ∃ k : Mat d, k.transpose = -k ∧
          ∀ᵐ w ∂volumeOn (euclideanBall x s), ∀ ξ,
            vecEuclideanNorm (matVecMul (a w - b • (1 + k)) ξ) ≤
              (K.cEff / 2) * b * vecEuclideanNorm ξ) →
    ∀ F : Vec d → Vec d, (∀ i : Fin d, MemLp (fun x => F x i) (2 * d : ℕ) (volumeOn W)) →
      (∀ᵐ x ∂volumeOn (W \ G), F x = 0) →
      (∀ᵐ x ∂volumeOn (Ω₀ ∩ O), F x = 0) →
      T ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn Ω₀)).toReal ≤
        2 * ε * L ^ (-(5 / 4 : ℝ)) →
      (∀ x ∈ W, ∃ s C₀ : ℝ, 0 < s ∧ euclideanBall x (2 * s) ⊆ W ∧
        ∀ (v : H1Function (euclideanBall x (2 * s))) (D : Vec d → Vec d),
          (∀ i : Fin d, MemLp (fun w => D w i) (2 * d : ℕ) (volumeOn (euclideanBall x (2 * s)))) →
          (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), vecEuclideanNorm (D w) ≤ vecEuclideanNorm (F w)) →
          (∀ᵐ w ∂volumeOn (euclideanBall x (2 * s)), 0 < v w) →
          IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) (euclideanBall x (2 * s))
            v 0 (fun w => v w • D w) →
          ∃ lo hi, hi - lo ≤ C₀ ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi) →
      (∀ i, ∀ x ∈ euclideanSphere (y i) (3.5 * ρ i),
        let s := 0.08 * ρ i
        let V := euclideanBall x (2 * s)
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.001 * s) →
        (∀ᵐ w ∂volumeOn (V ∩ ballUnion 2.10 old), F w = 0) →
        s * (avgLpNorm (2 * d : ℕ) V (fun w => vecEuclideanNorm (F w))).toReal ≤ 1 →
        ∀ v : H1Function V, (∀ᵐ w ∂volumeOn V, 0 < v w) →
          IsWeakDivergenceFormSolutionOn (fun w => (a w).transpose) V v 0 (fun w => v w • F w) →
          ∃ lo hi, hi - lo ≤ 2 * CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (s / 2)), Real.log (v w) ∈ Icc lo hi) →
      (∀ x ∈ X, ∀ D : ℝ, 0 < D → D ≤ 4 * R →
        let V := euclideanBall x (0.8 * D)
        let aExt := extendAdjointCoefficient Ω a
        (∀ β ∈ old, (eBall β.center (2.10 * β.radius) ∩ V).Nonempty → β.radius ≤ 0.0004 * D) →
        ∀ v : H1Function V, IsWeakDivergenceFormHarmonicOn aExt V v →
          (∀ᵐ w ∂volumeOn V, 0 < v w) →
          ∃ lo hi, hi - lo ≤ CH ∧
            ∀ᵐ w ∂volumeOn (euclideanBall x (0.2 * D)), Real.log (v w) ∈ Icc lo hi) →
    let good := fun v : H1Function W =>
      W1pLoc W (2 * d : ℕ) v.toFun ∧
      (∀ Q : Set (Vec d), IsCompact Q → Q ⊆ W → ∀ i : Fin d,
        MemLp (fun x => v.grad x i) (2 * d : ℕ) (volumeOn Q)) ∧
      (∀ x ∈ W, 0 < v x) ∧
      (∀ x ∈ Ω, (H₀ ^ N)⁻¹ ≤ v x ∧ v x ≤ H₀ ^ N) ∧
      (∀ x ∈ X, |v x - 1| ≤ C * profile x ∧ profile x ≤ C * r ^ (-(0.19 * τ)))
    ∃ u : H1Function W, MemH10 W (fun x => u x - 1) ∧ IsWeakAdjointSol a F W u ∧
      ContinuousOn u.toFun W ∧ good u ∧
      ∀ v : H1Function W,
        (∃ w : H10Function W, (fun x => v x - 1) =ᵐ[volumeOn W] w.toFun ∧
          v.grad =ᵐ[volumeOn W] w.grad) → IsWeakAdjointSol a F W v →
        (u.toFun =ᵐ[volumeOn W] v.toFun ∧ u.grad =ᵐ[volumeOn W] v.grad) ∧
        (ContinuousOn v.toFun W → good v) := by
  obtain ⟨S₀, δ, hS₀, hδ, hshell⟩ := exists_repair_exterior_cap d hd CH Λ hCH hΛ
  obtain ⟨c₂, hc₂, _, hsolve⟩ := exists_regular_positive_unit_trace d hd
  obtain ⟨C₀, hC₀, hprofile⟩ := exists_pointwise_repair_profile d hd Λ CH
  obtain ⟨C₁, hC₁, hbound⟩ := eventually_repair_profile_le d hd C_count hC_count
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨S₀, C, hS₀, hC, ?_⟩
  unfold ForHierarchyScales EventuallyDim EventuallyScales at *
  filter_upwards [hprofile] with γ hprofile
  have hceff : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 2 * c₂ :=
    (eventually_le_nhds (mul_pos two_pos hc₂)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hprofile, hceff] with ce hprofile hce
  filter_upwards [hprofile, eventually_ge_atTop (5 * cRad d)] with sep hprofile hsep
  filter_upwards [hprofile] with shell hprofile
  filter_upwards [hprofile] with drift hprofile
  filter_upwards [hprofile] with cap hprofile
  filter_upwards [hprofile] with dep hprofile
  filter_upwards [hprofile] with e hprofile
  intro K hγ hKce hKsep hKshell he I hdrift hcap hdep α hα hαd
  have hτ := hierarchy_tau_pos (K := K) hα
  have hsteps := (eventually_repair_forcing_application d hd Λ C_count hΛ hC_count (K.tau α) hτ).and
    (hbound (K.tau α) hτ)
  have huniform := eventually_repair_scales K hα hδ hsteps
  have hprof := hprofile K hγ hKce hKsep hKshell he I hdrift hcap hdep α hα hαd
  filter_upwards [hprof, huniform] with m hprof hlarge
  filter_upwards [hprof] with η hprof
  intro S hS hShell n _ old hold z R N J W₀ hR hN hNW hJW y ρ c t f
    r T τ L ε H₀ hat W H G Ω Ω₀ X profile hRT hlog hCap hρ ht hhat hcore hcand
    hsep₁ hsep₂ hOld O hO hO₁ hO₂ hT3 hSob a κ M hκ ha hM hEll hSharp hnear
    F hF hFsupport hFzero hT2 hEmptyH hAnnH hCapH good
  obtain ⟨⟨hforce, hupper⟩, hr, hrT, hL, hεD, hCoreScale, hOldScale, hGamma⟩ :=
    hlarge S hS n
  have hR₂ : 0 < 2 * R := by positivity
  have hT : 0 < T := hR.trans_le hRT
  have hL₁ : 1 ≤ L := (Real.one_le_rpow (hr.trans hrT) (by positivity : 0 ≤ K.tau α / 2)).trans hL
  have hε : 0 ≤ ε := div_nonneg (Real.rpow_nonneg hT.le _) (by norm_num)
  have hεT : ε ≤ 0.0001 * T ^ (-τ) := by
    change T ^ (-τ) / 10 ^ 4 ≤ _
    rw [div_eq_mul_inv, mul_comm]
    norm_num
  have hW : IsOpen W := isOpen_euclideanBall _ _
  have hWb : Bornology.IsBounded W := Metric.isBounded_ball.subset (euclideanBall_subset_supBall hR₂)
  have hWc : IsPreconnected W := (convex_euclideanBall _ _).isPreconnected
  have hWv : volume W ≠ 0 := (volume_euclideanBall_pos z hR₂).ne'
  let B := euclideanBall z (8 * R)
  have hWB : W ⊆ B := euclideanBall_mono hR₂.le (by linarith only [hR])
  have hA : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hhat₀ (j : Fin J) : 0 < hat j := mul_pos (zero_lt_one.trans_le hA) (ht j)
  have hOld₀ (β : Label d) (hβ : β ∈ old) := (hold.1.1 β hβ).1
  have hρ₀ (i : Fin N) := (hρ i).1
  have hO₂₁ := (ballUnion_mono_factor (by norm_num : (2.10 : ℝ) ≤ 2.50) hOld₀).trans hO₁
  have hO₁₆ := (ballUnion_mono_factor (by norm_num : (1.60 : ℝ) ≤ 2.50) hOld₀).trans hO₁
  have hSharpO : ∀ᵐ x ∂volumeOn W, x ∉ O → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) :=
    hSharp.mono fun x hx h x' => (hx (fun h' => h (hO₁₆ h')) x').1
  have hDiam (i : Fin N) (x : Vec d)
      (hx : x ∈ O ∩ (euclideanClosedBall (y i) (4 * ρ i) \ euclideanBall (y i) (2 * ρ i)))
      (v : Vec d) (hv : v ∈ connectedComponentIn O x)
      (w : Vec d) (hw : w ∈ connectedComponentIn O x) :
      vecEuclideanNorm (v - w) ≤ 0.00032 * ρ i :=
    (hT3 i x hx v hv w hw).trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans hGamma) (hρ₀ i).le)
  obtain ⟨hHG, hGW, h4W, _, hPcol, hQcover, hQcol⟩ :=
    repair_collar_containments hR hCoreScale hA (by rwa [hKsep]) y ρ c t f hρ₀ ht hcore hcand hsep₁ hsep₂
  obtain ⟨hXΩ, hXc, hDist⟩ := repair_observation_geometry (z := z) (R := R)
    hCoreScale y ρ c t f hρ₀ ht hcore
  let K₀ := euclideanClosedBall z R
  have hK₀ : IsCompact K₀ := isCompact_euclideanClosedBall z hR.le
  have hK₀W : K₀ ⊆ W := euclideanClosedBall_subset_euclideanBall hR.le (by linarith only [hR])
  have hGK : G ⊆ K₀ := iUnion_subset fun j => (euclideanBall_subset_euclideanClosedBall _ _).trans (hcand j)
  obtain ⟨u, htrace, hu, hcont, hrange, hreg, hgrad, huniq⟩ :=
    hsolve W hW hWb hWc hWv a F κ M hκ ha hM hEll hF K₀ hK₀ hK₀W
      (ae_mono (Measure.restrict_mono_set volume (sdiff_subset_sdiff_right hGK)) hFsupport) (by
        intro x hx
        obtain ⟨s, b, hs, hb, hsub, k, hk, h⟩ := hnear x hx
        refine ⟨s, b, hs, hb, hsub, k, hk, h.mono fun w hw ξ => (hw ξ).trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ (vecEuclideanNorm_nonneg ξ)
        apply mul_le_mul_of_nonneg_right _ hb.le
        rw [hKce]
        linarith only [hce]) hEmptyH
  have hEq := to_divergence_form hu
  have haB := isBoundedCoercive_of ha hM hEll
  have hFM := memDriftLpOn_of_components hF
  have hρT (i : Fin N) : 0 < ρ i ∧ 0.08 * ρ i ≤ T := by
    refine ⟨hρ₀ i, ?_⟩
    have hh := Real.rpow_le_rpow_of_exponent_le hr (show 1 - 1.97 * τ ≤ 1 by
      exact sub_le_self _ (mul_nonneg (by norm_num) hτ.le))
    rw [Real.rpow_one] at hh
    have hρ' := (hρ i).2.trans (hh.trans hrT)
    linarith only [hρ', hρ₀ i]
  have hBounds := hshell K.cShell hShell z R T ε L hR hRT hε hεD hL₁ N hN y ρ hρT h4W
    hsep₁ old hOld₀ O hO hO₁ hDiam hSob a κ (max M 0) hκ haB hSharpO F hFM hFzero hT2
    hAnnH u htrace hEq hcont hrange
  have hHH : IsCompact H := isCompact_iUnion fun i =>
    isCompact_euclideanClosedBall _ (mul_nonneg (by norm_num) (hρ₀ i).le)
  have hΩ : IsOpen Ω := hW.sdiff hHH.isClosed
  have hΩW : Ω ⊆ W := sdiff_subset
  have hΩ₀ : Ω ⊆ Ω₀ := by
    intro x hx
    refine ⟨hx.1, fun hm => hx.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hb := (hρ i).1
    have hd' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hb.le).mp hi
    exact mem_iUnion.mpr ⟨i, (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      (by linarith only [hd', hb])⟩
  have hA₀ : 2 ≤ H₀ := by
    have h := hS₀.trans hShell
    dsimp [H₀]
    linarith only [h]
  have hA₁ : 1 ≤ H₀ := by linarith only [hA₀]
  have hRange : ∀ᵐ x ∂volumeOn Ω, u x ∈ Icc (0 : ℝ) (H₀ ^ N) := by
    obtain ⟨l, k, hl, hr⟩ := hrange
    exact ae_restrict_of_forall_mem hΩ.measurableSet fun x hx =>
      ⟨hl.le.trans (hr x hx.1).1, (hBounds x hx).2⟩
  have hA_cap : H₀ ^ N ≤ r ^ (0.0005 * τ) := (pow_le_pow_right₀ hA₁ hNW).trans hCap
  let aExt := extendAdjointCoefficient Ω a
  have haExt := isBoundedCoercive_piecewise_transpose hΩ.measurableSet hΩW (hΩW.trans hWB) haB
  have hκExt : 0 < min κ 1 := lt_min hκ zero_lt_one
  have haExtΩ : IsBoundedCoercive aExt Ω (min κ 1) (max (max M 0) 1) := by
    have h := Measure.restrict_mono_set volume (hΩW.trans hWB)
    exact ⟨fun i j => (haExt.meas i j).mono_measure h, haExt.bound_nonneg, ae_mono h haExt.bound, ae_mono h haExt.coercive⟩
  have hSharp₂ : ∀ᵐ x ∂volumeOn W, x ∉ ballUnion 2.10 old → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ 2 * vecEuclideanNorm ξ :=
    hSharp.mono fun x hx h =>
      hx (fun h' => h (ballUnion_mono_factor (by norm_num : (1.60 : ℝ) ≤ 2.10) hOld₀ h'))
  have hSharpB := piecewise_transpose_bounds_off hΩ.measurableSet hΩW (hΩW.trans hWB) hSharp₂
  have hSharpΩ : ∀ᵐ x ∂volumeOn Ω, x ∉ O → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (aExt x) ξ) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (hΩW.trans hWB)) hSharpB] with x hx hxO v
    exact (hx (fun h => hxO (hO₂₁ h)) v).1
  have hT2Ω : T ^ (1 / 2 : ℝ) *
      (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn Ω)).toReal ≤
      2 * ε * L ^ (-(5 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hFM.2.mono_measure
        (Measure.restrict_mono_set volume (sdiff_subset : Ω₀ ⊆ W))).eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hΩ₀)))
      (Real.rpow_nonneg hT.le _)).trans hT2
  let uΩ := u.restrict hΩ hΩW
  obtain ⟨vf, hvf, hvfCap⟩ := hforce T L ε W₀ (H₀ ^ N) hT hrT hL hε hεT (by exact_mod_cast hN.trans_le hNW)
    hlog (by positivity) hA_cap Ω O hΩ (hWb.subset hΩW) hO J c hat (by exact_mod_cast hJW)
    (fun j => ⟨hhat₀ j, hhat j⟩) hSob aExt (min κ 1) (max (max M 0) 1) hκExt haExtΩ hSharpΩ F
    ⟨hFM.1.mono_measure (Measure.restrict_mono_set volume hΩW),
      hFM.2.mono_measure (Measure.restrict_mono_set volume hΩW)⟩
    (ae_mono (Measure.restrict_mono_set volume (inter_subset_inter_left _ hΩ₀)) hFzero)
    (ae_mono (Measure.restrict_mono_set volume (sdiff_subset_sdiff_left hΩW)) hFsupport) hT2Ω uΩ
    (hRange.mono fun x hx => by change |u x| ≤ _; rw [abs_of_nonneg hx.1]; exact hx.2)
  have hEqΩ : ∀ hΩ' : IsOpen Ω,
      IsWeakDivergenceFormH10SolutionOn aExt Ω (u.restrict hΩ' hΩW) 0 (fun x => u x • F x) := by
    intro hh
    apply weak_solution_congr_coeff _ (restrict_zero_source_flux hW hh hΩW hEq)
    exact ae_restrict_of_forall_mem hh.measurableSet fun x hx => (extendAdjointCoefficient_of_mem hx).symm
  have hOldNom (β : Label d) (hβ : β ∈ old) (j : Fin J) :
      β.radius ≤ 0.000001 * t j :=
    ((le_mul_of_one_le_left (hOld₀ β hβ).le hA).trans (hOld β hβ j)).trans
      (mul_le_mul_of_nonneg_right hOldScale (ht j).le)
  have hPsmall (i : Fin N) (β : Label d) (hβ : β ∈ old)
      (hm : (closedEBall β.center (2.10 * β.radius) ∩
        (euclideanBall (y i) (1.14 * (3.501 * ρ i)) \ euclideanClosedBall (y i) (3.501 * ρ i))).Nonempty) :
      2.10 * β.radius ≤ 0.0001 * (3.501 * ρ i) := by
    apply old_radius_on_padded_core_collar (by omega) (hOld₀ β hβ) _ (hρ₀ i) (hDiam i) hm
    intro w hw
    exact hO₁ (mem_iUnion₂.mpr ⟨β, hβ, (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (mul_pos (by norm_num) (hOld₀ β hβ))).mp hw⟩)
  have hPdist (x : Vec d) (hx : x ∈ X) (i : Fin N) (β : Label d) (hβ : β ∈ old) :
      β.radius ≤ 0.0001 * vecEuclideanNorm (x - y i) := by
    linarith only [hOldNom β hβ (f i), (hDist x hx i).2]
  have hQdist (x : Vec d) (_hx : x ∈ X) (j : Fin J)
      (hj : 5 * (4.01 * hat j) ≤ vecEuclideanNorm (x - c j)) (β : Label d) (hβ : β ∈ old) :
      β.radius ≤ 0.0001 * vecEuclideanNorm (x - c j) := by
    have htj : t j ≤ hat j := le_mul_of_one_le_left (ht j).le hA
    linarith only [hOldNom β hβ j, hj, htj, hhat₀ j]
  let G₀ := ⋃ j, euclideanClosedBall (c j) (4 * hat j)
  have hGG₀ : G ⊆ G₀ := iUnion_mono fun j => euclideanBall_subset_euclideanClosedBall _ _
  have hFout : ∀ᵐ x ∂volumeOn (W \ G₀), u x • F x = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (sdiff_subset_sdiff_right hGG₀))
      hFsupport] with x hx
    rw [hx, smul_zero]
  have hHG₀ : H ⊆ G₀ := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨f i, hHG i hi⟩
  have hTail := hprof S hS n old hold z R r τ H₀ hR hr hτ.le hA₀ N J hN y ρ c hat hρ₀ hhat₀
    hHG₀ (by
      intro i x hx
      have hi := hρ₀ i
      apply h4W i
      exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
        (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hx).trans
          (by linarith only [hi]))) (by
      intro j x hx
      have hj := hhat₀ j
      exact hQcover j ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
        (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hx).trans_lt
          (by linarith only [hj]))))
    hPcol hQcol hPsmall (by
      intro j β hβ _
      have htj : t j ≤ hat j := le_mul_of_one_le_left (ht j).le hA
      linarith only [hOldNom β hβ j, htj, hhat₀ j])
    X hXΩ hXc hPdist hQdist O hO hO₂₁ hO₂ hSob aExt (min κ 1) (max (max M 0) 1) hκExt haExt
    hSharpB hCapH (fun x => u x • F x) hFout u htrace hcont hRange hEqΩ vf hvf hvfCap
  have hPositive : ∀ x ∈ W, 0 < u x := by
    obtain ⟨l, k, hl, h⟩ := hrange
    exact fun x hx => hl.trans_le (h x hx).1
  have hII : ∀ x ∈ X, |u x - 1| ≤ C * profile x ∧ profile x ≤ C * r ^ (-(0.19 * τ)) := by
    intro x hx
    have hP : 0 ≤ profile x := by
      dsimp only [profile]
      apply add_nonneg
      · exact mul_nonneg (pow_nonneg (zero_le_one.trans hA₁) _)
          (Finset.sum_nonneg fun i _ => pow_nonneg (div_nonneg (hρ₀ i).le (vecEuclideanNorm_nonneg _)) _)
      · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)
          (Finset.sum_nonneg fun j _ => pow_nonneg (le_min zero_le_one
            (div_nonneg (mul_nonneg (by norm_num) (hhat₀ j).le) (vecEuclideanNorm_nonneg _))) _)
    refine ⟨(hTail x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP), ?_⟩
    have h := hupper N J W₀ H₀ hA₁ hNW hJW hlog hCap x y c ρ hat
      (fun i => ⟨(hρ₀ i).le, (hDist x hx i).1⟩) (fun j => (hhat₀ j).le)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans hr) _))
  refine ⟨u, htrace, hu, hcont, ⟨hreg, hgrad, hPositive, hBounds, hII⟩, ?_⟩
  intro v hv hvEq
  obtain ⟨hval, hg⟩ := huniq v hv hvEq
  refine ⟨⟨hval, hg⟩, fun hcv => ?_⟩
  have heq := Measure.eqOn_open_of_ae_eq hval hW hcont hcv
  refine ⟨hreg.congr_ae hval, ?_, fun x hx => heq hx ▸ hPositive x hx,
    fun x hx => heq hx.1 ▸ hBounds x hx, ?_⟩
  · intro Q hQ hQW i
    refine MemLp.ae_eq ?_ (hgrad Q hQ hQW i)
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hQW) hg] with x hx
    exact congrFun hx i
  · intro x hx
    exact ⟨heq hx.1 ▸ (hII x hx).1, (hII x hx).2⟩

end IsotropicDrift.Foundations.UnitCore

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Comparator.B.SolutionBasic
public import IsotropicDrift.Frozen.TheoremB

/-!
# Comparator solution: `operator_at_large_scales`

The vocabulary of `Comparator/B/SolutionBasic.lean` is the Challenge's, under the namespace
`DriftChallenge`.  This file proves the Challenge theorem from the theorem
`IsotropicDrift.operator_at_large_scales`: structure-valued data are transported along the evident
field-by-field maps (`Bridge`), and every definition of the vocabulary unfolds to the same term as
the project's.
-/

@[expose] public section

namespace DriftChallenge

section
open scoped ENNReal

namespace Bridge

variable {d : ℕ} {U : Set (PDE.Vec d)}

/-- The project's `H¹` function with the same data. -/
def toH1 (u : PDE.H1Function U) : _root_.PDE.H1Function U :=
  ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩

/-- The vocabulary's `H¹` function with the same data. -/
def ofH1 (u : _root_.PDE.H1Function U) : PDE.H1Function U :=
  ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩

/-- The project's `W^{1,p}` function with the same data. -/
def toW {p : ℝ≥0∞} (g : PDE.W1pFunction U p) : _root_.PDE.W1pFunction U p :=
  ⟨g.toFun, g.grad, g.memLp, g.gradMemLp, g.hasWeakGradient⟩

/-- The project's `H¹₀` function with the same data. -/
def toH10 (v : PDE.H10Function U) : _root_.PDE.H10Function U :=
  { toH1 v.toH1Function with
    approx := v.approx
    approx_smooth := v.approx_smooth
    approx_hasCompactSupport := v.approx_hasCompactSupport
    approx_support_subset := v.approx_support_subset
    tendsto_approx := v.tendsto_approx
    tendsto_approx_grad := v.tendsto_approx_grad }

/-- The vocabulary's `H¹₀` function with the same data. -/
def ofH10 (v : _root_.PDE.H10Function U) : PDE.H10Function U :=
  { ofH1 v.toH1Function with
    approx := v.approx
    approx_smooth := v.approx_smooth
    approx_hasCompactSupport := v.approx_hasCompactSupport
    approx_support_subset := v.approx_support_subset
    tendsto_approx := v.tendsto_approx
    tendsto_approx_grad := v.tendsto_approx_grad }

/-- The vocabulary's `W^{1,p}` function with the same data. -/
def ofW {p : ℝ≥0∞} (g : _root_.PDE.W1pFunction U p) : PDE.W1pFunction U p :=
  ⟨g.toFun, g.grad, g.memLp, g.gradMemLp, g.hasWeakGradient⟩

end Bridge
end

section
open scoped ENNReal
open MeasureTheory

namespace Bridge

/-- The vocabulary's dimensional constants with the same data. -/
def ofDC {d : ℕ} (K : _root_.IsotropicDrift.DimensionalConstants d) :
    IsotropicDrift.DimensionalConstants d :=
  ⟨K.gammaA, K.gammaA_pos, K.gammaA_le, K.cEff, K.cEff_pos, K.cEff_le, K.rSep, K.rSep_ge, K.cShell,
    K.two_le_cShell, K.c0, K.c0_pos, K.c0_le, K.c0_le_cEff⟩

/-- The vocabulary's scale parameters with the same data. -/
def ofS {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) : IsotropicDrift.ScaleParameters (ofDC K) α :=
  ⟨S.one_lt_alpha, S.mBase, S.one_le_mBase⟩

/-- The project's label with the same data. -/
def toLabel {d : ℕ} (β : IsotropicDrift.Label d) : _root_.IsotropicDrift.Label d :=
  ⟨β.center, β.radius, β.generation⟩

/-- The vocabulary's label with the same data. -/
def ofLabel {d : ℕ} (β : _root_.IsotropicDrift.Label d) : IsotropicDrift.Label d :=
  ⟨β.center, β.radius, β.generation⟩

theorem toLabel_injective {d : ℕ} : Function.Injective (toLabel (d := d)) := by
  intro β γ h
  cases β
  cases γ
  simpa [toLabel] using h

theorem toLabel_surjective {d : ℕ} : Function.Surjective (toLabel (d := d)) :=
  fun β => ⟨ofLabel β, rfl⟩

/-- The project's test function with the same data. -/
def toWT {d : ℕ} {U : Set (PDE.Vec d)} (φ : PDE.WeakTestFunction U) : _root_.PDE.WeakTestFunction U :=
  ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

theorem mShifted_eq {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) :
    ∀ n : ℕ, (ofS S).mShifted n = S.mShifted n
  | 0 => rfl
  | n + 1 => by
    show ⌈(1 + K.tau α / 2) * ((ofS S).mShifted n : ℝ)⌉₊ = ⌈(1 + K.tau α / 2) * (S.mShifted n : ℝ)⌉₊
    rw [mShifted_eq S n]

theorem m_eq {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (n : ℕ) : (ofS S).m n = S.m n :=
  mShifted_eq S (n + 2)

theorem r_eq {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (n : ℕ) : (ofS S).r n = S.r n := by
  unfold IsotropicDrift.ScaleParameters.r _root_.IsotropicDrift.ScaleParameters.r
  rw [m_eq]

theorem capN_eq {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (n : ℕ) : (ofS S).capN n = S.capN n := by
  unfold IsotropicDrift.ScaleParameters.capN _root_.IsotropicDrift.ScaleParameters.capN
  rw [m_eq]
  rfl

theorem stage_eq {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (n : ℕ) : (ofS S).stage n = S.stage n := by
  unfold IsotropicDrift.ScaleParameters.stage _root_.IsotropicDrift.ScaleParameters.stage
  simp only [m_eq]
  rfl

theorem iUnion_label {d : ℕ} {X : Type*} (H : Set (_root_.IsotropicDrift.Label d))
    (f : IsotropicDrift.Label d → Set X) (g : _root_.IsotropicDrift.Label d → Set X)
    (hfg : ∀ β, f β = g (toLabel β)) :
    (⋃ β ∈ toLabel ⁻¹' H, f β) = ⋃ β ∈ H, g β := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
  constructor
  · rintro ⟨β, hβ, hx⟩
    exact ⟨toLabel β, hβ, by rwa [hfg] at hx⟩
  · rintro ⟨β, hβ, hx⟩
    exact ⟨ofLabel β, hβ, by rw [hfg]; exact hx⟩

theorem ballUnion_eq {d : ℕ} (θ : ℝ) (H : Set (_root_.IsotropicDrift.Label d)) :
    IsotropicDrift.ballUnion θ (toLabel ⁻¹' H) = _root_.IsotropicDrift.ballUnion θ H :=
  iUnion_label H _ _ fun _ => rfl

theorem faceModified_eq {d : ℕ} (K : _root_.IsotropicDrift.DimensionalConstants d)
    (H : Set (_root_.IsotropicDrift.Label d)) (Q : Set (PDE.Vec d)) (σ : ℝ)
    (c : PDE.Vec d → PDE.Mat d) :
    IsotropicDrift.faceModified (ofDC K) (toLabel ⁻¹' H) Q σ c =
      _root_.IsotropicDrift.faceModified K H Q σ c := by
  funext x
  have hm : (x ∈ ⋃ β ∈ (toLabel ⁻¹' H : Set (IsotropicDrift.Label d)),
        ⋃ (_ : (IsotropicDrift.eBall β.center ((ofDC K).rSep * β.radius) ∩ frontier Q).Nonempty),
          Q ∩ IsotropicDrift.eBall β.center (4 * (IsotropicDrift.cRad d * β.radius))) ↔
      x ∈ ⋃ β ∈ H, ⋃ (_ : (_root_.IsotropicDrift.eBall β.center (K.rSep * β.radius) ∩
          frontier Q).Nonempty),
        Q ∩ _root_.IsotropicDrift.eBall β.center (4 * (_root_.IsotropicDrift.cRad d * β.radius)) := by
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨β, hβ, hne, hx⟩
      exact ⟨toLabel β, hβ, hne, hx⟩
    · rintro ⟨β, hβ, hne, hx⟩
      exact ⟨ofLabel β, hβ, hne, hx⟩
  unfold IsotropicDrift.faceModified _root_.IsotropicDrift.faceModified
  by_cases h : x ∈ ⋃ β ∈ H, ⋃ (_ : (_root_.IsotropicDrift.eBall β.center (K.rSep * β.radius) ∩
          frontier Q).Nonempty),
        Q ∩ _root_.IsotropicDrift.eBall β.center (4 * (_root_.IsotropicDrift.cRad d * β.radius))
  · simp only [h, hm.mpr h, ↓reduceIte]
  · simp only [h, mt hm.mp h, ↓reduceIte]

theorem isHierarchy_iff {d : ℕ} (n : ℕ) (H : Set (_root_.IsotropicDrift.Label d)) :
    IsotropicDrift.IsHierarchy n (toLabel ⁻¹' H) ↔ _root_.IsotropicDrift.IsHierarchy n H := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun β hβ => h1 (ofLabel β) hβ, fun S hS => ?_⟩
    refine ((h2 S hS).image toLabel).subset ?_
    intro β hβ
    exact ⟨ofLabel β, hβ, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun β hβ => h1 (toLabel β) hβ, fun S hS => ?_⟩
    exact ((h2 S hS).preimage (toLabel_injective.injOn)).subset fun β hβ => hβ

theorem admissible_iff {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (n : ℕ)
    (H : Set (_root_.IsotropicDrift.Label d)) :
    IsotropicDrift.IsAdmissibleHierarchy (ofS S) n (toLabel ⁻¹' H) ↔
      _root_.IsotropicDrift.IsAdmissibleHierarchy S n H := by
  unfold IsotropicDrift.IsAdmissibleHierarchy _root_.IsotropicDrift.IsAdmissibleHierarchy
  simp only [r_eq, capN_eq]
  refine and_congr (isHierarchy_iff n H) (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro h β hβ β' hβ' hne hg
      exact h (ofLabel β) hβ (ofLabel β') hβ' (fun e => hne (congrArg toLabel e)) hg
    · intro h β hβ β' hβ' hne hg
      exact h (toLabel β) hβ (toLabel β') hβ' (fun e => hne (toLabel_injective e)) hg
  · constructor
    · intro h β hβ
      exact h (ofLabel β) hβ
    · intro h β hβ
      exact h (toLabel β) hβ
  · refine forall_congr' fun k => forall_congr' fun y => ?_
    have hset : {β ∈ H | β.generation = k ∧ β.center ∈ _root_.IsotropicDrift.cube y (S.r k)} =
        toLabel '' {β ∈ (toLabel ⁻¹' H : Set (IsotropicDrift.Label d)) |
          β.generation = k ∧ β.center ∈ IsotropicDrift.cube y (S.r k)} := by
      ext β
      constructor
      · intro hβ
        exact ⟨ofLabel β, hβ, rfl⟩
      · rintro ⟨γ, hγ, rfl⟩
        exact hγ
    rw [hset, toLabel_injective.encard_image]

theorem isCovariantHierarchy_iff {d : ℕ} {Ω : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (H : Ω → Set (_root_.IsotropicDrift.Label d)) :
    IsotropicDrift.IsCovariantHierarchy a bs (fun ω => toLabel ⁻¹' H ω) ↔
      _root_.IsotropicDrift.IsCovariantHierarchy a bs H := by
  have hshift : ∀ (v : PDE.Vec d) (T : Set (IsotropicDrift.Label d)),
      toLabel '' ((IsotropicDrift.Label.translate v) '' T) =
        (_root_.IsotropicDrift.Label.translate v) '' (toLabel '' T) := by
    intro v T
    rw [Set.image_image, Set.image_image]
    rfl
  constructor
  · rintro ⟨Ψ, hΨ, hcov⟩
    refine ⟨fun a' bs' => toLabel '' Ψ a' bs', fun ω => ?_, fun z a' bs' => ?_⟩
    · have h0 : toLabel ⁻¹' H ω = Ψ (a ω) (fun k => bs k ω) := hΨ ω
      show H ω = toLabel '' Ψ (a ω) (fun k => bs k ω)
      rw [← h0]
      exact (Set.image_preimage_eq _ toLabel_surjective).symm
    · exact (congrArg (fun T => toLabel '' T) (hcov z a' bs')).trans (hshift _ _)
  · rintro ⟨Ψ, hΨ, hcov⟩
    refine ⟨fun a' bs' => toLabel ⁻¹' Ψ a' bs', fun ω => ?_, fun z a' bs' => ?_⟩
    · exact congrArg (fun T => toLabel ⁻¹' T) (hΨ ω)
    · refine (congrArg (fun T => toLabel ⁻¹' T) (hcov z a' bs')).trans ?_
      ext β
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨γ, hγ, hβ⟩
        exact ⟨ofLabel γ, hγ, toLabel_injective hβ⟩
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨toLabel γ, hγ, rfl⟩

theorem solZero_iff {d : ℕ} (U : Set (PDE.Vec d)) (g : PDE.Vec d → PDE.Vec d) :
    IsotropicDrift.IsSolZero U g ↔ _root_.IsotropicDrift.IsSolZero U g :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun φ => h2 (ofH1 φ)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun φ => h2 (toH1 φ)⟩⟩

theorem isCoarseGrainedMatrix_iff {d : ℕ} (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d)
    (A : IsotropicDrift.Mat2 d) :
    IsotropicDrift.IsCoarseGrainedMatrix U c A ↔ _root_.IsotropicDrift.IsCoarseGrainedMatrix U c A := by
  unfold IsotropicDrift.IsCoarseGrainedMatrix _root_.IsotropicDrift.IsCoarseGrainedMatrix
  refine and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun q => ?_)
  have hset : {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d,
        IsotropicDrift.IsSolZero U g ∧
          e = IsotropicDrift.cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)} =
      {e : ℝ | ∃ φ : _root_.PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d,
        _root_.IsotropicDrift.IsSolZero U g ∧
          e = _root_.IsotropicDrift.cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)} := by
    ext e
    constructor
    · rintro ⟨φ, g, hg, he⟩
      exact ⟨toH10 φ, g, (solZero_iff U g).mp hg, he⟩
    · rintro ⟨φ, g, hg, he⟩
      exact ⟨ofH10 φ, g, (solZero_iff U g).mpr hg, he⟩
  rw [hset]
  exact Iff.rfl

theorem excessAtMost_iff {d : ℕ} (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (σ x : ℝ) :
    IsotropicDrift.ExcessAtMost U c σ x ↔ _root_.IsotropicDrift.ExcessAtMost U c σ x := by
  unfold IsotropicDrift.ExcessAtMost _root_.IsotropicDrift.ExcessAtMost
  exact and_congr Iff.rfl (exists_congr fun A =>
    and_congr (isCoarseGrainedMatrix_iff U c A) Iff.rfl)

theorem structureBounds_iff {d : ℕ} {K : _root_.IsotropicDrift.DimensionalConstants d} {α : ℝ}
    (S : _root_.IsotropicDrift.ScaleParameters K α) (C : ℝ) (a : PDE.Vec d → PDE.Mat d)
    (b : PDE.Vec d → PDE.Vec d) (n : ℕ) (σ : ℝ) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
    (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d)
    (H : Set (_root_.IsotropicDrift.Label d)) (m : ℕ) (Bstar : Set (PDE.Vec d)) :
    IsotropicDrift.StructureBounds (ofS S) C a b n σ ρ Dρ h Dh (toLabel ⁻¹' H) m Bstar ↔
      _root_.IsotropicDrift.StructureBounds S C a b n σ ρ Dρ h Dh H m Bstar := by
  unfold IsotropicDrift.StructureBounds _root_.IsotropicDrift.StructureBounds
  simp only [ballUnion_eq, faceModified_eq, excessAtMost_iff, r_eq]
  exact Iff.rfl

theorem hasSupportedSmoothApproximation_iff {d : ℕ} {U : Set (PDE.Vec d)} {p : ℝ≥0∞}
    (φ : PDE.W1pFunction U p) :
    φ.HasSupportedSmoothApproximation ↔ (toW φ).HasSupportedSmoothApproximation := by
  constructor
  · rintro ⟨A⟩
    exact ⟨⟨A.approx, A.approx_smooth, A.approx_hasCompactSupport, A.approx_tsupport_subset,
      A.tendsto_value, A.tendsto_grad⟩⟩
  · rintro ⟨A⟩
    exact ⟨⟨A.approx, A.approx_smooth, A.approx_hasCompactSupport, A.approx_tsupport_subset,
      A.tendsto_value, A.tendsto_grad⟩⟩

theorem negNorm_eq {d : ℕ} (U : Set (PDE.Vec d)) (w : PDE.Vec d → ℝ) :
    IsotropicDrift.negNorm U w = _root_.IsotropicDrift.negNorm U w := by
  unfold IsotropicDrift.negNorm _root_.IsotropicDrift.negNorm
  apply le_antisymm
  · refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun hn => iSup_le fun hi => ?_
    exact le_iSup_of_le (toW φ) (le_iSup_of_le ((hasSupportedSmoothApproximation_iff φ).mp hφ)
      (le_iSup_of_le hn (le_iSup_of_le hi le_rfl)))
  · refine iSup_le fun φ => iSup_le fun hφ => iSup_le fun hn => iSup_le fun hi => ?_
    refine le_iSup_of_le (ofW φ) (le_iSup_of_le ?_ (le_iSup_of_le hn (le_iSup_of_le hi le_rfl)))
    exact (hasSupportedSmoothApproximation_iff (ofW φ)).mpr hφ

theorem w1pLoc_iff {d : ℕ} (U : Set (PDE.Vec d)) (p : ℝ≥0∞) (u : PDE.Vec d → ℝ) :
    PDE.W1pLoc U p u ↔ _root_.PDE.W1pLoc U p u := by
  constructor
  · intro h V hV hc hU
    obtain ⟨v, hv⟩ := h V hV hc hU
    exact ⟨toW v, hv⟩
  · intro h V hV hc hU
    obtain ⟨v, hv⟩ := h V hV hc hU
    exact ⟨ofW v, hv⟩

theorem isW1pLocWithGrad_iff {d : ℕ} (p : ℝ≥0∞) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) :
    IsotropicDrift.IsW1pLocWithGrad p u Du ↔ _root_.IsotropicDrift.IsW1pLocWithGrad p u Du :=
  and_congr (w1pLoc_iff _ p u) Iff.rfl

end Bridge
end

section

open MeasureTheory Filter

universe u

namespace IsotropicDrift

/-- **Theorem B** (the operator at large scales): there are stage data `σ, ρ, h, H` of the drift
problem satisfying the structure estimates (i)–(iv) below, outside an exceptional event controlled by the
random scales `Xbd ≤ X`. -/
theorem operator_at_large_scales (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ S : ScaleParameters K α,
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ K.c0 ∧
    ∃ C c C₀ : ℝ, 0 < c ∧
    ∀ Lam η : ℝ, 1 ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ 1 + η →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
      ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
    ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : ℕ → Ω → Set (Label d)),
      -- the stage data: ranges, regularity, measurability, covariance, admissibility
      (∀ n : ℕ, 1 / 2 ≤ σ n ∧ σ n ≤ 2 ∧
        Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
        IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
        IsCovariantHierarchy a bs (H n) ∧
        ∀ ω, Continuous (ρ n ω) ∧ (∀ x, 0 < ρ n ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρ n ω) (Dρ n ω) ∧
          (∀ x, (h n ω x).transpose = -h n ω x) ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h n ω x i j) (Dh n ω i j)) ∧
          IsAdmissibleHierarchy S n (H n ω)) ∧
      -- (i)
      (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
        |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
            |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
      -- (ii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
        ∃ centers : Finset (PDE.Vec d), (centers.card : ℝ) ≤ C * (m : ℝ) ^ 2 ∧
          StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m
            (⋃ x ∈ centers,
              eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m)))) ∧
      -- (iii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m ∅ ∧
          ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
              negNorm (triadicCube d m) (fun x => ρ (S.stage m) ω x - ρbar) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
          avgLpNorm 2 (triadicCube d m) (ρ (S.stage m) ω) ≤ 3) ∧
      -- (iv)
      ∃ (ρinv : Ω → PDE.Vec d → ℝ) (Dρinv : Ω → PDE.Vec d → PDE.Vec d),
        Measurable (Function.uncurry ρinv) ∧ IsCovariantField a bs ρinv ∧
        IsJointlyStationary P a bs
          (Sum.elim (fun n : ℕ => ρ n)
            (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x => h q.1 ω x q.2.1 q.2.2)
              (fun _ : Unit => ρinv))) ∧
        (∀ᵐ ω ∂P,
          TendstoLocallyUniformly (fun n => ρ n ω) (fun x => ρbar * ρinv ω x) atTop ∧
          Continuous (ρinv ω) ∧ (∀ x, 0 < ρinv ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) (Dρinv ω) ∧
          ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
            Integrable (fun x => PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x)) ∧
            ∫ x, PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x) = 0) ∧
        ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρinv ω x)) ∂P = 1 ∧
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α) := by
  obtain ⟨K, HK⟩ := _root_.IsotropicDrift.operator_at_large_scales d hd
  refine ⟨Bridge.ofDC K, fun α hα hαd => ?_⟩
  obtain ⟨S, η₀, hη₀, hη₀', C, c, C₀, hc, Hmain⟩ := HK α hα hαd
  refine ⟨Bridge.ofS S, η₀, hη₀, hη₀', C, c, C₀, hc, ?_⟩
  intro Lam η hL hη hηη hLη Ω _ P _ a bs b hA hS hE hD hP hDL
  obtain ⟨ρbar, ahom, h1, h2, h3, h4, Xbd, X, hXm, hXm', hX, htail, σ, ρ, Dρ, h, Dh, H, hstage, hi,
    hii, hiii, hiv⟩ := Hmain Lam η hL hη hηη hLη Ω P a bs b hA hS hE hD hP hDL
  refine ⟨ρbar, ahom, h1, h2, h3, h4, Xbd, X, hXm, hXm', hX, htail, σ, ρ, Dρ, h, Dh,
    fun n ω => Bridge.toLabel ⁻¹' H n ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨s1, s2, m1, m2, c1, c2, cH, hω⟩ := hstage n
    refine ⟨s1, s2, m1, m2, c1, c2, (Bridge.isCovariantHierarchy_iff a bs (H n)).mpr cH, fun ω => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hω ω
    exact ⟨p1, p2, (Bridge.isW1pLocWithGrad_iff _ _ _).mpr p3, p4,
      fun i j => (Bridge.isW1pLocWithGrad_iff _ _ _).mpr (p5 i j),
      (Bridge.admissible_iff S n (H n ω)).mpr p6⟩
  · intro n
    rw [Bridge.r_eq]
    exact hi n
  · filter_upwards [hii] with ω hω
    intro m hm hXm
    obtain ⟨centers, hcard, hsb⟩ := hω m hm hXm
    rw [Bridge.stage_eq]
    exact ⟨centers, hcard, (Bridge.structureBounds_iff S C _ _ _ _ _ _ _ _ _ _ _).mpr hsb⟩
  · filter_upwards [hiii] with ω hω
    intro m hm hXm
    obtain ⟨hb, hn, hav⟩ := hω m hm hXm
    rw [Bridge.stage_eq]
    refine ⟨(Bridge.structureBounds_iff S C _ _ _ _ _ _ _ _ _ _ _).mpr hb, ?_, hav⟩
    rw [Bridge.negNorm_eq]
    exact hn
  · obtain ⟨ρinv, Dρinv, k1, k2, k3, k4, k5, k6⟩ := hiv
    refine ⟨ρinv, Dρinv, k1, k2, k3, ?_, k5, k6⟩
    filter_upwards [k4] with ω hω
    obtain ⟨q1, q2, q3, q4, q5⟩ := hω
    exact ⟨q1, q2, q3, (Bridge.isW1pLocWithGrad_iff _ _ _).mpr q4, fun φ => q5 (Bridge.toWT φ)⟩

end IsotropicDrift
end

end DriftChallenge

end

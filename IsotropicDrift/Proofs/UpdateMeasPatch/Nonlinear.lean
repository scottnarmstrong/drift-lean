/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.PatchA.Cutoffs
import IsotropicDrift.Proofs.UpdateMeasPatch.Main
import IsotropicDrift.Proofs.UpdateMeasPatch.NonlinearSolution
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchSplit

/-!
# The nonlinear correction of `l.patch`(b) is a measurable random field

For random data `(c, 𝐯)` on a hole `D` let `u ∈ 1 + H¹₀(B_{1.8})` solve
`∇·(𝐜ᵗ∇u + u 1_D 𝐯) = 0` and let `(w, P, 𝓔)` be an output of the compact correction of
`(u𝐯, 0, 0)` (Section 11 of the construction).  Then `u`, `∇u` (cut off to
`B_{1.8}`) and `w`, `P`, `𝓔` have jointly measurable versions (Section 11).  The
geometry hypotheses are those of `measurable_patchOut`.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA
  IsotropicDrift.Foundations.MeasFields IsotropicDrift.Proofs.UpdateMeasGeometry PDE

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Countable ι]

/-- The relation `IsPatchOut` depends on `F` only through `1_D F`, apart from `F ∈ L^{2d}(D)`. -/
theorem isPatchOut_congr_indicator {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
    {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F F' Dv ξ : Vec d → Vec d}
    {v : Vec d → ℝ} {out : PatchOut d}
    (he : vecIndicator D.carrier F' = vecIndicator D.carrier F)
    (hF' : VecMemLp (2 * d : ℕ) D.carrier F')
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    IsPatchOut p kit n H tr D c F' v Dv ξ out := by
  rw [isPatchOut_iff] at h ⊢
  obtain ⟨hdata, dF, DdF, Dχ, Dω, hW, hw, hP, hE⟩ := h
  have hY : patchY c D F' Dv ξ DdF = patchY c D F Dv ξ DdF := by
    funext x
    unfold patchY
    rw [he]
  have hW' : PatchWitness p H D c F' dF DdF Dχ Dω := ⟨he ▸ hW.1, hW.2.1, hW.2.2.1, hW.2.2.2⟩
  refine ⟨⟨hF', hdata.2⟩, dF, DdF, Dχ, Dω, hW', hw, ?_, ?_⟩
  · rw [hY]
    exact hP
  · rw [hY]
    exact hE

/-- **Measurability of the nonlinear correction** (Section 11). -/
theorem measurable_patchOut_nonlinear (hd : 3 ≤ d)
    {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
    {H : Ω → Set (Label d)} {D : Ω → Hole d} {c : Ω → Vec d → Mat d}
    {vv : Ω → Vec d → Vec d} {u : Ω → Vec d → ℝ} {Du : Ω → Vec d → Vec d}
    {out : Ω → PatchOut d}
    (X : ∀ ω, PatchCtx κ p kit n (H ω) tr (D ω) (c ω))
    (hvL : ∀ ω, VecMemLp (2 * d : ℕ) (D ω).carrier (vv ω))
    (hsol : ∀ ω, IsDirichletSolution (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius))
      (fun x => (c ω x).transpose) (vecIndicator (D ω).carrier (fun x => u ω x • vv ω x))
      (fun _ => 0) (fun _ => 1) (fun _ => 0) (u ω) (Du ω))
    (hout : ∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (fun x => u ω x • vv ω x)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (out ω))
    -- measurable data
    (hc0 : Measurable fun ω => (D ω).rootCenter) (hR : Measurable fun ω => (D ω).rootRadius)
    (hcar : MeasurableSet {q : Ω × Vec d | q.2 ∈ (D q.1).carrier})
    (hc : MeasMatField c) (hvv : MeasVecField vv)
    -- a measurable listing of the neighbours `I`
    {Dl : ι → Ω → Hole d} {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => Dl i ω) (S ω))
    (himg : ∀ ω, (fun i => Dl i ω) '' S ω = patchI p (H ω) (D ω))
    (hlc : ∀ i, Measurable fun ω => (Dl i ω).rootCenter)
    (hlR : ∀ i, Measurable fun ω => (Dl i ω).rootRadius)
    (hgen : ∀ i, Measurable fun ω => holeGen p (H ω) (Dl i ω))
    (hgenD : Measurable fun ω => holeGen p (H ω) (D ω))
    -- joint measurability of the cutoffs, of the balls and of the obstacle
    (hχ : Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (D q.1) q.2)
    (hχl : ∀ i, Measurable fun q : Ω × Vec d => holeCutoff p (H q.1) (Dl i q.1) q.2)
    (hK : ∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈
      clearA (Dl i q.1).rootCenter (Dl i q.1).rootRadius \ obstacleSet (holeBalls p (H q.1))})
    (hBl : HasMeasListing fun ω => holeBalls p (H ω))
    -- the sweep pair `(V, U')`, its listings and the nesting of its balls
    (hUl : HasMeasListing fun ω =>
      dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩)
    (hVl : HasMeasListing fun ω =>
      dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)
    (hUV : ∀ ω, ballsSet (dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩) ⊆
      ballsSet (dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩))
    (hnest : ∀ ω, ∀ β ∈ dilatedBalls p n (H ω) ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩,
      ∃ γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩,
        0 < γ.radius ∧ eBall γ.center γ.radius ⊆ eBall β.center β.radius)
    (hUfin : ∀ ω, {γ ∈ dilatedBalls p n (H ω) ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩ |
      γ.center ∈ (D ω).carrier ∧ 0 < γ.radius}.Finite) :
    (HasMeasVersion volume (fun ω =>
        (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)).indicator (u ω)) ∧
      HasMeasVersion volume (fun ω =>
        (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)).indicator (Du ω))) ∧
    MeasField (fun ω x => (out ω).w x) ∧ MeasMatField (fun ω x => (out ω).P x) ∧
      HasMeasVersion volume (fun ω x => (out ω).E x) := by
  classical
  have hG := fun ω => (X ω).geom
  have hrpos : ∀ ω, 0 < 1.8 * (D ω).rootRadius := fun ω =>
    mul_pos (by norm_num) ((hG ω).radius_pos _ (hG ω).mem)
  have hu := hasMeasVersion_unitTrace (Ω := Ω) hd (x₀ := fun ω => (D ω).rootCenter) hc0
    (r := fun ω => 1.8 * (D ω).rootRadius) (measurable_const.mul hR) hrpos hc hvv
    (C := fun ω => (D ω).carrier) hcar (fun ω => (X ω).coeff) hvL hsol
  refine ⟨hu, ?_⟩
  -- `u 𝐯` on `D`, as a measurable field
  have hsub : ∀ ω, (D ω).carrier ⊆ eBall (D ω).rootCenter (1.8 * (D ω).rootRadius) :=
    fun ω x hx => (hG ω).ball165_subset
      (patch_closure_subset (hG ω) (subset_closure hx))
  set F : Ω → Vec d → Vec d := fun ω => vecIndicator (D ω).carrier
    (fun x => (eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)).indicator (u ω) x • vv ω x)
    with hF
  have hFe : ∀ ω, F ω = vecIndicator (D ω).carrier (fun x => u ω x • vv ω x) := by
    intro ω
    funext x
    by_cases hx : x ∈ (D ω).carrier
    · simp only [hF, vecIndicator, hx, ↓reduceIte, indicator_of_mem (hsub ω hx)]
    · simp only [hF, vecIndicator, hx, ↓reduceIte]
  have hFi : ∀ ω, vecIndicator (D ω).carrier (F ω) =
      vecIndicator (D ω).carrier (fun x => u ω x • vv ω x) := by
    intro ω
    rw [hFe ω]
    funext x
    by_cases hx : x ∈ (D ω).carrier
    · simp only [vecIndicator, hx, ↓reduceIte]
    · simp only [vecIndicator, hx, ↓reduceIte]
  have hFL : ∀ ω, VecMemLp (2 * d : ℕ) (D ω).carrier (F ω) := by
    intro ω i
    have h := ((isPatchOut_iff _ _ _ _ _ _ _ _ _ _ _ _).1 (hout ω)).1.1 i
    refine h.ae_eq ?_
    have hCm : MeasurableSet (D ω).carrier := hcar.preimage (measurable_prodMk_left (x := ω))
    filter_upwards [ae_restrict_mem hCm] with x hx
    rw [hFe ω, vecIndicator, ite_eq_left hx]
  have hout' : ∀ ω, IsPatchOut p kit n (H ω) tr (D ω) (c ω) (F ω) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (out ω) := fun ω =>
    isPatchOut_congr_indicator (hFi ω) (hFL ω) (hout ω)
  have hFm : MeasVecField F := by
    have h1 : HasMeasVersion volume F := by
      have h := (hu.1.smul hvv.hasMeasVersion).indicator (A := fun ω => (D ω).carrier) hcar
      refine h.congr fun ω => Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ (D ω).carrier
      · simp only [hF, vecIndicator, hx, ↓reduceIte, indicator_of_mem hx]
      · simp only [hF, vecIndicator, hx, ↓reduceIte, indicator_of_notMem hx]
    refine MeasVecField.of_hasMeasVersion h1 fun ω i => ?_
    have hCm : MeasurableSet (D ω).carrier := hcar.preimage (measurable_prodMk_left (x := ω))
    have h2 : MemLp ((D ω).carrier.indicator (fun x => F ω x i)) (2 * d : ℕ) volume :=
      (memLp_indicator_iff_restrict hCm).mpr (hFL ω i)
    have he : (D ω).carrier.indicator (fun x => F ω x i) = fun x => F ω x i := by
      funext x
      by_cases hx : x ∈ (D ω).carrier
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hFe ω, vecIndicator, ite_eq_right hx, Pi.zero_apply]
    rw [he] at h2
    exact h2.locallyIntegrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))
  have hz : MeasVecField (fun (_ : Ω) (_ : Vec d) => (0 : Vec d)) := fun _ => MeasField.zero
  exact measurable_patchOut hd X (fun ω => ((isPatchOut_iff _ _ _ _ _ _ _ _ _ _ _ _).1
    (hout' ω)).1) hout' hc0 hR hcar hc hFm (MeasField.zero) hz hz hS hinj himg hlc hlR hgen
    hgenD hχ hχl hK hBl hUl hVl hUV hnest hUfin

end IsotropicDrift.Proofs.UpdateMeasPatch

end

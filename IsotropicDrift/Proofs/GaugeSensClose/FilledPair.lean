/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FillFixes
public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.GaugeSens.CrossTesting
import IsotropicDrift.Proofs.GaugeSens.MinimizingPair
import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Algebra

/-!
# The filled test field of a minimizer

The paper, Section 12: for a minimizer `(∇u + ∇v, c∇u − cᵗ∇v)` of the cube
energy, `Ẑ = (𝓛 ∇(u+v), 𝓛* Z₂)` is admissible: `𝓛∇(u+v) = ∇Φ(u+v)` with
`Φ(u+v) − (u+v) ∈ H¹₀(Q)`, and `𝓛* Z₂ − q ∈ L²_{sol,0}(Q)`.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

theorem exists_h10_of_isW10pIn {Ω : Set (Vec d)} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW10pIn 2 Ω f Df) :
    ∃ z : H10Function Ω, z.toFun =ᵐ[volume.restrict Ω] f ∧
      z.grad =ᵐ[volume.restrict Ω] Df := by
  obtain ⟨u, hu, hf, hg⟩ := h
  have ha : u.toH1Function.HasSupportedSmoothApproximation := by
    unfold H1Function.HasSupportedSmoothApproximation
    rwa [W1pFunction.toW1pFunction_toH1Function]
  obtain ⟨ha⟩ := ha
  exact ⟨u.toH1Function.toH10Function ha, hf, hg⟩

/-- `𝓛*` maps square-integrable fields to square-integrable fields. -/
theorem fillLs_memLp_two (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {Ω : Set (Vec d)} (hI : FillHypI p n I Ω)
    (hfin : volume Ω ≠ ⊤) (hmeas : FillMeas L Ls I Ω) {Y : Vec d → Vec d}
    (hY : VecMemLp 2 Ω Y) : VecMemLp 2 Ω (Ls I Ω Y) ∧ VecMemLp 2 Ω (L I Ω Y) := by
  unfold FillMeas at hmeas
  have hYd : FillDomL Ω Y := fillDomL_of_two hd hfin hY
  obtain ⟨-, -, -, -, hc, -⟩ := hspec hst n I Ω hI
  have h := hc 2 (by simp) Y hYd hY
  have hr : ENNReal.ofReal (κ.C ^ (n + 1)) * vecLpNorm 2 Ω Y < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (vecLpNorm_lt_top_of_vecMemLp hY)
  exact ⟨vecMemLp_of_vecLpNorm_lt_top (hmeas Y hYd).2 (lt_of_le_of_lt (le_add_self.trans h) hr),
    vecMemLp_of_vecLpNorm_lt_top (hmeas Y hYd).1 (lt_of_le_of_lt (le_self_add.trans h) hr)⟩

/-- The filled test field of the minimizer of `(Q, c)` at the load `(p₀, q₀)`: `Ẑ = (p₀ + ∇ψ, q₀ + k)`
is admissible, with `p₀ + ∇ψ = 𝓛 ∇(u+v)` and `q₀ + k = 𝓛* (q₀ + g)`. -/
theorem exists_filled_pair (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {Q : Set (Vec d)} (hI : FillHypI p n I Q)
    (hfin : volume Q ≠ ⊤) (hmeas : FillMeas L Ls I Q) {c : Vec d → Mat d} {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix Q c A) (p₀ q₀ : Vec d) {u v : H1Function Q}
    (hpot : IsCGPotentials Q c p₀ q₀ u v) :
    ∃ (φ : H10Function Q) (g : Vec d → Vec d) (ψ : H10Function Q) (k : Vec d → Vec d),
      IsSolZero Q g ∧ IsSolZero Q k ∧
      cgEnergy Q c (fun x => p₀ + φ.grad x) (fun x => q₀ + g x) =
        (1 / 2 : ℝ) * (vec2 p₀ q₀ ⬝ᵥ (A *ᵥ vec2 p₀ q₀)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + φ.grad x = u.grad x + v.grad x ∧
        q₀ + g x = matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + ψ.grad x = L I Q (u + v).grad x) ∧
      (∀ x, q₀ + k x = Ls I Q (fun y => q₀ + g y) x) := by
  obtain ⟨φ, g, hg, hmin, hrel⟩ := hpot
  obtain ⟨-, hlow⟩ := hA.2 p₀ q₀
  obtain ⟨⟨ψ₀, k₀, hk₀, hψ₀⟩, -⟩ := hA.2 p₀ q₀
  have hen : cgEnergy Q c (fun x => p₀ + φ.grad x) (fun x => q₀ + g x) =
      (1 / 2 : ℝ) * (vec2 p₀ q₀ ⬝ᵥ (A *ᵥ vec2 p₀ q₀)) :=
    le_antisymm (hψ₀ ▸ hmin ψ₀ k₀ hk₀) (hlow ⟨φ, g, hg, rfl⟩)
  obtain ⟨hΦ, hd1, -⟩ : (∀ w : H1Function Q, IsW10pIn 2 Q (fun x => Φ I Q w x - w x)
        (fun x => L I Q w.grad x - w.grad x)) ∧
      (∀ (Y : Vec d → Vec d) (q : Vec d), VecMemLp 2 Q Y →
        (∀ ψ : H1Function Q, ∫ x in Q, vecDot (Y x - q) (ψ.grad x) = 0) →
        ∀ ψ : H1Function Q, ∫ x in Q, vecDot (Ls I Q Y x - q) (ψ.grad x) = 0) ∧ True := by
    obtain ⟨ha, -, -, -, -, -, -, hd1, -⟩ := hspec hst n I Q hI
    exact ⟨fun w => (ha w).2.2.2.1, hd1, trivial⟩
  obtain ⟨z, hz1, hz2⟩ := exists_h10_of_isW10pIn (hΦ (u + v))
  obtain ⟨ψ, hψ⟩ := Foundations.exists_h10_add φ z
  have hY2 : VecMemLp 2 Q (fun y => q₀ + g y) := fun i => by
    have h1 : MemLp (fun _ : Vec d => q₀ i) 2 (volume.restrict Q) := by
      have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin
      exact memLp_const _
    exact h1.add (hg.1 i)
  obtain ⟨hLs2, -⟩ := fillLs_memLp_two hd hspec hst hI hfin hmeas hY2
  refine ⟨φ, g, ψ, fun x => Ls I Q (fun y => q₀ + g y) x - q₀, hg, ⟨fun i => ?_, fun ψ' => ?_⟩,
    hen, hrel, ?_, fun x => by simp⟩
  · have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin
    exact (hLs2 i).sub (memLp_const (q₀ i))
  · exact hd1 _ q₀ hY2 (fun ψ'' => by simpa using hg.2 ψ'') ψ'
  · have hsum : (u + v).grad = fun x => u.grad x + v.grad x := funext fun x => by
      simp [H1Function.add_grad]
    filter_upwards [hrel, hz2] with x hx h2
    have hψx := congrFun hψ x
    have e : (u + v).grad x = u.grad x + v.grad x := by rw [hsum]
    calc p₀ + ψ.grad x = (p₀ + φ.grad x) + z.grad x := by rw [hψx]; abel
      _ = (u.grad x + v.grad x) + (L I Q (u + v).grad x - (u.grad x + v.grad x)) := by
        rw [hx.1, h2, e]
      _ = _ := by abel

/-- The filled cross identity: both minimizers are tested against the fills of the other
(Section 12 with `Ẑ^∓ = (𝓛 Z₁^∓, 𝓛* Z₂^∓)`). -/
theorem exists_filled_cross (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {x₀ : Vec d} {R : ℝ} (hR : 0 < R)
    (hI : FillHypI p n I (cube x₀ R)) (hmeas : FillMeas L Ls I (cube x₀ R))
    {ap am : Vec d → Mat d} {Ap Am : Mat2 d}
    (hap : IsCGData (cube x₀ R) ap) (ham : IsCGData (cube x₀ R) am)
    (hAp : IsCoarseGrainedMatrix (cube x₀ R) ap Ap)
    (hAm : IsCoarseGrainedMatrix (cube x₀ R) am Am) (p₀ q₀ : Vec d) :
    let Q := cube x₀ R
    ∃ (up vp um vm : H1Function Q) (φp φm ψp ψm : H10Function Q) (gp gm kp km : Vec d → Vec d),
      IsCGPotentials Q ap p₀ q₀ up vp ∧ IsCGPotentials Q am p₀ q₀ um vm ∧
      IsSolZero Q gp ∧ IsSolZero Q gm ∧ IsSolZero Q kp ∧ IsSolZero Q km ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + φp.grad x = up.grad x + vp.grad x ∧
        q₀ + gp x = matVecMul (ap x) (up.grad x) - matVecMul (ap x).transpose (vp.grad x)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + φm.grad x = um.grad x + vm.grad x ∧
        q₀ + gm x = matVecMul (am x) (um.grad x) - matVecMul (am x).transpose (vm.grad x)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + ψp.grad x = L I Q (up + vp).grad x) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + ψm.grad x = L I Q (um + vm).grad x) ∧
      (∀ x, q₀ + kp x = Ls I Q (fun y => q₀ + gp y) x) ∧
      (∀ x, q₀ + km x = Ls I Q (fun y => q₀ + gm y) x) ∧
      vec2 p₀ q₀ ⬝ᵥ ((Ap - Am) *ᵥ vec2 p₀ q₀) =
        ⨍ x in Q,
          (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
              vec2 (p₀ + ψm.grad x) (q₀ + km x) -
            (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
              vec2 (p₀ + ψp.grad x) (q₀ + kp x) := by
  intro Q
  have hfin : volume Q ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hR).ne
  obtain ⟨up, vp, um, vm, hp, hm, -⟩ := exists_potential_cross_difference hR hap ham hAp hAm p₀ q₀
  obtain ⟨φp, gp, ψp, kp, hgp, hkp, hEp, hrp, hfp, hkp'⟩ :=
    exists_filled_pair hd hspec hst hI hfin hmeas hAp p₀ q₀ hp
  obtain ⟨φm, gm, ψm, km, hgm, hkm, hEm, hrm, hfm, hkm'⟩ :=
    exists_filled_pair hd hspec hst hI hfin hmeas hAm p₀ q₀ hm
  refine ⟨up, vp, um, vm, φp, φm, ψp, ψm, gp, gm, kp, km, hp, hm, hgp, hgm, hkp, hkm, hrp, hrm,
    hfp, hfm, hkp', hkm', ?_⟩
  exact Foundations.GaugeSens.coarse_grained_cross_test_sub hap ham hAp hAm p₀ q₀ φp φm ψp ψm
    hgp hgm hkp hkm hEp hEm

end IsotropicDrift.Construction

end

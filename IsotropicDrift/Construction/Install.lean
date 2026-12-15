/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Merge
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import PDEFoundation.Sobolev.W1p.Local
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Construction.MergeFun
public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.KitSpec
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import IsotropicDrift.Frozen.Defs.Cube

/-!
# Installation (Section 13, Definition `d.install`) and the unit-trace problem
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Representative-level `W^{1,p}_loc(U)` with weak gradient `Du`. -/
def IsW1pLocOnWithGrad (U : Set (PDE.Vec d)) (p : ℝ≥0∞) (u : PDE.Vec d → ℝ)
    (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  PDE.W1pLoc U p u ∧ PDE.HasWeakGradientOn U u Du ∧
    ∀ K : Set (PDE.Vec d), IsCompact K → K ⊆ U → ∀ i : Fin d,
      MemLp (fun x => Du x i) p (volume.restrict K)

/-- The `ℝ^d`-valued part of the data of the unit-trace problem for one group: a candidate
solution `u`, its weak gradient `du` and the weak gradient `dζ` of the cutoff `ζ_γ`. These are the
`∃`-witnesses of `d.install`; they are pinned (a.e.) by `l.unit`. -/
structure InstallWitness (d : ℕ) where
  u : PDE.Vec d → ℝ
  du : PDE.Vec d → PDE.Vec d
  dzeta : PDE.Vec d → PDE.Vec d

namespace RepairCtx

variable (c : RepairCtx d)

/-- The profile `𝒫_γ(x) = H₀^N Σ_i (r_core,i / |x - y_i|)^{d-2} +
r^{-2.05τ} Σ_{α∈γ} min{1, 4 r̂_α / |x - x_α|}^{d-2}`, `H₀ = 2 C_shell`, `r = r_n` (Section 13). -/
noncomputable def profile (n : ℕ) (γ : GroupBall d) (x : PDE.Vec d) : ℝ :=
  (2 * c.p.K.cShell) ^ (groupCores γ).ncard *
      ∑ᶠ co ∈ groupCores γ, (co.radius / PDE.vecEuclideanNorm (x - co.center)) ^ (d - 2) +
    c.p.S.r n ^ (-(2.05 * c.p.K.tau c.p.α)) *
      ∑ᶠ α ∈ γ.ancestry, (min 1 (4 * (cRad d * α.radius) / PDE.vecEuclideanNorm (x - α.center))) ^ (d - 2)

/-- `u ∈ 1 + H¹₀(W_γ)` solves `∇·((a'_t)ᵗ ∇u + u θ_γ e'_t) = 0` in `W_γ` (Section 13, `e.unit`), with
gradient `du`. The equation is tested against smooth compactly supported functions in `W_γ`, and the
flux must be integrable against them. -/
noncomputable def IsUnitSolution (n : ℕ) (γ : GroupBall d) (u : PDE.Vec d → ℝ)
    (du : PDE.Vec d → PDE.Vec d) : Prop :=
  (∃ v : PDE.H10Function (repairBall γ), (∀ x ∈ repairBall γ, u x = 1 + v x) ∧
      ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = v.grad x) ∧
    ∀ φ : PDE.WeakTestFunction (repairBall γ),
      IntegrableOn (fun x => PDE.vecDot
        (PDE.matVecMul (c.aNew n x).transpose (du x) + (u x * c.theta n γ x) • c.eNew n x)
        (fun i => φ.partialDeriv i x)) (repairBall γ) ∧
      ∫ x in repairBall γ, PDE.vecDot
        (PDE.matVecMul (c.aNew n x).transpose (du x) + (u x * c.theta n γ x) • c.eNew n x)
        (fun i => φ.partialDeriv i x) = 0

/-- The cutoff `ζ_γ = min{1, (1.47 R_rep - dist_n(·, x_γ))_+ / (.21 R_rep)}` (Section 13). -/
noncomputable def zeta (n : ℕ) (γ : GroupBall d) (x : PDE.Vec d) : ℝ :=
  min 1 (max (1.47 * γ.radius - distN c.p (c.st n).labels x γ.center) 0 /
    (0.21 * γ.radius))

/-- `w` is a witness of `d.install` for `γ`: `w.u` solves the unit-trace problem and is the
continuous `W^{1,2d}_loc(W_γ)` representative (Section 13), and `w.dzeta` is the bounded
weak gradient of the Lipschitz cutoff `ζ_γ` (Section 13). -/
def IsWitness (n : ℕ) (γ : GroupBall d) (w : InstallWitness d) : Prop :=
  c.IsUnitSolution n γ w.u w.du ∧ ContinuousOn w.u (repairBall γ) ∧
    IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) w.u w.du ∧
    VecMemLp ⊤ Set.univ w.dzeta ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) w.dzeta

open scoped Classical in
/-- `g_γ = 1 + ζ_γ (u_γ - 1)` in `W_γ`, and `g_γ = 1` outside (Section 13). -/
noncomputable def gGroup (n : ℕ) (γ : GroupBall d) (w : InstallWitness d) (x : PDE.Vec d) : ℝ :=
  if x ∈ repairBall γ then 1 + c.zeta n γ x * (w.u x - 1) else 1

/-- The current `𝐉_γ = (a'_t)ᵗ ∇u_γ + u_γ θ_γ e'_t` (Section 13). -/
noncomputable def current (n : ℕ) (γ : GroupBall d) (w : InstallWitness d) :
    PDE.Vec d → PDE.Vec d :=
  fun x => PDE.matVecMul (c.aNew n x).transpose (w.du x) + (w.u x * c.theta n γ x) • c.eNew n x

/-- The hierarchy `ℋ_t = ℋ_n ∪ {new labels}` of stage `t = n + 1`. -/
def nextLabels (n : ℕ) : Set (Label d) := (c.st n).labels ∪ c.newLabels n

/-- The skew primitive `𝐏_γ = Θ` of Proposition `p.sweep` (inward case) for the increasing pair
`𝒱^new_t = 𝒲_6 ⊆ 𝒰_t = 𝒲_7` at stage `n` on `ℋ_t`, `J = 𝐉_γ`, `B = B_{1.50 R_rep}(x_γ)` and
`B' = B_{1.8 R_rep}(x_γ)` (Section 13): the kit operator applied to the current, with the canonical
active union from Section 8, using the Borel selection of Section 13. -/
noncomputable def pGroup (kit : Kit d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d) :
    PDE.Vec d → PDE.Mat d :=
  kit.sweepTheta n (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
    (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
    (SweepDomain.inward (1.8 * γ.radius))
    (activeUnion (dilatedBalls c.p n (c.nextLabels n) ⟨6, by decide⟩)
      (dilatedBalls c.p n (c.nextLabels n) ⟨7, by decide⟩) γ.center (1.50 * γ.radius)
      (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w)
open scoped Classical in
/-- `h^add_γ = ζ_γ 𝐏_γ`, extended by zero outside `B = B_{1.50 R_rep}(x_γ)` (Section 13). -/
noncomputable def haddGroup (kit : Kit d) (n : ℕ)
    (γ : GroupBall d) (w : InstallWitness d) (x : PDE.Vec d) : PDE.Mat d :=
  if x ∈ eBall γ.center (1.50 * γ.radius) then c.zeta n γ x • c.pGroup kit n γ w x else 0

open scoped Classical in
/-- The cutoff residual `𝐫_γ = [(u_γ - 1)(a'_t)ᵗ - 𝐏_γᵗ] ∇ζ_γ` (`e.prop.cutoff`), set to
zero outside `B` (Section 13). -/
noncomputable def rGroup (kit : Kit d) (n : ℕ)
    (γ : GroupBall d) (w : InstallWitness d) (x : PDE.Vec d) : PDE.Vec d :=
  if x ∈ eBall γ.center (1.50 * γ.radius) then
    (w.u x - 1) • PDE.matVecMul (c.aNew n x).transpose (w.dzeta x) -
      PDE.matVecMul (c.pGroup kit n γ w x).transpose (w.dzeta x)
  else 0

/-- `g_all = ∏_γ g_γ` over the groups admitted at `t` (Section 13). -/
noncomputable def gAll (n : ℕ) (w : GroupBall d → InstallWitness d) (x : PDE.Vec d) : ℝ :=
  ∏ᶠ γ ∈ c.admitted n, c.gGroup n γ (w γ) x

/-- `h^add_all = Σ_γ h^add_γ` (Section 13). -/
noncomputable def hAddAll (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (x : PDE.Vec d) : PDE.Mat d :=
  ∑ᶠ γ ∈ c.admitted n, c.haddGroup kit n γ (w γ) x

/-- `Σ_γ 𝐫_γ`. -/
noncomputable def rAll (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (x : PDE.Vec d) : PDE.Vec d :=
  ∑ᶠ γ ∈ c.admitted n, c.rGroup kit n γ (w γ) x

/-- Installation (Definition `d.install`): the pair `(ρ_t, h_t)` is `(g_all ρ'_t, g_all h'_t +
h^add_all)` a.e. for witnesses of the unit-trace problems of the admitted groups (Section 13). At outputs `t ≤ 8` there are no groups, so the pair agrees a.e. with the updated pair.
`FieldPair.IsRepresentative` specifies continuous representatives and their weak gradients. -/
def InstallRel (kit : Kit d) (n : ℕ) (next : FieldPair d) :
    Prop :=
  next.IsRepresentative ∧
  ∃ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) ∧
    next.rho =ᵐ[volume] (fun x => c.gAll n w x * (c.upd n).rho x) ∧
    next.h =ᵐ[volume] (fun x => c.gAll n w x • (c.upd n).h x + c.hAddAll kit n w x)

end RepairCtx

end IsotropicDrift.Construction

end

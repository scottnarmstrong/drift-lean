/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage3.FluxSum
public import IsotropicDrift.Proofs.UpdateStage3.CellFlat
public import IsotropicDrift.Proofs.UpdateStage3.MaskedCell
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import PDEFoundation.Sobolev.H1.Smooth

/-!
# Stage 3: the flux part of the cell sum on the cells of `𝒮'` (Section 11)

Cells of `𝒮'` are masked (`2W ⊆ 𝒫_n^-`: `𝐪 = 𝐪̂ = σp`, `κ = 0`) or clean (`e.upd.H`, flattened by
`stage3_cell_flat` against `(ṽ - c)∇π_W`, `ṽ` constant on the balls `B_β(3.20)`).
`stage3_flux_cells` is `stage3_flux_sum` with these two kinds of data.
-/

public section

open MeasureTheory Set PDE
open scoped Classical
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **The flux part of the cell sum on masked and clean cells.** -/
theorem stage3_flux_cells {ι : Type*} (s : Finset ι) {κ : KitConstants d} {p : ConstructionParams d}
    {N : ℕ} {H0 : Set (Label d)} {kit : Kit d} (hH0 : IsAdmissibleHierarchy p.S N H0)
    (hsupp : ∀ β ∈ H0, tsupport (sampCutoff H0 (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep) {H : ℝ} (hH : 0 < H) {U : Set (Vec d)}
    (vt : H10Function U) (xW : ι → Vec d)
    (hW'U : ∀ k ∈ s, cube (xW k) (7 / 4 * H) ⊆ U) (hcubeU : ∀ k ∈ s, cube (xW k) (2 * H) ⊆ U)
    (hconst : ∀ γ ∈ H0, ∃ c' : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → vt.toFun x = c')
    (φ : ι → Vec d → ℝ) (hφ : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hφc : ∀ k ∈ s, HasCompactSupport (φ k))
    (hφs : ∀ k ∈ s, tsupport (φ k) ⊆ cube (xW k) (7 / 4 * H)) {C1 C2 : ℝ}
    (hB1 : ∀ k ∈ s, ∀ x i, |fderiv ℝ (φ k) x (basisVec i)| ≤ C1 / H)
    (hB2 : ∀ k ∈ s, ∀ x i j,
      |fderiv ℝ (fun z => fderiv ℝ (φ k) z (basisVec i)) x (basisVec j)| ≤ C2 / H ^ 2)
    (q : ι → Vec d → Vec d) (pp : ι → Vec d) {σ κ' : ℝ} (hκ' : 0 ≤ κ') (Pm : Set (Vec d))
    -- masked cells
    (hmask : ∀ k ∈ s, cube (xW k) (2 * H) ⊆ Pm → ∀ x, q k x = σ • pp k)
    -- clean cells (`e.upd.H`, flux part)
    (hq2 : ∀ k ∈ s, VecMemLp 2 (cube (xW k) (2 * H)) (q k))
    (hq : ∀ k ∈ s, ∀ ψ : H10Function (cube (xW k) (2 * H)),
      ∫ x in cube (xW k) (2 * H), vecDot (q k x) (ψ.grad x) = 0)
    (hH2 : ∀ k ∈ s, ¬ cube (xW k) (2 * H) ⊆ Pm →
      ∀ t : Fin d → H10Function (cube (xW k) (7 / 4 * H)),
      |∫ x in cube (xW k) (7 / 4 * H), vecDot (constitutiveQhat kit H0 (cube (xW k) (2 * H)) (q k)
          (fun _ => 0) x - σ • pp k) (fun i => (t i).toFun x) /
          volume.real (cube (xW k) (7 / 4 * H))| ≤
        κ' * H * vecEuclideanNorm (pp k) *
          Real.sqrt (⨍ x in cube (xW k) (7 / 4 * H), ∑ i, vecNormSq ((t i).grad x)))
    {m : ℕ} (hm : ∀ y, (s.filter fun k => y ∈ cube (xW k) (7 / 4 * H)).card ≤ m) :
    |∑ k ∈ s, ∫ x in cube (xW k) (2 * H), φ k x * vecDot (q k x - σ • pp k) (vt.grad x)| ≤
      κ' * stage3FluxConst d C1 C2 *
        Real.sqrt (∑ k ∈ s, vecEuclideanNorm (pp k) ^ 2 * volume.real (cube (xW k) (7 / 4 * H))) *
        Real.sqrt (m * ∫ x in U, vecNormSq (vt.grad x)) := by
  classical
  have hQo : ∀ k, IsOpen (cube (xW k) (2 * H)) := fun k =>
    IsotropicDrift.Foundations.PoincareForms.isOpen_cube _ _
  have hQc : ∀ k, IsOpenBoundedConvexDomain (cube (xW k) (2 * H)) := fun k =>
    IsotropicDrift.Foundations.PoincareForms.isOpenBoundedConvexDomain_cube _ _
  let ut : ∀ k, H1Function (cube (xW k) (2 * H)) := fun k =>
    if h : k ∈ s then vt.toH1Function.restrict (hQo k) (hcubeU k h)
    else H1Function.ofContDiffOnIsOpenBoundedConvexDomain (hQc k) (f := fun _ => (0 : ℝ))
      contDiff_const
  have hutg : ∀ k ∈ s, ∀ x, (ut k).grad x = vt.grad x := by
    intro k hk x
    simp only [ut, hk, ↓reduceDIte]
    rfl
  have hutc : ∀ k ∈ s, ∀ γ ∈ H0, ∃ c' : ℝ, ∀ᵐ x ∂volume,
      x ∈ eBall γ.center (3.20 * (cRad d * γ.radius)) → (ut k).toFun x = c' := by
    intro k hk γ hγ
    obtain ⟨c', hc'⟩ := hconst γ hγ
    refine ⟨c', hc'.mono fun x hx hxb => ?_⟩
    have : (ut k).toFun x = vt.toFun x := by
      simp only [ut, hk, ↓reduceDIte]
      rfl
    rw [this]; exact hx hxb
  let qh : ι → Vec d → Vec d := fun k =>
    if cube (xW k) (2 * H) ⊆ Pm then q k
    else constitutiveQhat kit H0 (cube (xW k) (2 * H)) (q k) (fun _ => 0)
  have hqh2 : ∀ k ∈ s, VecMemLp 2 (cube (xW k) (2 * H)) (qh k) := by
    intro k hk
    by_cases hm : cube (xW k) (2 * H) ⊆ Pm
    · simp only [qh, hm, ↓reduceIte]; exact hq2 k hk
    · simp only [qh, hm, ↓reduceIte]
      have hfin2 : IsFiniteMeasure (volume.restrict (cube (xW k) (2 * H))) :=
        (hQc k).isFiniteMeasure_volumeOn
      have heq : ∀ ψ : H10Function (cube (xW k) (2 * H)),
          ∫ x in cube (xW k) (2 * H), vecDot (q k x) (ψ.grad x) =
            ∫ x in cube (xW k) (2 * H), (0 : ℝ) * ψ.toFun x := fun ψ => by
        rw [hq k hk ψ]; simp
      exact (IsotropicDrift.Foundations.ConstitutiveCore.constitutiveQhat_weak_and_local_pairing
        hH0 (hQo k) (hQc k).isBoundedDomain.isBounded hsupp hflat (hq2 k hk) (f := fun _ => 0)
        MemLp.zero heq).1
  refine stage3_flux_sum s hH vt xW hW'U ut hutg φ hφ hφc hφs hB1 hB2 q qh pp hκ' hq2 hqh2 hq
    ?_ ?_ hm
  · intro k hk
    by_cases hm : cube (xW k) (2 * H) ⊆ Pm
    · simp only [qh, hm, ↓reduceIte, sub_self, stage3_vecDot_zero_left]
      simp
    · simp only [qh, hm, ↓reduceIte]
      exact stage3_cell_flat hH0 hsupp hflat (ut k) _ (hφ k hk) (hφc k hk) (hutc k hk) (hq2 k hk)
        (fun ψ => by rw [hq k hk ψ]; simp)
  · intro k hk t
    by_cases hm : cube (xW k) (2 * H) ⊆ Pm
    · have h0 : ∀ x, q k x - σ • pp k = 0 := fun x => by rw [hmask k hk hm x, sub_self]
      simp only [qh, hm, ↓reduceIte, h0, stage3_vecDot_zero_left, zero_div, integral_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hκ' hH.le) (vecEuclideanNorm_nonneg _))
        (Real.sqrt_nonneg _)
    · simp only [qh, hm, ↓reduceIte]
      exact hH2 k hk hm t

end IsotropicDrift.UpdateStage3

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.Group
import IsotropicDrift.Proofs.UpdateSteps.Sobolev
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# The residual identity on one repair ball (Section 13, Proposition `p.install`(i))

For an admitted group `γ` and the installed pair with `ρ = g_γ ρ'`, `h = g_γ h' + h^add_γ` a.e. on
`W_γ`, the residual of the installed pair is `(g_γ - ζ_γ u_γ θ_γ) e'_t + 𝐫_γ` a.e. on `W_γ`.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

private theorem isClosed_closedEBall' (x : Vec d) (r : ℝ) : IsClosed (closedEBall x r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The identity of `l.gauge`(ii) on an open subset `O` of the repair ball, with the correction
`h^add_γ` equal to `s` on `O`. -/
theorem RepairCtx.residual_on_open (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    {γ : GroupBall d} {w : InstallWitness d} (hw : c.IsWitness n γ w)
    (hUpd : (c.upd n).IsRepresentative) {next : FieldPair d} (hnext : next.IsRepresentative)
    (hρ : next.rho =ᵐ[volume.restrict (repairBall γ)]
      fun x => c.gGroup n γ w x * (c.upd n).rho x)
    (hh : ∀ i j, (fun x => next.h x i j) =ᵐ[volume.restrict (repairBall γ)]
      fun x => c.gGroup n γ w x * (c.upd n).h x i j + c.haddGroup kit n γ w x i j)
    {O : Set (Vec d)} (hO : IsOpen O) (hOV : O ⊆ repairBall γ) {s : Vec d → Mat d}
    {Ds : Fin d → Fin d → Vec d → Vec d} (hs : ∀ i j, LocSob O (fun x => s x i j) (Ds i j))
    (hsh : ∀ x ∈ O, c.haddGroup kit n γ w x = s x) :
    ∀ᵐ x ∂(volume.restrict O), ∀ j,
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x j =
        c.gGroup n γ w x * c.eNew n x j +
          ∑ i, c.aNew n x i j * gGroupGrad c n γ w x i - ∑ i, Ds i j x i := by
  have hV : IsOpen (repairBall γ) := isOpen_eBall _ _
  obtain ⟨hρ'W, hh'W⟩ := hUpd.isW1pLocWithGrad
  obtain ⟨hnρW, hnhW⟩ := hnext.isW1pLocWithGrad
  have hg := (c.locSob_gGroup hd n hw).mono hO hOV
  have hres := gaugedDrift_gauge_change (a := c.ω.a) (b := c.ω.b (c.p.S.m (n + 1))) hd hO
    (LocSob.of_univ hO hρ'W) (fun i j => LocSob.of_univ hO (hh'W i j)) hg hs
    (LocSob.of_univ hO hnρW) (fun i j => LocSob.of_univ hO (hnhW i j))
    (ae_mono (Measure.restrict_mono_set _ hOV) hρ)
    (fun i j => by
      have h1 := ae_mono (Measure.restrict_mono_set _ hOV) (hh i j)
      filter_upwards [h1, ae_restrict_mem hO.measurableSet] with x hx hxO
      rw [hx, hsh x hxO])
  filter_upwards [hres] with x hx j
  rw [hx j]
  rfl

/-- **The residual identity on a repair ball** (Section 13). -/
theorem RepairCtx.residual_on_group (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    {γ : GroupBall d} (hr : 0 < γ.radius) {w : InstallWitness d} (hw : c.IsWitness n γ w)
    (hsupp : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hUpd : (c.upd n).IsRepresentative) {next : FieldPair d} (hnext : next.IsRepresentative)
    (hρ : next.rho =ᵐ[volume.restrict (repairBall γ)]
      fun x => c.gGroup n γ w x * (c.upd n).rho x)
    (hh : ∀ i j, (fun x => next.h x i j) =ᵐ[volume.restrict (repairBall γ)]
      fun x => c.gGroup n γ w x * (c.upd n).h x i j + c.haddGroup kit n γ w x i j)
    (hP : ∃ DP, IsW1pMat (2 * d : ℕ) (eBall γ.center (1.50 * γ.radius)) (c.pGroup kit n γ w) DP ∧
      ∀ᵐ x ∂(volume.restrict (eBall γ.center (1.50 * γ.radius))),
        colDiv DP x = c.current n γ w x) :
    ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x =
        (c.gGroup n γ w x - c.zeta n γ x * w.u x * c.theta n γ x) • c.eNew n x +
          c.rGroup kit n γ w x := by
  obtain ⟨DP, hPW, hdiv⟩ := hP
  let B := eBall γ.center (1.50 * γ.radius)
  let C := closedEBall γ.center (1.49 * γ.radius)
  have hB : IsOpen B := isOpen_eBall _ _
  have hBV : B ⊆ repairBall γ := by
    intro x hx
    change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius at hx
    change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
    linarith only [hx, hr]
  have hW : IsOpen (repairBall γ \ C) := (isOpen_eBall _ _).sdiff (isClosed_closedEBall' _ _)
  have hcover : repairBall γ ⊆ B ∪ (repairBall γ \ C) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · refine Or.inr ⟨hx, fun hxC => hxB ?_⟩
      change vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius at hxC
      change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius
      linarith only [hxC, hr]
  have hζ0 : ∀ x ∈ repairBall γ \ C, c.zeta n γ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hsupp ht))
  -- the ball `B`
  have hBcase := c.residual_on_open hd kit n hw hUpd hnext hρ hh hB hBV
    (s := fun x => c.zeta n γ x • c.pGroup kit n γ w x)
    (Ds := fun i j x k => c.zeta n γ x * DP i j x k + c.pGroup kit n γ w x i j * w.dzeta x k)
    (fun i j => c.locSob_zeta_mul hd n hw hB hPW i j)
    (fun x hx => by
      simp only [RepairCtx.haddGroup, ite_eq_left (show x ∈ eBall γ.center (1.50 * γ.radius) from hx)])
  -- the outer annulus `W ∖ B̄_{1.49R}`
  have hWcase := c.residual_on_open hd kit n hw hUpd hnext hρ hh hW Set.sdiff_subset
    (s := fun _ => 0) (Ds := fun _ _ _ => 0)
    (fun i j => LocSob.const hd hW 0)
    (fun x hx => by
      simp only [RepairCtx.haddGroup, hζ0 x hx, zero_smul, ite_self])
  have hz0 : w.dzeta =ᵐ[volume.restrict (repairBall γ \ C)] 0 := by
    have hz := c.locSob_zeta n γ hW hw.2.2.2.1 hw.2.2.2.2
    have h0 : LocSob (repairBall γ \ C) (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) :=
      LocSob.const hd hW 0
    exact LocSob.grad_ae_eq hd hW hz h0 (ae_restrict_of_forall_mem hW.measurableSet hζ0)
  have hmain : ∀ᵐ x ∂(volume.restrict (B ∪ (repairBall γ \ C))), 
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x =
        (c.gGroup n γ w x - c.zeta n γ x * w.u x * c.theta n γ x) • c.eNew n x +
          c.rGroup kit n γ w x := by
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hBcase, hdiv, ae_restrict_mem hB.measurableSet] with x hx hc hxB
      funext j
      rw [hx j]
      have hc' : ∑ i, DP i j x i = c.current n γ w x j := congrFun hc j
      simp only [RepairCtx.current, Pi.add_apply, matVecMul_apply, Matrix.transpose_apply,
        Pi.smul_apply, smul_eq_mul] at hc'
      have hr' : c.rGroup kit n γ w x j =
          (w.u x - 1) * ∑ i, c.aNew n x i j * w.dzeta x i -
            ∑ i, c.pGroup kit n γ w x i j * w.dzeta x i := by
        simp only [RepairCtx.rGroup, ite_eq_left (show x ∈ eBall γ.center (1.50 * γ.radius) from hxB),
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matVecMul_apply, Matrix.transpose_apply]
      have e1 : ∑ i, c.aNew n x i j * gGroupGrad c n γ w x i =
          c.zeta n γ x * ∑ i, c.aNew n x i j * w.du x i +
            (w.u x - 1) * ∑ i, c.aNew n x i j * w.dzeta x i := by
        simp only [gGroupGrad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, (c.zeta n γ x * DP i j x i + c.pGroup kit n γ w x i j * w.dzeta x i) =
          c.zeta n γ x * ∑ i, DP i j x i + ∑ i, c.pGroup kit n γ w x i j * w.dzeta x i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hr', e1, e2]
      linear_combination (-(c.zeta n γ x)) * hc'
    · filter_upwards [hWcase, hz0, ae_restrict_mem hW.measurableSet] with x hx hz hxW
      funext j
      rw [hx j]
      have hz' : w.dzeta x = 0 := hz
      have hζ := hζ0 x hxW
      have hr' : c.rGroup kit n γ w x j = 0 := by
        unfold RepairCtx.rGroup
        split_ifs
        · simp only [hz', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matVecMul_apply,
            Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self]
        · rfl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr', hζ, gGroupGrad, hz', Pi.zero_apply,
        mul_zero, add_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  exact ae_mono (Measure.restrict_mono_set _ hcover) hmain

end IsotropicDrift.Construction

end

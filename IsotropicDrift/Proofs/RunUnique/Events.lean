/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RunUnique.AEEq
import IsotropicDrift.Proofs.RunUnique.Mask

/-!
# The good events at one realization depend on a.e. classes of the weak gradients

`𝒢_j(z)`, `j ≤ n`, at the realization `ω` reads the reference scalars and states through
stage `n` and the updated pairs and substep residuals before step `n`, all at `ω`
(Section 6, Section 11). Null changes of weak gradients and residuals do not change it.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem isCellMass_congr (p : ConstructionParams d) (kit : Kit d) {n ν : ℕ}
    {Pm : Set (PDE.Vec d)} {s t : State d} (hst : s.AEEq t) (ω : Realization d)
    {f g : PDE.Vec d → PDE.Vec d} (hf : f =ᵐ[volume] g) (xW Y : PDE.Vec d) :
    IsCellMass p kit n ν Pm s ω f xW Y ↔ IsCellMass p kit n ν Pm t ω g xW Y := by
  have hnorm (B : Set (PDE.Vec d)) :
      vecAvgLpNorm (2 * d : ℕ) B f = vecAvgLpNorm (2 * d : ℕ) B g := by
    unfold vecAvgLpNorm avgLpNorm
    exact eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae
      (hf.mono fun x hx => congrArg PDE.vecEuclideanNorm hx)) _)
  have hint (w : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) :
      (∫ x, w x * PDE.vecDot (Du x) (f x)) = ∫ x, w x * PDE.vecDot (Du x) (g x) :=
    integral_congr_ae (hf.mono fun x hx => by
      change w x * PDE.vecDot (Du x) (f x) = w x * PDE.vecDot (Du x) (g x)
      rw [hx])
  have hsol (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) :
      IsCellSolution p kit n s ω xW j u Du ↔ IsCellSolution p kit n t ω xW j u Du := by
    simp only [IsCellSolution, hst.coeff_eq, hst.labels]
  simp only [IsCellMass, hnorm, hint, hsol]

/-- The substep test reads the state through the coefficient and the labels, and the
residual up to null sets (Section 11). -/
theorem substepTest_congr (p : ConstructionParams d) (kit : Kit d) {n ν : ℕ}
    {Pm : Set (PDE.Vec d)} {s t : State d} (hst : s.AEEq t) (ω : Realization d)
    {f g : PDE.Vec d → PDE.Vec d} (hf : f =ᵐ[volume] g) (z : Fin d → ℤ) :
    substepTest p kit n ν Pm s ω f z ↔ substepTest p kit n ν Pm t ω g z := by
  simp only [substepTest, isCellMass_congr p kit hst ω hf]

private theorem failure_congr (p : ConstructionParams d) {r r' : Run d} {j : ℕ}
    {ω : Realization d} {G G' : (Fin d → ℤ) → Realization d → Prop}
    (hG : ∀ w, G w ω ↔ G' w ω) (hs : (r.state j ω).AEEq (r'.state j ω)) (w : Fin d → ℤ) :
    failure p r j G w ω ↔ failure p r' j G' w ω := by
  simp only [failure, hG, hs.fields.rho]

private theorem contrTest_congr (p : ConstructionParams d) {r r' : Run d} {n : ℕ}
    {ω : Realization d} {G G' : (Fin d → ℤ) → Realization d → Prop}
    (hG : ∀ w, G w ω ↔ G' w ω) (hσ : r.sigma n = r'.sigma n)
    (hσ' : r.sigma (n + 1) = r'.sigma (n + 1))
    (hs : (r.state n ω).AEEq (r'.state n ω)) (z : Fin d → ℤ) :
    contrTest p r n G z ω ↔ contrTest p r' n G' z ω := by
  simp only [contrTest, IsStopped, failure_congr p hG hs, hs.cubeCoeff_eq, hσ, hσ']

/-- The good events through stage `n` at `ω` are determined by the prefix of the run at `ω`,
up to null sets of weak gradients and residuals (Section 6). -/
theorem good_congr_ae (p : ConstructionParams d) (kit : Kit d) {r r' : Run d} {n : ℕ}
    (ω : Realization d)
    (hσ : ∀ j ≤ n, r.sigma j = r'.sigma j)
    (hs : ∀ j ≤ n, (r.state j ω).AEEq (r'.state j ω))
    (hu : ∀ j < n, (r.upd j ω).AEEq (r'.upd j ω))
    (hf : ∀ j < n, ∀ ν < nSub d, r.subResid j ω ν =ᵐ[volume] r'.subResid j ω ν) :
    ∀ j ≤ n, ∀ z, good p kit r j z ω ↔ good p kit r' j z ω := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj z
    cases j with
    | zero =>
      rw [good_zero, good_zero]
      simp only [stageZeroGood, hσ 0 hj]
    | succ k =>
      have hk : k ≤ n := by omega
      have hkn : k < n := by omega
      have hG : ∀ i ≤ k, ∀ w, good p kit r i w ω ↔ good p kit r' i w ω :=
        fun i hi => ih i (by omega) (by omega)
      rw [good_succ, good_succ]
      have hC : contrTest p r k (good p kit r k) z ω ↔
          contrTest p r' k (good p kit r' k) z ω :=
        contrTest_congr p (hG k le_rfl) (hσ k hk) (hσ (k + 1) hj) (hs k hk) z
      have hsub : ∀ ν < nSub d,
          (substepAt p kit r k ν (fun i _ => good p kit r i) z ω ↔
            substepAt p kit r' k ν (fun i _ => good p kit r' i) z ω) := by
        intro ν hν
        have hctx : (RepairCtx.ofRun p
            (fun i w x => if _h : i ≤ k then good p kit r i w x else False) r ω).PrefixAEEq k
            (RepairCtx.ofRun p
              (fun i w x => if _h : i ≤ k then good p kit r' i w x else False) r' ω) := by
          refine ⟨rfl, rfl, fun i hi => hs i (by omega), fun i hi => ?_,
            fun i hi => hu i (by omega)⟩
          funext w
          simp only [RepairCtx.ofRun, dite_eq_left hi]
          exact propext (hG i hi w)
        unfold substepAt
        rw [hctx.mask_eq]
        exact substepTest_congr p kit (hs k hk) ω (hf k hkn ν hν) z
      have hcap : capEvent p r (k + 1) (fun i _ => good p kit r i) z ω ↔
          capEvent p r' (k + 1) (fun i _ => good p kit r' i) z ω := by
        refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ => ?_
        simp only [failure_congr p (hG i (by omega)) (hs i (by omega))]
      refine and_congr ?_ (and_congr Iff.rfl hcap)
      exact and_congr hC (forall_congr' fun ν => forall_congr' fun hν => hsub ν hν)

/-- The update relation reads the state through values, labels and pending family, and
through a.e. conditions on its residual (Section 11). -/
theorem UpdateRel.congr_state {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (PDE.Vec d)} {s t : State d} {ω : Realization d} {upd : FieldPair d}
    {f : ℕ → PDE.Vec d → PDE.Vec d} (hst : s.AEEq t)
    (h : UpdateRel p kit n σ Pm s ω upd f) : UpdateRel p kit n σ Pm t ω upd f := by
  have hres := hst.residual ω (p.S.m n)
  obtain ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ := s
  obtain ⟨⟨ρ', Dρ', H', DH'⟩, L', Q'⟩ := t
  obtain ⟨⟨hρ, hH, -, -⟩, hL, hQ⟩ := hst
  change ρ = ρ' at hρ
  change H = H' at hH
  change L = L' at hL
  change Q = Q' at hQ
  subst ρ' H' L' Q'
  have hsel : IsSelectedHole p n Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      IsSelectedHole p n Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    funext D
    refine propext (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
    refine eventually_congr ((ae_restrict_of_ae hres).mono fun x hx => ?_)
    rw [hx]
  have hpass : IsPassingHole p n Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      IsPassingHole p n Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    funext D
    unfold IsPassingHole
    rw [hsel]
  have hholes : selectedHoles p n Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      selectedHoles p n Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    unfold selectedHoles
    rw [hsel]
  obtain ⟨hrep, dat, hdat, hfeq, hρeq, hheq⟩ := h
  refine ⟨hrep, dat, ?_, hfeq, hρeq, hheq⟩
  have hchi : chiLin p dat n σ Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      chiLin p dat n σ Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    funext x
    unfold chiLin
    rw [hholes]
    rfl
  have hrho : rhoLin p dat n σ Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      rhoLin p dat n σ Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    funext x
    unfold rhoLin
    rw [hchi]
  have hhlin : hLin p kit dat n σ Pm ⟨⟨ρ, Dρ, H, DH⟩, L, Q⟩ ω =
      hLin p kit dat n σ Pm ⟨⟨ρ, Dρ', H, DH'⟩, L, Q⟩ ω := by
    funext x
    unfold hLin
    rw [hchi, hholes]
    rfl
  unfold IsUpdateData at hdat ⊢
  obtain ⟨h0, hrest⟩ := hdat
  refine ⟨h0.trans (hres.mono fun x hx => ?_), ?_⟩
  · unfold vecIndicator
    rw [hx]
    rfl
  · rw [hholes, hpass, hrho, hhlin] at hrest
    exact hrest

end IsotropicDrift.Construction

end

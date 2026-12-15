/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.PassFacts
public import IsotropicDrift.Proofs.UpdateNonlinear.PatchHypNl
public import IsotropicDrift.Proofs.UpdateBoundsA.Induction
public import IsotropicDrift.Proofs.UpdateResidual.Geometry

/-!
# `HoleFacts` at a passing hole, from `l.patch`(b) (Section 11)

`PatchBUsed p kit C` is the part of the conclusion of `l.patch`(b) (the theorem `patch_b_forall`)
which Step 2 uses. `holeFacts_of_patchB`: at a passing hole with `PatchHyp`, `Q1` and the scale
absorption of `PassNumeric`, the correction `(w_D, P'_D)` satisfies `|w_D| ≤ e` and `|P'_D| ≤ e`
(`e = r^{-τ} M`) off `D ∩ 𝒲₄` (`HoleFacts`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- The conclusion of `l.patch`(b) which Step 2 uses, at the parameters `p`, `kit`, `C`. -/
@[expose] def PatchBUsed (p : ConstructionParams d) (kit : Kit d) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
    ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p C n H tr D a ρ Dρ h Dh →
    ∀ vv : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
    ∀ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        u Du →
      ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
          eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤
        ENNReal.ofReal (2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          vecLpNorm (2 * d : ℕ) D.carrier vv ∧
      ∀ out : PatchOut d,
        IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) (fun x => u x • vv x) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) out →
        eLpNorm (fun x => out.w x) ⊤ volume ≤
          eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ∧
        ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
            (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
          ENNReal.ofReal (matNorm (out.P x)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
              D.rootRadius ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv

variable {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d}

/-- The datum `ρ_g Δb_n` is in `L^{2d}(D)`. -/
theorem datum_memLp (hω : InRealizationSpace p.Lam ω) {D : Hole d} (hR : 0 < D.rootRadius)
    (hDm : MeasurableSet D.carrier)
    (hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius)) {ρ : PDE.Vec d → ℝ}
    (hρc : Continuous ρ) :
    VecMemLp (2 * d : ℕ) D.carrier (fun x => ρ x • deltaB p n ω x) := by
  intro i
  have hBb := nlIsBounded_eBall D.rootCenter (by linarith only [hR] : 0 < 1.8 * D.rootRadius)
  have hDb : Bornology.IsBounded D.carrier := hBb.subset hDB
  have hK := hBb.isCompact_closure
  have hsub : D.carrier ⊆ closure (eBall D.rootCenter (1.8 * D.rootRadius)) :=
    hDB.trans subset_closure
  have hb : ∀ m, MemLp (fun x => ω.b m x i) (2 * d : ℕ) (volume.restrict D.carrier) := fun m =>
    (hω.2.2 m _ hK i).mono_measure (Measure.restrict_mono_set _ hsub)
  have hρ : MemLp ρ ⊤ (volume.restrict D.carrier) := nlMemLp_of_continuous hDm hDb hρc
  have : MemLp (fun x => ρ x * (ω.b (p.S.m (n + 1)) x i - ω.b (p.S.m n) x i)) (2 * d : ℕ)
      (volume.restrict D.carrier) := hρ.fun_mul ((hb (p.S.m (n + 1))).sub (hb (p.S.m n)))
  have e : (fun x => (ρ x • deltaB p n ω x) i) =
      fun x => ρ x * ((ω.b (p.S.m (n + 1)) x i) - ω.b (p.S.m n) x i) := by
    funext x
    simp [deltaB]
  exact e ▸ this

/-- **`HoleFacts` at a passing hole** (Section 11), from `l.patch`(b). -/
theorem holeFacts_of_patchB (hd : 3 ≤ d) {Cb e : ℝ} (hB : PatchBUsed p kit Cb)
    (hH : IsAdmissibleHierarchy p.S n st.labels) (hG : UpdResGeom p n st)
    (hω : InRealizationSpace p.Lam ω) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hρn : ∀ x, 0 < st.fields.rho x) {g : ℕ} (hg : g < n - 8) {D : Hole d}
    (hD : D ∈ passSet p n Pm st ω g) {Dρ : PDE.Vec d → PDE.Vec d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d}
    (hPH : PatchHyp p Cb n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh)
    (hρc : Continuous (dat.rhoSeq g))
    (hQ1 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x ∧ dat.rhoSeq g x ≤ 2 * st.fields.rho x)
    (hcD : 1 ≤ p.E.cDepth)
    (hnum : (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n ≤ e) (he : e < 1) :
    HoleFacts p dat n st e g D := by
  have hd0 : 0 < d := by omega
  obtain ⟨hDo, -, hR, -, hDB1, -⟩ := hG.hole D (passSet_subset_holes g hD)
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))
  have hvm := datum_memLp (p := p) (n := n) hω hR hDo.measurableSet hDB hρc
  have hvv : ∀ᵐ x ∂(volume.restrict D.carrier : Measure (PDE.Vec d)),
      PDE.vecEuclideanNorm (dat.rhoSeq g x • deltaB p n ω x) ≤
        2 * PDE.vecEuclideanNorm (st.fields.rho x • deltaB p n ω x) := by
    filter_upwards [ae_restrict_of_ae hQ1] with x ⟨h1, h2⟩
    have hρ0 := hρn x
    rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, abs_of_pos hρ0,
      abs_of_nonneg (by linarith only [h1, hρ0])]
    nlinarith only [h2, PDE.vecEuclideanNorm_nonneg (deltaB p n ω x)]
  obtain ⟨hVfin, hT⟩ := pass_size hd0 hR hDB hD.1.2 hvm hvv
  have hrr : 0 ≤ p.S.r n ^ (2 * p.K.delta1 p.α) :=
    Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  have hY : 0 ≤ p.S.r n ^ (-(1.9 * p.K.tau p.α)) :=
    Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  have hε : 0 ≤ p.S.eps n := by
    have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
    unfold ScaleParameters.eps; positivity
  have hKd : 0 ≤ ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hE : 0 ≤ (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2) := by positivity
  obtain ⟨hκ, hw, hp⟩ := pass_real hcD hKd hY hε hT hE hnum he
  have hκ' : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
      (vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal < 1 / 2 := by
    have : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal =
        p.E.cDepth * (p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal) := by
      ring
    rw [this]; exact hκ
  obtain ⟨hex, -, -⟩ := hdat.2.2.2.2.2.2.2 g hg
  obtain ⟨u, Du, hdir, hpo⟩ := hex D hD
  obtain ⟨hU, hrest⟩ := hB n st.labels hH D 2 (passSet_subset_holes g hD) (Or.inr rfl) ω.a
    (dat.rhoSeq g) Dρ (dat.hSeq g) Dh hPH _ hvm hκ' u Du hdir
  obtain ⟨hW, hP⟩ := hrest (dat.nl g D) hpo
  have he0 : 0 ≤ e := by
    have : 0 ≤ (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n := by
      have := p.E.one_le_cDepth
      positivity
    linarith only [this, hnum]
  exact facts_of_norm_bounds (S := eBall D.rootCenter (1.65 * D.rootRadius) \
      (D.carrier ∩ dilatedSet p n st.labels 4)) hR hVfin he0 hW hU hP (by linarith only [hcD]) hrr
    hE (by linarith only [hw]) (by linarith only [hp])

end IsotropicDrift.Construction

end

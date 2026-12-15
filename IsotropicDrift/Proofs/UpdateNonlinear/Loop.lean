/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.PassHole
public import IsotropicDrift.Proofs.UpdateNonlinear.RawFacts
public import IsotropicDrift.Proofs.UpdateNonlinear.NlStep
import IsotropicDrift.Proofs.UpdateBoundsA.Pointwise
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The circular induction of the nonlinear step (Section 11)

`nl_loop`: for `g ≤ n - 8`, the facts of `l.patch`(b) hold at every passing hole of the generations `< g`
(`FactsUpTo`), by induction on `g`: the facts of the earlier generations give `Q1`, `Q2` (`NlSetup`), these
and the regularity of the pair `(ρ_g, h_g)` give `PatchHyp`, then `l.patch`(b) gives the facts of generation `g`
and `l.patch`(a) the regularity and skewness of `(ρ_{g+1}, h_{g+1})`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {B e : ℝ}

/-- A closed property which holds almost everywhere holds everywhere. -/
theorem nl_forall_of_ae_closed {T : Set (PDE.Vec d)} (hT : IsClosed T)
    (h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ T) : ∀ x, x ∈ T := by
  intro x
  have := forall_on_of_ae_closed (S := (univ : Set (PDE.Vec d))) hT
    (h.mono fun y hy _ => hy) (fun y _ ε hε => by
      rw [inter_univ]
      refine (Foundations.HarnackCore.isOpen_eBall y hε).measure_pos volume ⟨y, ?_⟩
      show PDE.vecEuclideanNorm (y - y) < ε
      rw [PDE.vecEuclideanNorm_eq_zero_iff.mpr (sub_self y)]
      exact hε) x (mem_univ x)
  exact this

/-- `PatchHyp` at a passing hole of generation `g`, for every floor constant `C ≥ 1`
(Section 11): from `Q1`, `Q2`, the continuity, positivity and skewness of the pair, and its regularity. -/
theorem patchHyp_at_pass (S : NlSetup p dat n Pm st ω B e) (hG : UpdResGeom p n st)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    {g : ℕ} {D : Hole d} (hD : D ∈ passSet p n Pm st ω g) {C : ℝ} (hC : 1 ≤ C)
    (hcρ : Continuous (dat.rhoSeq g)) (hch : Continuous (dat.hSeq g))
    (hge : ∀ x, 1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x)
    (hskew : ∀ x, IsSkew (dat.hSeq g x))
    {Dρ : PDE.Vec d → PDE.Vec d} {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d}
    (hρw : NlW1 (dat.rhoSeq g) Dρ) (hhw : ∀ i j, NlW1 (fun x => dat.hSeq g x i j) (Dh i j))
    (hQ2 : ∀ᵐ x ∂(volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius) \
        dilatedSet p n st.labels 2) : Measure (PDE.Vec d)),
      OpNormLe (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x - 1) (2 * p.K.cEff)) :
    PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh := by
  obtain ⟨hDo, -, hR, -⟩ := hG.hole D (passSet_subset_holes g hD)
  have hpos : ∀ x, 0 < dat.rhoSeq g x := fun x => lt_of_lt_of_le (by
    have := S.rho_pos x; positivity) (hge x)
  refine patchHyp_of_nl hω hΛ1 hΛ hR hcρ hpos hρw hch hskew hhw ?_ hQ2
  refine (ae_restrict_iff' hDo.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
  have h1 := (hD.1.1.2.2.2 x hx).1
  have hr : 0 < p.S.r n ^ (-(p.K.delta1 p.α)) := by
    have : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
    positivity
  have h2 : (2 * C)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hC])
  calc (2 * C)⁻¹ * p.S.r n ^ (-(p.K.delta1 p.α)) ≤ 1 / 2 * p.S.r n ^ (-(p.K.delta1 p.α)) :=
        mul_le_mul_of_nonneg_right h2 hr.le
    _ ≤ 1 / 2 * st.fields.rho x := by linarith only [h1]
    _ ≤ dat.rhoSeq g x := hge x

/-- The invariant of the loop after `g` generations. -/
@[expose] def NlLoopInv (p : ConstructionParams d) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) (e : ℝ) (g : ℕ) : Prop :=
  (∃ (Dρ : PDE.Vec d → PDE.Vec d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
    NlW1 (dat.rhoSeq g) Dρ ∧ ∀ i j, NlW1 (fun x => dat.hSeq g x i j) (Dh i j)) ∧
  (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), IsSkew (dat.hSeq g x)) ∧
  (∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', HoleFacts p dat n st e g' D) ∧
  ∀ g' < g, ∀ D ∈ passSet p n Pm st ω g', NlPatchClauses p kit dat n st ω g' D

/-- **The generation loop** (Section 11): the facts of `l.patch`(b) at the passing holes of every
generation `g' < g`, for `g ≤ n - 8`, in raw form. -/
theorem nl_loop (hd : 3 ≤ d) (S : NlSetup p dat n Pm st ω B e) (hG : UpdResGeom p n st)
    (hH : IsAdmissibleHierarchy p.S n st.labels) (hω : InRealizationSpace p.Lam ω)
    (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hrep : st.fields.IsRepresentative)
    (hcont : ∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g))
    {Ca Cb : ℝ} (hA : PatchAUsed p kit Ca) (hCa : 1 ≤ Ca) (hB : PatchBUsed p kit Cb) (hCb : 1 ≤ Cb)
    (hcD : 1 ≤ p.E.cDepth)
    (hnum : (2 + (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2)) *
        (2 * p.E.cDepth * ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ)))) *
        p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n ≤ e) (he : e < 1)
    (h0 : NlLoopInv p kit dat n Pm st ω e 0) :
    ∀ g ≤ n - 8, NlLoopInv p kit dat n Pm st ω e g := by
  intro g
  induction g with
  | zero => exact fun _ => h0
  | succ g ih =>
    intro hg
    have hg' : g < n - 8 := by omega
    obtain ⟨⟨Dρ, Dh, hρw, hhw⟩, hsk, hF, hC⟩ := ih (by omega)
    obtain ⟨hcρ, hch⟩ := hcont g (by omega)
    have hQ1 := S.q1_raw hg' hF
    -- `ρ_g ≥ ρ_n / 2` everywhere, by continuity
    have hge : ∀ x, 1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x := by
      have hcl : IsClosed {x : PDE.Vec d | 1 / 2 * st.fields.rho x ≤ dat.rhoSeq g x} :=
        isClosed_le (continuous_const.mul hrep.1) hcρ
      exact nl_forall_of_ae_closed hcl (hQ1.mono fun x hx => hx.1)
    have hskew : ∀ x, IsSkew (dat.hSeq g x) := by
      have hcl : IsClosed {x : PDE.Vec d | IsSkew (dat.hSeq g x)} := by
        unfold IsSkew
        exact isClosed_eq hch.matrix_transpose hch.neg
      exact nl_forall_of_ae_closed hcl hsk
    -- the facts of generation `g`
    have hfacts : ∀ D ∈ passSet p n Pm st ω g, HoleFacts p dat n st e g D := by
      intro D hD
      have hQ2 := S.q2_raw hg' hF hD
      have hPHb := patchHyp_at_pass S hG hω hΛ1 hΛ hD hCb hcρ hch hge hskew hρw hhw hQ2
      exact holeFacts_of_patchB hd hB hH hG hω hdat S.rho_pos hg' hD hPHb hcρ hQ1 hcD hnum he
    have hcl : ∀ D ∈ nlPG p n Pm st ω g, NlPatchClauses p kit dat n st ω g D ∧
        ∀ u Du, IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g) x).transpose)
          (vecIndicator D.carrier (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)))
          (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du →
        IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (dat.rhoSeq g) (dat.hSeq g))
          (fun x => u x • (dat.rhoSeq g x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (dat.nl g D) → ∀ᵐ x ∂volume, IsSkew ((dat.nl g D).P x) := by
      intro D hD
      have hQ2 := S.q2_raw hg' hF hD
      have hPHa := patchHyp_at_pass S hG hω hΛ1 hΛ hD hCa hcρ hch hge hskew hρw hhw hQ2
      obtain ⟨hDo, -, hR, -, hDB1, -⟩ := hG.hole D (passSet_subset_holes g hD)
      exact nlClauses_of_used hd hA hH (passSet_subset_holes g hD) hDo
        (hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))) hPHa
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact nlW1_succ hd hG (fun D hD D' hD' hne => S.passSet_disj hD hD' hne) hdat hg'
        (fun D hD => (hcl D hD).1) hρw hhw
    · refine skew_succ hG hdat hg' hsk (fun D hD => ?_)
      obtain ⟨hex, -, -⟩ := hdat.2.2.2.2.2.2.2 g hg'
      obtain ⟨u, Du, hdir, hpo⟩ := hex D hD
      exact (hcl D hD).2 u Du hdir hpo
    · intro g'' hg'' D hD
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg'' with h | rfl
      · exact hF g'' h D hD
      · exact hfacts D hD
    · intro g'' hg'' D hD
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg'' with h | rfl
      · exact hC g'' h D hD
      · exact (hcl D hD).1

end IsotropicDrift.Construction

end

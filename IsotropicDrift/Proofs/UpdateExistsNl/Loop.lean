/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExistsNl.Context
import IsotropicDrift.Proofs.UpdateExistsNl.Rep
import IsotropicDrift.Proofs.UpdateExistsNl.ZeroDatum
import IsotropicDrift.Foundations.PatchA.Existence
import IsotropicDrift.Proofs.UpdateBoundsA.PatchOutSupport
import IsotropicDrift.Proofs.UpdateNonlinear.RawFacts
import IsotropicDrift.Proofs.UpdateNonlinear.NlStep

/-!
# Existence of the generation loop of `d.update` (Section 11)

For a datum with the facts of the linear pair, the pairs `(ρ_g, h_g)` and the nonlinear corrections
are constructed generation by generation. At the generation `G` the corrections of the earlier
generations are known to satisfy the bounds of `l.patch`(b); this gives `PatchHyp` for `(ρ_G, h_G)`
at each passing hole, hence the solution `u` and the compact correction, and the next pair is the
continuous representative of the printed formula. The data constructed up to the generation `G`
carry zero corrections and a stationary pair afterwards (`NlxInv`), so that `NlSetup` holds
for them.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.PatchA

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {Ca Cb : ℝ}

/-- The data `dat₀` with the nonlinear fields replaced. -/
@[expose] def nlxData (dat₀ : UpdateData d) (R : ℕ → Vec d → ℝ) (H : ℕ → Vec d → Mat d)
    (N : ℕ → Hole d → PatchOut d) : UpdateData d :=
  { dat₀ with rhoSeq := R, hSeq := H, nl := N }

/-- The zero correction. -/
@[expose] def nlxZeroOut : PatchOut d := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The invariant of the construction after `G` generations. -/
structure NlxInv (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (dat₀ : UpdateData d) (G : ℕ) (R : ℕ → Vec d → ℝ)
    (H : ℕ → Vec d → Mat d) (N : ℕ → Hole d → PatchOut d) : Prop where
  rho_init : R 0 =ᵐ[volume] rhoLin p dat₀ n σ Pm st ω
  h_init : H 0 =ᵐ[volume] hLin p kit dat₀ n σ Pm st ω
  gen : ∀ g < G, NlxGen p kit (nlxData dat₀ R H N) n Pm st ω g
  tail : ∀ g, G ≤ g → N g = (fun _ => nlxZeroOut) ∧ R g = R G ∧ H g = H G
  cont : ∀ g, Continuous (R g) ∧ Continuous (H g)
  w1 : ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
    NlW1 (R G) Dρ ∧ ∀ i j, NlW1 (fun x => H G x i j) (Dh i j)
  skew : ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (H G x)
  facts : ∀ g < G, ∀ D ∈ passSet p n Pm st ω g,
    HoleFacts p (nlxData dat₀ R H N) n st (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) g D

/-- The clause of a generation depends only on the pairs `g`, `g + 1` and the corrections `g`. -/
private theorem nlxGen_congr {dat dat' : UpdateData d} {g : ℕ} (hr : dat'.rhoSeq g = dat.rhoSeq g)
    (hr' : dat'.rhoSeq (g + 1) = dat.rhoSeq (g + 1)) (hh : dat'.hSeq g = dat.hSeq g)
    (hh' : dat'.hSeq (g + 1) = dat.hSeq (g + 1)) (hn : dat'.nl g = dat.nl g)
    (h : NlxGen p kit dat n Pm st ω g) : NlxGen p kit dat' n Pm st ω g := by
  have hm : multG p dat' n Pm st ω g = multG p dat n Pm st ω g := by
    unfold multG
    rw [hn]
  have hs : skewG p dat' n Pm st ω g = skewG p dat n Pm st ω g := by
    unfold skewG
    rw [hn]
  unfold NlxGen at h ⊢
  rw [hr, hr', hh, hh', hn, hm, hs]
  exact h

/-- The data of the invariant satisfy `NlSetup`. -/
private theorem NlxCtx.setup_of_inv (X : NlxCtx κ p kit n σ Pm st ω Ca Cb) {dat₀ : UpdateData d}
    (hlin : NlxLinFacts p kit dat₀ n σ Pm st ω) {G : ℕ} {R : ℕ → Vec d → ℝ}
    {H : ℕ → Vec d → Mat d} {N : ℕ → Hole d → PatchOut d}
    (I : NlxInv p kit n σ Pm st ω dat₀ G R H N) :
    NlSetup p (nlxData dat₀ R H N) n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
      (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) := by
  refine X.setup (nlxData dat₀ R H N) hlin I.rho_init I.h_init ?_ ?_ ?_
  · rw [ae_all_iff]
    intro g
    by_cases hg : g < n - 8
    swap
    · exact Eventually.of_forall fun x h => absurd h hg
    by_cases hgG : g < G
    · obtain ⟨-, h1, h2⟩ := I.gen g hgG
      filter_upwards [h1, h2] with x hx1 hx2 _
      exact ⟨hx1, hx2⟩
    · obtain ⟨hN, hR, hH⟩ := I.tail g (not_lt.mp hgG)
      obtain ⟨-, hR', hH'⟩ := I.tail (g + 1) (by omega)
      refine Eventually.of_forall fun x _ => ?_
      have hm : multG p (nlxData dat₀ R H N) n Pm st ω g x = 1 := by
        unfold multG nlxData
        simp only [hN, nlxZeroOut, add_zero]
        exact finprod_mem_of_eqOn_one fun _ _ => rfl
      have hs : skewG p (nlxData dat₀ R H N) n Pm st ω g x = 0 := by
        unfold skewG nlxData
        simp only [hN, nlxZeroOut]
        exact finsum_mem_of_eqOn_zero fun _ _ => rfl
      rw [hm, hs, one_mul, one_smul, add_zero]
      show R (g + 1) x = R g x ∧ H (g + 1) x = H g x
      rw [hR, hH, hR', hH']
      exact ⟨rfl, rfl⟩
  · intro g _ D hD
    by_cases hgG : g < G
    · obtain ⟨u, Du, -, hpo⟩ := (I.gen g hgG).1 D hD
      exact X.scalar D (passSet_subset_holes g hD) _ _ _ _ _ _ hpo
    · obtain ⟨hN, -⟩ := I.tail g (not_lt.mp hgG)
      refine Eventually.of_forall fun x _ => ?_
      show (N g D).w x = 0
      rw [hN]
      rfl
  · intro g _ D hD
    by_cases hgG : g < G
    · obtain ⟨u, Du, -, hpo⟩ := (I.gen g hgG).1 D hD
      exact hpo.P_support
    · obtain ⟨hN, -⟩ := I.tail g (not_lt.mp hgG)
      refine Eventually.of_forall fun x _ => ?_
      show (N g D).P x = 0
      rw [hN]
      rfl

/-- The premises of `l.patch`(b) at the passing holes of the generation `G`, with the pointwise
bounds of the pair. -/
theorem NlxCtx.premises (X : NlxCtx κ p kit n σ Pm st ω Ca Cb) {dat : UpdateData d}
    {G : ℕ} (hG : G < n - 8)
    (S : NlSetup p dat n Pm st ω (p.E.cDepth ^ (n + 1) * Mraw p.S n)
      (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n))
    (hF : ∀ g' < G, ∀ D ∈ passSet p n Pm st ω g',
      HoleFacts p dat n st (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) g' D)
    (hcρ : Continuous (dat.rhoSeq G)) (hch : Continuous (dat.hSeq G))
    (hsk : ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew (dat.hSeq G x))
    {Dρ : Vec d → Vec d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hρw : NlW1 (dat.rhoSeq G) Dρ) (hhw : ∀ i j, NlW1 (fun x => dat.hSeq G x i j) (Dh i j)) :
    (∀ x, IsSkew (dat.hSeq G x)) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), 1 / 2 * st.fields.rho x ≤ dat.rhoSeq G x ∧
        dat.rhoSeq G x ≤ 2 * st.fields.rho x) ∧
      ∀ D ∈ passSet p n Pm st ω G, ∀ C : ℝ, 1 ≤ C →
        PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq G) Dρ (dat.hSeq G) Dh := by
  have hQ1 := S.q1_raw hG hF
  have hge : ∀ x, 1 / 2 * st.fields.rho x ≤ dat.rhoSeq G x := by
    have hcl : IsClosed {x : Vec d | 1 / 2 * st.fields.rho x ≤ dat.rhoSeq G x} :=
      isClosed_le (continuous_const.mul X.repr.1) hcρ
    exact nl_forall_of_ae_closed hcl (hQ1.mono fun x hx => hx.1)
  have hskew : ∀ x, IsSkew (dat.hSeq G x) := by
    have hcl : IsClosed {x : Vec d | IsSkew (dat.hSeq G x)} := by
      unfold IsSkew
      exact isClosed_eq hch.matrix_transpose hch.neg
    exact nl_forall_of_ae_closed hcl hsk
  exact ⟨hskew, hQ1, fun D hD C hC => patchHyp_at_pass S X.geom X.space X.Lam_one X.Lam_le hD hC
    hcρ hch hge hskew hρw hhw (S.q2_raw hG hF hD)⟩

/-- **The nonlinear correction at a passing hole** (Section 11): a solution `u` and a compact
correction of `u 𝐯` exist. -/
private theorem NlxCtx.exists_correction (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb) {G : ℕ}
    {D : Hole d} (hD : D ∈ passSet p n Pm st ω G) {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d} (hρc : Continuous ρ)
    (hQ1 : ∀ᵐ x ∂(volume : Measure (Vec d)),
      1 / 2 * st.fields.rho x ≤ ρ x ∧ ρ x ≤ 2 * st.fields.rho x)
    (hPH : ∀ C : ℝ, 1 ≤ C → PatchHyp p C n st.labels 2 D ω.a ρ Dρ h Dh) :
    ∃ (out : PatchOut d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff ω.a ρ h x).transpose)
        (vecIndicator D.carrier (fun x => u x • (ρ x • deltaB p n ω x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a ρ h)
        (fun x => u x • (ρ x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0) out := by
  have hDh : D ∈ holes p st.labels := passSet_subset_holes G hD
  obtain ⟨-, -, hR, -, hDB1, -⟩ := X.geom.hole D hDh
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))
  obtain ⟨hvm, hVfin, hκ, -⟩ := nlx_smallness hd X.geom X.space X.rho_pos hD hρc hQ1
    p.E.one_le_cDepth X.num X.num_lt
  obtain ⟨u, Du, hdir⟩ := (X.solve n st.labels X.hH D 2 hDh (Or.inr rfl) ω.a ρ Dρ h Dh
    (hPH Cb X.Cb_one) _ hvm hκ).1
  have hbound := (X.patchB n st.labels X.hH D 2 hDh (Or.inr rfl) ω.a ρ Dρ h Dh
    (hPH Cb X.Cb_one) _ hvm hκ u Du hdir).1
  have hfin : volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤ :=
    (nlIsBounded_eBall D.rootCenter (by linarith only [hR])).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) :=
    isFiniteMeasure_restrict.mpr hfin
  have hu : MemLp u ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) := by
    have hlt : eLpNorm (fun x => u x - 1) ⊤
        (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) < ⊤ := by
      have h := hbound.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hVfin))
      refine ENNReal.lt_top_of_mul_ne_top_right h.ne ?_
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos hR _
    have h1 : MemLp (fun x => u x - 1) ⊤
        (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) := hlt
    have h2 := h1.add (memLp_const (1 : ℝ))
    refine h2.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  have huD : MemLp u ⊤ (volume.restrict D.carrier) :=
    hu.mono_measure (Measure.restrict_mono_set _ hDB)
  have hF : VecMemLp (2 * d : ℕ) D.carrier (fun x => u x • (ρ x • deltaB p n ω x)) := by
    intro i
    exact huD.fun_mul (hvm i)
  obtain ⟨out, hout⟩ := (X.ctx D hDh ω.a ρ Dρ h Dh (hPH 1 le_rfl)).exists_patchOut
    (nlx_patchData_of_memLp D _ hF)
  exact ⟨out, u, Du, hdir, hout⟩

/-- **One generation of the construction.** -/
private theorem NlxCtx.exists_succ (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    {dat₀ : UpdateData d} (hlin : NlxLinFacts p kit dat₀ n σ Pm st ω) {G : ℕ} (hG : G < n - 8)
    {R : ℕ → Vec d → ℝ} {H : ℕ → Vec d → Mat d} {N : ℕ → Hole d → PatchOut d}
    (I : NlxInv p kit n σ Pm st ω dat₀ G R H N) :
    ∃ (R' : ℕ → Vec d → ℝ) (H' : ℕ → Vec d → Mat d) (N' : ℕ → Hole d → PatchOut d),
      NlxInv p kit n σ Pm st ω dat₀ (G + 1) R' H' N' := by
  classical
  have S := X.setup_of_inv hlin I
  obtain ⟨Dρ, Dh, hρw, hhw⟩ := I.w1
  have hcρ := (I.cont G).1
  have hch := (I.cont G).2
  obtain ⟨hskew, hQ1, hPH⟩ := X.premises (dat := nlxData dat₀ R H N) hG S I.facts hcρ hch I.skew
    hρw hhw
  have hex : ∀ D ∈ passSet p n Pm st ω G, ∃ (out : PatchOut d) (u : Vec d → ℝ)
      (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff ω.a (R G) (H G) x).transpose)
        (vecIndicator D.carrier (fun x => u x • (R G x • deltaB p n ω x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (R G) (H G))
        (fun x => u x • (R G x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0) out :=
    fun D hD => X.exists_correction hd hD hcρ hQ1 (hPH D hD)
  -- the corrections of the generation `G`
  let newN : Hole d → PatchOut d := fun D =>
    if h : D ∈ passSet p n Pm st ω G then (hex D h).choose else nlxZeroOut
  let N' : ℕ → Hole d → PatchOut d := Function.update N G newN
  have hNG : N' G = newN := Function.update_self G newN N
  have hNne : ∀ g, g ≠ G → N' g = N g := fun g hg => Function.update_of_ne hg newN N
  have hcorr : ∀ D ∈ passSet p n Pm st ω G, ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff ω.a (R G) (H G) x).transpose)
        (vecIndicator D.carrier (fun x => u x • (R G x • deltaB p n ω x)))
        (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
      IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (R G) (H G))
        (fun x => u x • (R G x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (N' G D) := by
    intro D hD
    have e : N' G D = (hex D hD).choose := by
      rw [hNG]
      exact dite_eq_left hD
    rw [e]
    exact (hex D hD).choose_spec
  -- the formula of the next pair
  let ρf : Vec d → ℝ := fun x => multG p (nlxData dat₀ R H N') n Pm st ω G x * R G x
  let hf : Vec d → Mat d := fun x => multG p (nlxData dat₀ R H N') n Pm st ω G x • H G x +
    skewG p (nlxData dat₀ R H N') n Pm st ω G x
  -- a pair of data carrying the formula, or any a.e. representative of it
  have hgen : ∀ (R₂ : ℕ → Vec d → ℝ) (H₂ : ℕ → Vec d → Mat d), R₂ G = R G → H₂ G = H G →
      R₂ (G + 1) =ᵐ[volume] ρf → H₂ (G + 1) =ᵐ[volume] hf →
      NlxGen p kit (nlxData dat₀ R₂ H₂ N') n Pm st ω G := by
    intro R₂ H₂ hR hH hR' hH'
    refine ⟨fun D hD => ?_, ?_, ?_⟩
    · show ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff ω.a (R₂ G) (H₂ G) x).transpose)
          (vecIndicator D.carrier (fun x => u x • (R₂ G x • deltaB p n ω x)))
          (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
        IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (R₂ G) (H₂ G))
          (fun x => u x • (R₂ G x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (N' G D)
      rw [hR, hH]
      exact hcorr D hD
    · show R₂ (G + 1) =ᵐ[volume] fun x =>
        multG p (nlxData dat₀ R₂ H₂ N') n Pm st ω G x * R₂ G x
      rw [hR]
      exact hR'
    · show H₂ (G + 1) =ᵐ[volume] fun x =>
        multG p (nlxData dat₀ R₂ H₂ N') n Pm st ω G x • H₂ G x +
          skewG p (nlxData dat₀ R₂ H₂ N') n Pm st ω G x
      rw [hH]
      exact hH'
  -- the clauses of `l.patch`(a)
  have hcl : ∀ (R₂ : ℕ → Vec d → ℝ) (H₂ : ℕ → Vec d → Mat d), R₂ G = R G → H₂ G = H G →
      ∀ D ∈ nlPG p n Pm st ω G,
        NlPatchClauses p kit (nlxData dat₀ R₂ H₂ N') n st ω G D ∧ ∀ u Du,
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
            (fun x => (gaugedCoeff ω.a (R₂ G) (H₂ G) x).transpose)
            (vecIndicator D.carrier (fun x => u x • (R₂ G x • deltaB p n ω x)))
            (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du →
          IsPatchOut p kit n st.labels 2 D (gaugedCoeff ω.a (R₂ G) (H₂ G))
            (fun x => u x • (R₂ G x • deltaB p n ω x)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
            (N' G D) → ∀ᵐ x ∂volume, IsSkew ((N' G D).P x) := by
    intro R₂ H₂ hR hH D hD
    have hDh : D ∈ holes p st.labels := nlPG_subset hD
    obtain ⟨hDo, -, hR0, -, hDB1, -⟩ := X.geom.hole D hDh
    have hP : PatchHyp p Ca n st.labels 2 D ω.a (R₂ G) Dρ (H₂ G) Dh := by
      rw [hR, hH]
      exact hPH D hD Ca X.Ca_one
    exact nlClauses_of_used (dat := nlxData dat₀ R₂ H₂ N') hd X.patchA X.hH hDh hDo
      (hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))) hP
  -- the regularity of the formula
  let R₁ : ℕ → Vec d → ℝ := fun g => if g ≤ G then R g else ρf
  let H₁ : ℕ → Vec d → Mat d := fun g => if g ≤ G then H g else hf
  have hR1 : R₁ G = R G := ite_eq_left le_rfl
  have hH1 : H₁ G = H G := ite_eq_left le_rfl
  have hR1' : R₁ (G + 1) = ρf := ite_eq_right (by omega)
  have hH1' : H₁ (G + 1) = hf := ite_eq_right (by omega)
  have hgen1 := hgen R₁ H₁ hR1 hH1 (hR1' ▸ EventuallyEq.rfl) (hH1' ▸ EventuallyEq.rfl)
  have hdisj : ∀ D ∈ nlPG p n Pm st ω G, ∀ D' ∈ nlPG p n Pm st ω G, D ≠ D' →
      Disjoint (eBall D.rootCenter (1.8 * D.rootRadius))
        (eBall D'.rootCenter (1.8 * D'.rootRadius)) :=
    fun D hD D' hD' hne => S.passSet_disj hD hD' hne
  have hρ1 : NlW1 ((nlxData dat₀ R₁ H₁ N').rhoSeq G) Dρ := by
    show NlW1 (R₁ G) Dρ
    rw [hR1]
    exact hρw
  have hh1 : ∀ i j, NlW1 (fun x => (nlxData dat₀ R₁ H₁ N').hSeq G x i j) (Dh i j) := by
    intro i j
    show NlW1 (fun x => H₁ G x i j) (Dh i j)
    rw [hH1]
    exact hhw i j
  obtain ⟨Dρ', Dh', hρ', hh'⟩ := nlx_nlW1_succ hd X.geom hdisj hgen1
    (fun D hD => (hcl R₁ H₁ hR1 hH1 D hD).1) hρ1 hh1
  have hρf : NlW1 ρf Dρ' := by
    have : NlW1 (R₁ (G + 1)) Dρ' := hρ'
    rwa [hR1'] at this
  have hhf : ∀ i j, NlW1 (fun x => hf x i j) (Dh' i j) := by
    intro i j
    have : NlW1 (fun x => H₁ (G + 1) x i j) (Dh' i j) := hh' i j
    rwa [hH1'] at this
  obtain ⟨ρ', hρ'c, hρ'ae, hρ'w⟩ := nlx_continuous_rep hd hρf
  obtain ⟨h', hh'c, hh'ae, hh'w⟩ := nlx_continuous_rep_mat hd hhf
  -- the data after `G + 1` generations
  let R₂ : ℕ → Vec d → ℝ := fun g => if g ≤ G then R g else ρ'
  let H₂ : ℕ → Vec d → Mat d := fun g => if g ≤ G then H g else h'
  have hR2le : ∀ g, g ≤ G → R₂ g = R g := fun g hg => ite_eq_left hg
  have hH2le : ∀ g, g ≤ G → H₂ g = H g := fun g hg => ite_eq_left hg
  have hR2gt : ∀ g, G < g → R₂ g = ρ' := fun g hg => ite_eq_right (by omega)
  have hH2gt : ∀ g, G < g → H₂ g = h' := fun g hg => ite_eq_right (by omega)
  have hgen2 : NlxGen p kit (nlxData dat₀ R₂ H₂ N') n Pm st ω G :=
    hgen R₂ H₂ (hR2le G le_rfl) (hH2le G le_rfl) (hR2gt (G + 1) (by omega) ▸ hρ'ae)
      (hH2gt (G + 1) (by omega) ▸ hh'ae)
  refine ⟨R₂, H₂, N', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hR2le 0 (Nat.zero_le _)]
    exact I.rho_init
  · rw [hH2le 0 (Nat.zero_le _)]
    exact I.h_init
  · intro g hg
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with h | h
    · exact nlxGen_congr (dat := nlxData dat₀ R H N) (hR2le g h.le) (hR2le (g + 1) (by omega))
        (hH2le g h.le) (hH2le (g + 1) (by omega)) (hNne g (by omega)) (I.gen g h)
    · rw [h]
      exact hgen2
  · intro g hg
    refine ⟨?_, ?_, ?_⟩
    · rw [hNne g (by omega)]
      exact (I.tail g (by omega)).1
    · rw [hR2gt g (by omega), hR2gt (G + 1) (by omega)]
    · rw [hH2gt g (by omega), hH2gt (G + 1) (by omega)]
  · intro g
    by_cases hg : g ≤ G
    · rw [hR2le g hg, hH2le g hg]
      exact I.cont g
    · rw [hR2gt g (by omega), hH2gt g (by omega)]
      exact ⟨hρ'c, hh'c⟩
  · refine ⟨Dρ', Dh', ?_, fun i j => ?_⟩
    · rw [hR2gt (G + 1) (by omega)]
      exact hρ'w
    · rw [hH2gt (G + 1) (by omega)]
      exact hh'w i j
  · refine nlx_skew_succ (dat := nlxData dat₀ R₂ H₂ N') X.geom hgen2 ?_ fun D hD => ?_
    · refine Eventually.of_forall fun x => ?_
      show IsSkew (H₂ G x)
      rw [hH2le G le_rfl]
      exact hskew x
    · obtain ⟨u, Du, hdir, hpo⟩ := hgen2.1 D hD
      exact (hcl R₂ H₂ (hR2le G le_rfl) (hH2le G le_rfl) D hD).2 u Du hdir hpo
  · intro g hg D hD
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with h | h
    · have e : (nlxData dat₀ R₂ H₂ N').nl g = (nlxData dat₀ R H N).nl g := hNne g (by omega)
      have hI := I.facts g h D hD
      unfold HoleFacts at hI ⊢
      rw [e]
      exact hI
    · subst h
      have hP : PatchHyp p Cb n st.labels 2 D ω.a (R₂ g) Dρ (H₂ g) Dh := by
        rw [hR2le g le_rfl, hH2le g le_rfl]
        exact hPH D hD Cb X.Cb_one
      refine nlx_holeFacts (dat := nlxData dat₀ R₂ H₂ N') hd X.patchB X.hH X.geom X.space hgen2
        X.rho_pos hD hP ?_ ?_ p.E.one_le_cDepth X.num X.num_lt
      · show Continuous (R₂ g)
        rw [hR2le g le_rfl]
        exact hcρ
      · show ∀ᵐ x ∂(volume : Measure (Vec d)), 1 / 2 * st.fields.rho x ≤ R₂ g x ∧
          R₂ g x ≤ 2 * st.fields.rho x
        rw [hR2le g le_rfl]
        exact hQ1

/-- **The generation loop exists** (Section 11): continuous pairs `(ρ_g, h_g)` and corrections
satisfying the clause of every generation, the last pair in `W^{1,2d}_loc`. -/
theorem NlxCtx.exists_loop (hd : 3 ≤ d) (X : NlxCtx κ p kit n σ Pm st ω Ca Cb)
    {dat₀ : UpdateData d} (hlin : NlxLinFacts p kit dat₀ n σ Pm st ω) :
    ∃ (R : ℕ → Vec d → ℝ) (H : ℕ → Vec d → Mat d) (N : ℕ → Hole d → PatchOut d),
      NlxInv p kit n σ Pm st ω dat₀ (n - 8) R H N := by
  have key : ∀ G ≤ n - 8, ∃ (R : ℕ → Vec d → ℝ) (H : ℕ → Vec d → Mat d)
      (N : ℕ → Hole d → PatchOut d), NlxInv p kit n σ Pm st ω dat₀ G R H N := by
    intro G
    induction G with
    | zero =>
      intro _
      obtain ⟨⟨Dρ, hρ⟩, hh⟩ := hlin.2.1
      choose Dh hDh using hh
      obtain ⟨ρ0, hρc, hρae, hρw⟩ := nlx_continuous_rep hd hρ
      obtain ⟨h0, hhc, hhae, hhw⟩ := nlx_continuous_rep_mat hd hDh
      refine ⟨fun _ => ρ0, fun _ => h0, fun _ _ => nlxZeroOut, ⟨hρae, hhae,
        fun g hg => absurd hg (Nat.not_lt_zero _), fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ => ⟨hρc, hhc⟩, ⟨Dρ, Dh, hρw, hhw⟩, ?_,
        fun g hg => absurd hg (Nat.not_lt_zero _)⟩⟩
      filter_upwards [hhae, hlin.2.2] with x hx hs
      show IsSkew (h0 x)
      rw [hx]
      exact hs
    | succ G ih =>
      intro hG
      obtain ⟨R, H, N, I⟩ := ih (by omega)
      exact X.exists_succ hd hlin (by omega) I
  exact key (n - 8) le_rfl

end IsotropicDrift.Construction

end

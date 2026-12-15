/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.NonlinearHole
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction
import IsotropicDrift.Proofs.UpdateSubstepLocal.LinearStep
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.UpdateRecords.Scales

/-!
# The nonlinear step, generation by generation (Section 11)

The current pair at `x` differs from the linear pair only through corrections on balls
`B_{1.65 r_D}(x_D)` containing points of the chain; a chain has one hole per generation and the
radii sum to at most a constant multiple of `r_n`: `(ρ_g, h_g)` on `W` is determined by the
linear pair on the `11 Σ_{j<g} r_{n-j}`-neighbourhood of `W`, which is at most `12 r_n`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The reach `11 Σ_{j<g} r_{n-j}` of the first `g` generations of the nonlinear step. -/
@[expose] noncomputable def subLocNlReach (p : ConstructionParams d) (n g : ℕ) : ℝ :=
  11 * ∑ j ∈ Finset.range g, p.S.r (n - j)

theorem subLocNlReach_zero (p : ConstructionParams d) (n : ℕ) : subLocNlReach p n 0 = 0 := by
  unfold subLocNlReach
  rw [Finset.sum_range_zero, mul_zero]

theorem subLocNlReach_succ (p : ConstructionParams d) (n g : ℕ) :
    subLocNlReach p n (g + 1) = subLocNlReach p n g + 11 * p.S.r (n - g) := by
  unfold subLocNlReach
  rw [Finset.sum_range_succ]
  ring

theorem subLocNlReach_nonneg (p : ConstructionParams d) (n g : ℕ) :
    0 ≤ subLocNlReach p n g := by
  unfold subLocNlReach
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => (hierarchy_radius_pos p.S (n - j)).le)

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)}

include F

/-- The radii of the generations `≤ m` sum to at most `1.01 r_m`. -/
theorem sum_radius_le : ∀ g m : ℕ, g ≤ m + 1 →
    ∑ j ∈ Finset.range g, p.S.r (m - j) ≤ 1.01 * p.S.r m := by
  intro g
  induction g with
  | zero =>
    intro m _
    rw [Finset.sum_range_zero]
    exact mul_nonneg (by norm_num) (F.r_pos m).le
  | succ g ih =>
    intro m hg
    have hr := F.r_pos m
    rw [Finset.sum_range_succ']
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · subst h0
      rw [Finset.sum_range_zero, Nat.sub_zero]
      linarith only [hr]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hstep : ∀ j ∈ Finset.range g, p.S.r (k + 1 - (j + 1)) = p.S.r (k - j) :=
      fun j _ => by rw [Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl hstep, Nat.sub_zero]
    have h1 := ih k (by omega)
    have h2 := F.base.ten_thousand_le k (lt_of_lt_of_le (by norm_num) F.dim)
    have h3 := F.r_pos k
    linarith only [h1, h2, h3, hr]

/-- The reach of the whole nonlinear step is at most `12 r_n`. -/
theorem nlReach_le (n : ℕ) : subLocNlReach p n (n - 8) ≤ 12 * p.S.r n := by
  have h := F.sum_radius_le (n - 8) n (by omega)
  have hr := F.r_pos n
  unfold subLocNlReach
  linarith only [h, hr]

/-- A hole of root generation `k` has radius at most `3 r_k`. -/
theorem hole_radius_le_gen {H : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H)
    {D : Hole d} (hD : D ∈ holes p H) : D.rootRadius ≤ 3 * p.S.r (holeGen p H D) := by
  obtain ⟨⟨β, hβ, -, hrad, hgen⟩, -⟩ := F.holeRoots n H hH D hD
  have hk := F.holeGen_unique n H hH D hD _ hgen
  have h1 : cRad d * β.radius ≤ p.S.r β.generation := by
    refine (hH.2.2.1 β hβ).2.trans (mul_le_of_le_one_left (F.r_pos _).le ?_)
    refine Real.rpow_le_one_of_one_le_of_nonpos
      ((by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r p.S _)) ?_
    have := (RecLocScales.recLoc_tau_pos (p := p)).le
    linarith only [this]
  rw [← hk, hrad]
  linarith only [h1]

/-- **The nonlinear step is local** (Section 11). Suppose the inputs, `a`, `Δb_n` and the
linear pair agree on `V`, the balls of `𝒲_3`, `𝒲_4` agree near the holes whose
`130 r_n`-balls lie in `V`, and the premises of `l.patch`(b) hold at the passing holes of both
runs. Then after `g` generations the two pairs agree on every `W` whose
`(11 Σ_{j<g} r_{n-j} + 150 r_n)`-neighbourhood lies in `V`. -/
theorem nlPair_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') (ha : SubLocData p n Pm Pm' st st' ω ω' V)
    (hb : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → deltaB p n ω x = deltaB p n ω' x)
    (haa : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → ω.a x = ω'.a x)
    (hW34 : ∀ D ∈ holes p st.labels,
      (∀ y, vecEuclideanNorm (y - D.rootCenter) ≤ 130 * p.S.r n → y ∈ V) →
      ∀ j : Fin 8, (j.val = 3 ∨ j.val = 4) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j))
    (h0ρ : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → dat.rhoSeq 0 x = dat'.rhoSeq 0 x)
    (h0h : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → dat.hSeq 0 x = dat'.hSeq 0 x)
    (hpass : ∀ g < n - 8, ∀ D : Hole d, IsPassingHole p n Pm st ω D →
      holeGen p st.labels D = n - g →
      (∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n st.labels 2 D ω.a (dat.rhoSeq g) Dρ (dat.hSeq g) Dh) ∧
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier
          (fun x => dat.rhoSeq g x • deltaB p n ω x)).toReal < 1 / 2)
    (hpass' : ∀ g < n - 8, ∀ D : Hole d, IsPassingHole p n Pm' st' ω' D →
      holeGen p st'.labels D = n - g →
      (∀ C : ℝ, 1 ≤ C → ∃ (Dρ : Vec d → Vec d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n st'.labels 2 D ω'.a (dat'.rhoSeq g) Dρ (dat'.hSeq g) Dh) ∧
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier
          (fun x => dat'.rhoSeq g x • deltaB p n ω' x)).toReal < 1 / 2) :
    ∀ g ≤ n - 8, ∀ W : Set (Vec d),
      thicken (subLocNlReach p n g + 150 * p.S.r n) W ⊆ V →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
        dat.rhoSeq g x = dat'.rhoSeq g x ∧ dat.hSeq g x = dat'.hSeq g x := by
  have hr := F.r_pos n
  intro g
  induction g with
  | zero =>
    intro _ W hW
    filter_upwards [h0ρ, h0h] with x h1 h2 hx
    have hxV : x ∈ V := hW (subLoc_subset_thicken _ _ hx)
    exact ⟨h1 hxV, h2 hxV⟩
  | succ g ih =>
    intro hg1 W hW
    have hg : g < n - 8 := Nat.lt_of_succ_le hg1
    have hrg := F.r_pos (n - g)
    have hrgn : p.S.r (n - g) ≤ p.S.r n := hierarchy_radius_mono p.S (Nat.sub_le n g)
    have hR := subLocNlReach_nonneg p n g
    set W' := thicken (11 * p.S.r (n - g)) W with hW'
    have hWW' : W ⊆ W' := subLoc_subset_thicken _ _
    have hIH := ih hg.le W' ((subLoc_thicken_thicken
      (add_nonneg hR (mul_nonneg (by norm_num) hr.le))
      (mul_nonneg (by norm_num) hrg.le) W).trans
      (by
        rw [show subLocNlReach p n g + 150 * p.S.r n + 11 * p.S.r (n - g) =
          subLocNlReach p n (g + 1) + 150 * p.S.r n by rw [subLocNlReach_succ]; ring]
        exact hW))
    -- the holes whose balls `B_{1.65}` meet `W`
    let Near (D : Hole d) : Prop :=
      ∃ w ∈ W, vecEuclideanNorm (w - D.rootCenter) < 1.65 * D.rootRadius
    have hVnear {s : State d} (hsa : IsAdmissibleHierarchy p.S n s.labels) {D : Hole d}
        (hD : D ∈ holes p s.labels) (hN : Near D) :
        ∀ y, vecEuclideanNorm (y - D.rootCenter) ≤ 130 * p.S.r n → y ∈ V := by
      intro y hy
      obtain ⟨w, hw, hwD⟩ := hN
      have h1 := subLoc_euclid_tri y D.rootCenter w
      rw [vecEuclideanNorm_sub_comm D.rootCenter w] at h1
      have h2 := F.hole_radius_le hsa hD
      refine hW (subLoc_mem_thicken_of_euclid hw ?_)
      have := subLocNlReach_nonneg p n (g + 1)
      linarith only [h1, h2, hy, hwD, this, hr]
    have hBnear {s : State d} (hsa : IsAdmissibleHierarchy p.S n s.labels) {D : Hole d}
        (hD : D ∈ holes p s.labels) (hgen : holeGen p s.labels D = n - g) (hN : Near D) :
        ∀ x ∈ eBall D.rootCenter (1.8 * D.rootRadius), x ∈ W' := by
      intro x hx
      obtain ⟨w, hw, hwD⟩ := hN
      have h0 : vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius := hx
      have h1 := subLoc_euclid_tri x D.rootCenter w
      rw [vecEuclideanNorm_sub_comm D.rootCenter w] at h1
      have h2 := F.hole_radius_le_gen hsa hD
      rw [hgen] at h2
      exact subLoc_mem_thicken_of_euclid hw (by linarith only [h0, h1, h2, hwD, hrg])
    have hpair : ∀ᵐ z ∂(volume : Measure (Vec d)), z ∈ W' →
        dat.rhoSeq g z = dat'.rhoSeq g z ∧ dat.hSeq g z = dat'.hSeq g z := hIH
    -- the forward and backward transfer of the passing holes near `W`
    have fwd {D : Hole d} (hD : IsPassingHole p n Pm st ω D)
        (hgen : holeGen p st.labels D = n - g) (hN : Near D) :
        IsPassingHole p n Pm' st' ω' D ∧ holeGen p st'.labels D = n - g ∧
          (dat.nl g D).w =ᵐ[volume] (dat'.nl g D).w ∧
          (dat.nl g D).P =ᵐ[volume] (dat'.nl g D).P := by
      have hDH : D ∈ holes p st.labels := hD.1.1
      have hV := hVnear hs.adm hDH hN
      have hB := hBnear hs.adm hDH hgen hN
      obtain ⟨h1, h2, h3, h4⟩ := F.nlHole_local hs hs' ha hb haa hg hD hgen hV
        (hpair.mono fun z hz hzB => (hz (hB z hzB)).1)
        (hpair.mono fun z hz hzB => (hz (hB z hzB)).2)
        (hpass g hg D hD hgen).1 (hpass g hg D hD hgen).2
      exact ⟨h1, h2, h3, h4 (hW34 D hDH hV)⟩
    have bwd {D : Hole d} (hD : IsPassingHole p n Pm' st' ω' D)
        (hgen : holeGen p st'.labels D = n - g) (hN : Near D) :
        IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = n - g := by
      have hDH : D ∈ holes p st'.labels := hD.1.1
      have hV := hVnear hs'.adm hDH hN
      have hB := hBnear hs'.adm hDH hgen hN
      obtain ⟨h1, h2, -⟩ := F.nlHole_local hs' hs ha.symm
        (hb.mono fun _ h hv => (h hv).symm) (haa.mono fun _ h hv => (h hv).symm) hg hD hgen hV
        (hpair.mono fun z hz hzB => (hz (hB z hzB)).1.symm)
        (hpair.mono fun z hz hzB => (hz (hB z hzB)).2.symm)
        (hpass' g hg D hD hgen).1 (hpass' g hg D hD hgen).2
      exact ⟨h1, h2⟩
    set PG : Set (Hole d) :=
      {D | IsPassingHole p n Pm st ω D ∧ holeGen p st.labels D = n - g} with hPG
    set PG' : Set (Hole d) :=
      {D | IsPassingHole p n Pm' st' ω' D ∧ holeGen p st'.labels D = n - g} with hPG'
    have hcount : PG.Countable :=
      (holes_countable (F.geom n st hs.adm)).mono fun D hD => hD.1.1.1
    have hcount' : PG'.Countable :=
      (holes_countable (F.geom n st' hs'.adm)).mono fun D hD => hD.1.1.1
    have hcorr : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ PG, Near D →
        (dat.nl g D).w x = (dat'.nl g D).w x ∧ (dat.nl g D).P x = (dat'.nl g D).P x := by
      refine (ae_ball_iff hcount).mpr fun D hD => ?_
      by_cases hN : Near D
      swap
      · exact Filter.Eventually.of_forall fun _ h => absurd h hN
      obtain ⟨-, -, e1, e2⟩ := fwd hD.1 hD.2 hN
      filter_upwards [e1, e2] with x h1 h2 _
      exact ⟨h1, h2⟩
    have hsupp : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ PG,
        (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat.nl g D).w x = 0) ∧
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).P x = 0) := by
      refine (ae_ball_iff hcount).mpr fun D hD => ?_
      filter_upwards [F.nl_w_support hs hg hD.1 hD.2 (hpass g hg D hD.1 hD.2).1,
        F.nl_P_support hs hg hD.1 hD.2] with x h1 h2
      exact ⟨h1, h2⟩
    have hsupp' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ PG',
        (x ∉ eBall D.rootCenter (1.45 * D.rootRadius) → (dat'.nl g D).w x = 0) ∧
        (x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat'.nl g D).P x = 0) := by
      refine (ae_ball_iff hcount').mpr fun D hD => ?_
      filter_upwards [F.nl_w_support hs' hg hD.1 hD.2 (hpass' g hg D hD.1 hD.2).1,
        F.nl_P_support hs' hg hD.1 hD.2] with x h1 h2
      exact ⟨h1, h2⟩
    have hcorr' : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ D ∈ PG', Near D →
        (dat.nl g D).w x = (dat'.nl g D).w x ∧ (dat.nl g D).P x = (dat'.nl g D).P x := by
      refine (ae_ball_iff hcount').mpr fun D hD => ?_
      by_cases hN : Near D
      swap
      · exact Filter.Eventually.of_forall fun _ h => absurd h hN
      have h := bwd hD.1 hD.2 hN
      filter_upwards [hcorr] with x hx _
      exact hx D h hN
    have hrho := (hs.data.2.2.2.2.2.2.2 g hg).2.1
    have hhh := (hs.data.2.2.2.2.2.2.2 g hg).2.2
    have hrho' := (hs'.data.2.2.2.2.2.2.2 g hg).2.1
    have hhh' := (hs'.data.2.2.2.2.2.2.2 g hg).2.2
    filter_upwards [hrho, hhh, hrho', hhh', hpair, hcorr, hcorr', hsupp, hsupp']
      with x e1 e2 e3 e4 hp hc hc' hsu hsu' hxW
    have hnear45 {D : Hole d} (hR : 0 ≤ D.rootRadius)
        (h : x ∈ eBall D.rootCenter (1.45 * D.rootRadius)) : Near D := by
      have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.45 * D.rootRadius := h
      exact ⟨x, hxW, by linarith only [h1, hR]⟩
    have hRnn {D : Hole d} (hD : D ∈ PG) : 0 ≤ D.rootRadius :=
      (F.hole_radius_pos hs.adm hD.1.1.1).le
    have hRnn' {D : Hole d} (hD : D ∈ PG') : 0 ≤ D.rootRadius :=
      (F.hole_radius_pos hs'.adm hD.1.1.1).le
    have hprod : (∏ᶠ D ∈ PG, (1 + (dat.nl g D).w x)) =
        ∏ᶠ D ∈ PG', (1 + (dat'.nl g D).w x) := by
      refine subLoc_finprod_mem_congr (fun D hD hne => ?_) (fun D hD hne => ?_)
      · have hxD : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
          by_contra h
          exact hne (by rw [(hsu D hD).1 h, add_zero])
        have hN := hnear45 (hRnn hD) hxD
        obtain ⟨h1, h2, -⟩ := fwd hD.1 hD.2 hN
        exact ⟨⟨h1, h2⟩, by rw [(hc D hD hN).1]⟩
      · have hxD : x ∈ eBall D.rootCenter (1.45 * D.rootRadius) := by
          by_contra h
          exact hne (by rw [(hsu' D hD).1 h, add_zero])
        have hN := hnear45 (hRnn' hD) hxD
        exact ⟨bwd hD.1 hD.2 hN, by rw [(hc' D hD hN).1]⟩
    have hsum : (∑ᶠ D ∈ PG, (dat.nl g D).P x) = ∑ᶠ D ∈ PG', (dat'.nl g D).P x := by
      refine subLoc_finsum_mem_congr (fun D hD hne => ?_) (fun D hD hne => ?_)
      · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
          by_contra h
          exact hne ((hsu D hD).2 h)
        have hN : Near D := ⟨x, hxW, hxD⟩
        obtain ⟨h1, h2, -⟩ := fwd hD.1 hD.2 hN
        exact ⟨⟨h1, h2⟩, (hc D hD hN).2.symm⟩
      · have hxD : x ∈ eBall D.rootCenter (1.65 * D.rootRadius) := by
          by_contra h
          exact hne ((hsu' D hD).2 h)
        have hN : Near D := ⟨x, hxW, hxD⟩
        exact ⟨bwd hD.1 hD.2 hN, (hc' D hD hN).2⟩
    obtain ⟨p1, p2⟩ := hp (hWW' hxW)
    rw [e1, e2, e3, e4]
    exact ⟨congrArg₂ (· * ·) hprod p1,
      congrArg₂ (· + ·) (congrArg₂ (· • ·) hprod p2) hsum⟩

end SubLocScales

end IsotropicDrift.Construction

end

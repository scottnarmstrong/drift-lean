/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Chain
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Raw clusters meeting the central cube (Section 11, record (R3))

`F w` is the failure event of the date `h` at the integer point `w` and `N` is the cap. If the
cube `z + 59T□₀` holds no `N` points at mutual sup distance `65 r_h` at which `F` occurs, then
each raw cluster of date `h` meeting `z + 58T□₀` has diameter less than `A_h`, is witnessed
inside `z + 59T□₀`, and fewer than `N` such clusters exist.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ}

/-- Finitely many lattice points satisfying `G` capture all of them within `ρ`, once separated
families have fewer than `N` points. -/
private theorem exists_maximal_separated (G : (Fin d → ℤ) → Prop) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (hcap : ¬ ∃ W : Finset (Fin d → ℤ), W.card = N ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ρ ≤ dist (latticePoint w) (latticePoint w')) ∧
      ∀ w ∈ W, G w) :
    ∃ V : Finset (Fin d → ℤ), V.card < N ∧ (∀ v ∈ V, G v) ∧
      ∀ w, G w → ∃ v ∈ V, dist (latticePoint w) (latticePoint v) < ρ := by
  classical
  let Q : ℕ → Prop := fun k => ∃ W : Finset (Fin d → ℤ), W.card = k ∧
    (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ρ ≤ dist (latticePoint w) (latticePoint w')) ∧ ∀ w ∈ W, G w
  have hlt : ∀ k, Q k → k < N := by
    rintro k ⟨W, hW, hsep, hG⟩
    by_contra! hk
    obtain ⟨W', hsub, hcard⟩ := Finset.exists_subset_card_eq (hW ▸ hk)
    exact hcap ⟨W', hcard, fun w hw w' hw' => hsep w (hsub hw) w' (hsub hw'),
      fun w hw => hG w (hsub hw)⟩
  have h0 : Q 0 := ⟨∅, rfl, by simp, by simp⟩
  have hmax : Q (Nat.findGreatest Q N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨V, hV, hsep, hG⟩ := hmax
  refine ⟨V, hV ▸ hlt _ (Nat.findGreatest_spec (Nat.zero_le N) h0), hG, fun w hw => ?_⟩
  by_contra! hfar
  have hwV : w ∉ V := fun h => by
    have h' := hfar w h
    rw [dist_self] at h'
    linarith only [h', hρ]
  have hins : Q (V.card + 1) := by
    refine ⟨insert w V, Finset.card_insert_of_notMem hwV, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hfar b hb'
      · rw [dist_comm]
        exact hfar a ha'
      · exact hsep a ha' b hb' hab
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hw
      · exact hG a ha'
  have hlt' := hlt _ hins
  have hle := Nat.le_findGreatest (P := Q) hlt'.le hins
  omega

/-- The standing data of record (R3) at the date `h`: witnesses, the cap on `z + 59T□₀`, and the
comparisons of `A_h`, `b_h`, `N` with `r_h` and `T`. -/
private theorem cluster_inside {c : RepairCtx d} {h N : ℕ} {z : Fin d → ℤ} {T : ℝ}
    {F : (Fin d → ℤ) → Prop} {S : Set (Vec d)} (hd : 0 < d) (hr : 1 ≤ c.p.S.r h) (hN : 0 < N)
    (hNr : (N : ℝ) ≤ c.p.S.r h)
    (hA : c.aRad h = 262 * Real.sqrt d * (N : ℝ) * c.p.S.r h)
    (hbig : c.aRad h + 3 * c.bRad h + 1 / 2 < T / 2)
    (hwit : ∀ x ∈ c.failureSites h, ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧ F w)
    (hcap : ¬ ∃ W : Finset (Fin d → ℤ), W.card = N ∧
      (∀ w ∈ W, latticePoint w ∈ cube (latticePoint z) (59 * T)) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        65 * c.p.S.r h ≤ dist (latticePoint w) (latticePoint w')) ∧ ∀ w ∈ W, F w)
    (hS : c.IsRawSites h S) (hmeet : (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty) :
    (∀ x ∈ S, ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧ F w ∧
        latticePoint w ∈ cube (latticePoint z) (59 * T)) ∧
      ∃ δ < c.aRad h, ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
        vecEuclideanNorm (y - y') ≤ δ := by
  classical
  have hb : 0 < c.bRad h := bRad_pos c hd h (by linarith only [hr])
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hA0 : 0 ≤ c.aRad h := by
    rw [hA]
    have : 0 ≤ c.p.S.r h := by linarith only [hr]
    positivity
  have hT : 0 < T := by linarith only [hbig, hb, hA0]
  let G : (Fin d → ℤ) → Prop := fun w =>
    latticePoint w ∈ cube (latticePoint z) (59 * T) ∧ F w
  obtain ⟨V, hVN, _, hVcov⟩ := exists_maximal_separated G (ρ := 65 * c.p.S.r h)
    (by linarith only [hr]) (N := N) (by
      rintro ⟨W, hW, hsep, hG⟩
      exact hcap ⟨W, hW, fun w hw => (hG w hw).1, hsep, fun w hw => (hG w hw).2⟩)
  let σ : ℝ := Real.sqrt d * (65 * c.p.S.r h + 1 / 2)
  let ϱ : ℝ := σ + c.bRad h
  have hσ : 0 ≤ σ := by
    have : 0 ≤ c.p.S.r h := by linarith only [hr]
    positivity
  have hϱ : 0 ≤ ϱ := add_nonneg hσ hb.le
  -- `x` is witnessed inside `z + 59T□₀`
  let Inside : Vec d → Prop := fun x => ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧ F w ∧
    latticePoint w ∈ cube (latticePoint z) (59 * T)
  have hnear : ∀ x, Inside x → ∃ v ∈ V, vecEuclideanNorm (x - latticePoint v) ≤ σ := by
    rintro x ⟨w, hwx, hFw, hwc⟩
    obtain ⟨v, hv, hwv⟩ := hVcov w ⟨hwc, hFw⟩
    refine ⟨v, hv, (euclidean_le_sqrt_mul_dist _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hs.le)⟩
    have htri := dist_triangle x (latticePoint w) (latticePoint v)
    rw [dist_comm x (latticePoint w)] at htri
    linarith only [htri, hwx, hwv]
  choose! v hvV hv using hnear
  -- the bound `2ϱ(N - 1) < A_h`
  have hstrict : 2 * ϱ * ((N : ℝ) - 1) < c.aRad h := by
    have he : ϱ = Real.sqrt d * (131 * c.p.S.r h + 1 / 2) := by
      dsimp only [ϱ, σ, RepairCtx.bRad]
      ring
    have hkey : (262 * c.p.S.r h + 1) * ((N : ℝ) - 1) < 262 * (N : ℝ) * c.p.S.r h := by
      linarith only [hNr, hr]
    have hh := mul_lt_mul_of_pos_left hkey hs
    rw [hA, he]
    calc
      _ = Real.sqrt d * ((262 * c.p.S.r h + 1) * ((N : ℝ) - 1)) := by ring
      _ < _ := hh
      _ = _ := by ring
  have hVN' : (V.card : ℝ) - 1 ≤ (N : ℝ) - 1 - 1 := by
    have h : (V.card : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hVN
    linarith only [h]
  let Rin : Vec d → Vec d → Prop := fun a a' => SiteAdj c h a a' ∧ Inside a ∧ Inside a'
  -- balls of the two ends of a chain of inside sites
  have hspan : ∀ x x', Inside x → Inside x' → Relation.ReflTransGen Rin x x' →
      ∀ y y', vecEuclideanNorm (y - x) ≤ c.bRad h → vecEuclideanNorm (y' - x') ≤ c.bRad h →
        vecEuclideanNorm (y - y') ≤ 2 * ϱ * ((N : ℝ) - 1) := by
    intro x x' hx hx' hchain y y' hy hy'
    have hV : Relation.ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧
        vecEuclideanNorm (latticePoint a - latticePoint b) ≤ 2 * ϱ) (v x) (v x') := by
      refine Relation.ReflTransGen.lift v (fun a a' haa => ?_) x x' hchain
      refine ⟨hvV a haa.2.1, hvV a' haa.2.2, ?_⟩
      have h₁ := norm_sub_triangle (latticePoint (v a)) a (latticePoint (v a'))
      have h₂ := norm_sub_triangle a a' (latticePoint (v a'))
      rw [vecEuclideanNorm_sub_comm (latticePoint (v a)) a] at h₁
      have h₃ := haa.1.2.2
      dsimp only [ϱ]
      linarith only [h₁, h₂, h₃, hv a haa.2.1, hv a' haa.2.2]
    have hmid := chain_dist_le (c := latticePoint) hϱ (hvV x hx) hV
    have hcard : 2 * ϱ * ((V.card : ℝ) - 1) ≤ 2 * ϱ * ((N : ℝ) - 1 - 1) :=
      mul_le_mul_of_nonneg_left hVN' (by positivity)
    have h₁ := norm_sub_triangle y (latticePoint (v x)) y'
    have h₂ := norm_sub_triangle (latticePoint (v x)) (latticePoint (v x')) y'
    have h₃ := norm_sub_triangle y x (latticePoint (v x))
    have h₄ := norm_sub_triangle (latticePoint (v x')) x' y'
    rw [vecEuclideanNorm_sub_comm (latticePoint (v x')) x',
      vecEuclideanNorm_sub_comm x' y'] at h₄
    have hend : 2 * ϱ * ((N : ℝ) - 1 - 1) + ϱ + ϱ = 2 * ϱ * ((N : ℝ) - 1) := by ring
    dsimp only [ϱ] at hmid hcard hend ⊢
    linarith only [h₁, h₂, h₃, h₄, hy, hy', hv x hx, hv x' hx', hmid, hcard, hend]
  -- a first site meeting the central cube
  obtain ⟨q, hq, hqc⟩ := hmeet
  obtain ⟨x₀, hx₀, hqx⟩ := mem_iUnion₂.mp hq
  have hqx' : vecEuclideanNorm (q - x₀) < c.bRad h := hqx
  have hqz : dist q (latticePoint z) < 58 * T / 2 :=
    (mem_cube_iff_dist (by linarith only [hT])).mp hqc
  have hinside : ∀ x ∈ c.failureSites h, dist x (latticePoint z) < 29 * T + c.aRad h +
      2 * c.bRad h → Inside x := by
    intro x hx hxz
    obtain ⟨w, hw, hFw⟩ := hwit x hx
    refine ⟨w, hw, hFw, (mem_cube_iff_dist (by linarith only [hT])).mpr ?_⟩
    have htri := dist_triangle (latticePoint w) x (latticePoint z)
    linarith only [htri, hw, hxz, hbig, hb]
  have hx₀i : Inside x₀ := by
    refine hinside x₀ (IsRawSites.subset hS hx₀) ?_
    have htri := dist_triangle x₀ q (latticePoint z)
    rw [dist_comm x₀ q] at htri
    linarith only [htri, hqz, dist_le_euclidean q x₀, hqx', hA0, hb]
  have hall : ∀ x, Relation.ReflTransGen (SiteAdj c h) x₀ x →
      Relation.ReflTransGen Rin x₀ x ∧ Inside x := by
    intro x hx
    induction hx with
    | refl => exact ⟨Relation.ReflTransGen.refl, hx₀i⟩
    | @tail a a' _ haa ih =>
      have ha' : Inside a' := by
        have hzero : vecEuclideanNorm (a - a) ≤ c.bRad h := by
          rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
          exact hb.le
        have hspan' := hspan a x₀ ih.2 hx₀i
          (by
            refine Relation.ReflTransGen.mono (fun u v huv => ?_) _ _
              (Relation.ReflTransGen.swap _ _ ih.1)
            exact ⟨huv.1.symm, huv.2.2, huv.2.1⟩)
          a q hzero hqx'.le
        refine hinside a' haa.2.1 ?_
        have htri := dist_triangle a' a (latticePoint z)
        have htri' := dist_triangle a q (latticePoint z)
        have h₁ := dist_le_euclidean a' a
        rw [vecEuclideanNorm_sub_comm] at h₁
        have h₂ := haa.2.2
        linarith only [htri, htri', h₁, h₂, dist_le_euclidean a q, hspan', hstrict, hqz]
      exact ⟨ih.1.tail ⟨haa, ih.2, ha'⟩, ha'⟩
  have hSreach := IsRawSites.eq_reach hS hx₀
  have hmem : ∀ x ∈ S, Relation.ReflTransGen Rin x₀ x ∧ Inside x := fun x hx =>
    hall x (by rw [hSreach] at hx; exact hx)
  refine ⟨fun x hx => (hmem x hx).2, 2 * ϱ * ((N : ℝ) - 1), hstrict, fun y hy y' hy' => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  obtain ⟨x', hx', hyx'⟩ := mem_iUnion₂.mp hy'
  have hrev : Relation.ReflTransGen Rin x x₀ := by
    refine Relation.ReflTransGen.mono (fun u v huv => ?_) _ _
      (Relation.ReflTransGen.swap _ _ (hmem x hx).1)
    exact ⟨huv.1.symm, huv.2.2, huv.2.1⟩
  exact hspan x x' (hmem x hx).2 (hmem x' hx').2 (hrev.trans (hmem x' hx').1) y y'
    (show vecEuclideanNorm (y - x) < c.bRad h from hyx).le
    (show vecEuclideanNorm (y' - x') < c.bRad h from hyx').le

/-- **(R3)** for one date, from the witnesses, the cap and the scale comparisons. -/
theorem raw_clusters_capped {c : RepairCtx d} {h N : ℕ} {z : Fin d → ℤ} {T : ℝ}
    {F : (Fin d → ℤ) → Prop} (hd : 0 < d) (hr : 1 ≤ c.p.S.r h) (hN : 0 < N)
    (hNr : (N : ℝ) ≤ c.p.S.r h)
    (hA : c.aRad h = 262 * Real.sqrt d * (N : ℝ) * c.p.S.r h)
    (hbig : c.aRad h + 3 * c.bRad h + 1 / 2 < T / 2)
    (hwit : ∀ x ∈ c.failureSites h, ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧ F w)
    (hcap : ¬ ∃ W : Finset (Fin d → ℤ), W.card = N ∧
      (∀ w ∈ W, latticePoint w ∈ cube (latticePoint z) (59 * T)) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        65 * c.p.S.r h ≤ dist (latticePoint w) (latticePoint w')) ∧ ∀ w ∈ W, F w) :
    (∀ S, c.IsRawSites h S → (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty →
      ∃ δ < c.aRad h, ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
        vecEuclideanNorm (y - y') ≤ δ) ∧
    {S | c.IsRawSites h S ∧
      (c.clusterSet h S ∩ cube (latticePoint z) (58 * T)).Nonempty}.encard < N := by
  classical
  refine ⟨fun S hS hm => (cluster_inside hd hr hN hNr hA hbig hwit hcap hS hm).2, ?_⟩
  by_contra! hlarge
  obtain ⟨U, hUsub, hU⟩ := exists_subset_encard_eq hlarge
  have hUfin : U.Finite := finite_of_encard_eq_coe hU
  have hget : ∀ S ∈ U, ∃ (x : Vec d) (w : Fin d → ℤ), x ∈ S ∧ dist (latticePoint w) x ≤ 1 / 2 ∧
      F w ∧ latticePoint w ∈ cube (latticePoint z) (59 * T) := by
    intro S hSU
    obtain ⟨hS, hm⟩ := hUsub hSU
    obtain ⟨x, hx⟩ := IsRawSites.nonempty hS
    obtain ⟨w, hw⟩ := (cluster_inside hd hr hN hNr hA hbig hwit hcap hS hm).1 x hx
    exact ⟨x, w, hx, hw⟩
  choose! x w hxw using hget
  have hsep : ∀ S ∈ U, ∀ S' ∈ U, S ≠ S' →
      131 * c.p.S.r h ≤ dist (latticePoint (w S)) (latticePoint (w S')) := fun S hS S' hS' hne =>
    witness_separation hd hr (hUsub hS).1 (hUsub hS').1 hne (hxw S hS).1 (hxw S' hS').1
      (hxw S hS).2.1 (hxw S' hS').2.1
  have hinj : Set.InjOn w U := by
    intro S hS S' hS' he
    by_contra hne
    have h' := hsep S hS S' hS' hne
    rw [he, dist_self] at h'
    linarith only [h', hr]
  apply hcap
  refine ⟨hUfin.toFinset.image w, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (by rwa [hUfin.coe_toFinset]),
      ← ncard_eq_toFinset_card U hUfin, ncard_def, hU, ENat.toNat_natCast]
  · intro v hv
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
    exact (hxw S (hUfin.mem_toFinset.mp hS)).2.2.2
  · intro u hu v hv hne
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hv
    have h' := hsep S (hUfin.mem_toFinset.mp hS) S' (hUfin.mem_toFinset.mp hS')
      (fun he => hne (congrArg w he))
    exact le_trans (by linarith only [hr]) h'
  · intro v hv
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
    exact (hxw S (hUfin.mem_toFinset.mp hS)).2.2.1

end IsotropicDrift.Construction.UpdateRecords

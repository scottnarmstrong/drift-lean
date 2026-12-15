/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RepairBasics
import IsotropicDrift.Frozen.Defs.LatticePoint
import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.Round

/-! # Fewer than `N_{h+8}` owners of one date (Section 12)

The cap event `𝒞_{n+1}(z)` bounds the number of records of a date `h` whose raw clusters come
close to the cube of the site `z`: the nearest lattice points of one failure site in each of them
are `65 r_h`-separated sites of the failure event `F_h`. -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem rawSites_subset (c : RepairCtx d) {h : ℕ} {S : Set (Vec d)}
    (hS : c.IsRawSites h S) : S ⊆ c.failureSites h := by
  obtain ⟨x, hx, rfl⟩ := hS
  intro z hz
  change Relation.ReflTransGen _ x z at hz
  cases hz with
  | refl => exact hx
  | tail _ hy => exact hy.2.1

private theorem rawSites_eq_of_mem (c : RepairCtx d) {h : ℕ} {S : Set (Vec d)}
    (hS : c.IsRawSites h S) {x : Vec d} (hx : x ∈ S) :
    S = {y | Relation.ReflTransGen
      (fun a a' => a ∈ c.failureSites h ∧ a' ∈ c.failureSites h ∧
        vecEuclideanNorm (a - a') < 2 * c.bRad h) x y} := by
  obtain ⟨x₀, hx₀, rfl⟩ := hS
  set R : Vec d → Vec d → Prop := fun a a' => a ∈ c.failureSites h ∧ a' ∈ c.failureSites h ∧
    vecEuclideanNorm (a - a') < 2 * c.bRad h with hR
  have hsymm : Std.Symm R := ⟨fun a b hab => by
    refine ⟨hab.2.1, hab.1, ?_⟩
    rw [vecEuclideanNorm_sub_comm]
    exact hab.2.2⟩
  have hx' : Relation.ReflTransGen R x₀ x := hx
  have hback : Relation.ReflTransGen R x x₀ := Relation.ReflTransGen.stdSymm.symm _ _ hx'
  ext y
  exact ⟨fun hy => hback.trans hy, fun hy => hx'.trans hy⟩

/-- Distinct raw clusters of one date have sites at distance at least `2 b_h` (Section 12). -/
theorem rawSites_separated (c : RepairCtx d) {h : ℕ} {S S' : Set (Vec d)}
    (hS : c.IsRawSites h S) (hS' : c.IsRawSites h S') (hne : S ≠ S') {x x' : Vec d}
    (hx : x ∈ S) (hx' : x' ∈ S') :
    2 * c.bRad h ≤ vecEuclideanNorm (x - x') := by
  by_contra! hlt
  have hstep : x' ∈ S := by
    rw [rawSites_eq_of_mem c hS hx]
    exact Relation.ReflTransGen.single
      ⟨rawSites_subset c hS hx, rawSites_subset c hS' hx', hlt⟩
  exact hne ((rawSites_eq_of_mem c hS hstep).trans (rawSites_eq_of_mem c hS' hx').symm)

private theorem one_le_radius (p : ConstructionParams d) (n : ℕ) : 1 ≤ p.S.r n := by
  unfold ScaleParameters.r
  exact one_le_pow₀ (by norm_num)

/-- A failure site whose nearest lattice point is `w` makes the failure event `F_h(w)` occur
(Section 12). -/
theorem failure_of_failureSite_near {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {ω : Realization d} {h : ℕ} {x : Vec d} {w : Fin d → ℤ}
    (hx : x ∈ (RepairCtx.ofRun p (good p kit run) run ω).failureSites h)
    (hw : ∀ i, |x i - (w i : ℝ)| ≤ 1 / 2)
    (hroot : ∀ D ∈ holes p (run.state h ω).labels,
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
        1.01 * D.rootRadius + 1 / 2 < p.S.r h) :
    failure p run h (good p kit run h) w ω := by
  rcases hx with ⟨v, rfl, hv⟩ | ⟨D, hD, rfl, _, y, hy, hρ⟩
  · refine Or.inl ?_
    have hvw : v = w := by
      funext i
      have hi : |((v i - w i : ℤ) : ℝ)| ≤ 1 / 2 := by
        simpa only [latticePoint, Int.cast_sub] using hw i
      have hlt : |v i - w i| < 1 := by
        have : |((v i - w i : ℤ) : ℝ)| < 1 := hi.trans_lt (by norm_num)
        exact_mod_cast this
      have := Int.abs_lt_one_iff.mp hlt
      omega
    exact hvw ▸ hv
  · refine Or.inr ⟨y, ?_, hρ⟩
    obtain ⟨hsub, hsmall⟩ := hroot D hD
    have hyr : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hsub hy
    intro i _
    have hcoord : |y i - D.rootCenter i| ≤ vecEuclideanNorm (y - D.rootCenter) := by
      have h1 := norm_le_pi_norm (y - D.rootCenter) i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (norm_le_vecEuclideanNorm _)
    have htri : |y i - (w i : ℝ)| ≤ |y i - D.rootCenter i| + |D.rootCenter i - (w i : ℝ)| :=
      abs_sub_le _ _ _
    have hfin : |y i - (w i : ℝ)| < p.S.r h := by
      linarith only [htri, hcoord, hyr, hw i, hsmall]
    have h2 := abs_lt.mp hfin
    change y i ∈ Ioo (latticePoint w i - 2 * p.S.r h / 2) (latticePoint w i + 2 * p.S.r h / 2)
    simp only [latticePoint, mem_Ioo]
    constructor <;> linarith only [h2.1, h2.2]

/-- Lattice points close to separated sites stay `65 r_h`-separated (Section 12). -/
theorem lattice_separated_of_sites (p : ConstructionParams d) (hd : 0 < d) (h : ℕ)
    {x x' : Vec d} {w w' : Fin d → ℤ}
    (hsep : 2 * (66 * Real.sqrt d * p.S.r h) ≤ vecEuclideanNorm (x - x'))
    (hw : ∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) (hw' : ∀ i, |x' i - (w' i : ℝ)| ≤ 1 / 2) :
    65 * p.S.r h ≤ dist (latticePoint w) (latticePoint w') := by
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hr := one_le_radius p h
  have hsup : 132 * p.S.r h ≤ ‖x - x'‖ := by
    have h1 := hsep.trans (vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - x'))
    exact le_of_mul_le_mul_left (by linarith only [h1]) hs
  have htri : ‖x - x'‖ ≤ dist (latticePoint w) (latticePoint w') + 1 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have hd1 : |(w i : ℝ) - (w' i : ℝ)| ≤ dist (latticePoint w) (latticePoint w') := by
      have := dist_le_pi_dist (latticePoint w) (latticePoint w') i
      simpa only [latticePoint, Real.dist_eq] using this
    have h1 := abs_sub_le (x i) (w i : ℝ) (x' i)
    have h2 := abs_sub_le (w i : ℝ) (w' i : ℝ) (x' i)
    rw [abs_sub_comm (w' i : ℝ) (x' i)] at h2
    linarith only [h1, h2, hd1, hw i, hw' i]
  linarith only [hsup, htri, hr]

/-- Step 1(d) at Section 12, one date. On `𝒢_{n+1}(z)` (through its cap clause), fewer than `N_{h+8}`
records of date `h` have a failure site whose nearest lattice point lies in `z + 59T□₀`. -/
theorem encard_owners_of_date_lt {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {ω : Realization d} (hd : 0 < d) {n h : ℕ} (hh : h < n + 1) (h9 : n + 1 ≤ h + 9)
    {z : Fin d → ℤ}
    (hcap : capEvent p run (n + 1) (fun j (_hj : j < n + 1) => good p kit run j) z ω)
    (hroot : ∀ D ∈ holes p (run.state h ω).labels,
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
        1.01 * D.rootRadius + 1 / 2 < p.S.r h)
    {Q : Set (Record d)}
    (hQ : ∀ q ∈ Q, q.date = h ∧
      (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites h (q.sites : Set (Vec d)) ∧
      ∃ x ∈ q.sites, ∃ w : Fin d → ℤ, (∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) ∧
        latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1))) :
    Q.encard < (p.S.capN (h + 8) : ℕ∞) := by
  classical
  by_contra! hle
  obtain ⟨Q', hQ', hcard⟩ := exists_subset_encard_eq hle
  have hfin : Q'.Finite := finite_of_encard_eq_coe hcard
  have hdata : ∀ q : Q', ∃ x ∈ (q : Record d).sites, ∃ w : Fin d → ℤ,
      (∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) ∧
        latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1)) :=
    fun q => (hQ q (hQ' q.2)).2.2
  choose x hx w hw hwz using hdata
  have hsep : ∀ q q' : Q', q ≠ q' →
      65 * p.S.r h ≤ dist (latticePoint (w q)) (latticePoint (w q')) := by
    intro q q' hne
    have h1 := hQ q (hQ' q.2)
    have h2 := hQ q' (hQ' q'.2)
    have hsites : ((q : Record d).sites : Set (Vec d)) ≠ ((q' : Record d).sites : Set (Vec d)) := by
      intro he
      apply hne
      apply Subtype.ext
      have hs : (q : Record d).sites = (q' : Record d).sites := Finset.coe_injective he
      have hdate : (q : Record d).date = (q' : Record d).date := h1.1.trans h2.1.symm
      cases hq : (q : Record d)
      cases hq' : (q' : Record d)
      rw [hq, hq'] at hs hdate
      simp only at hs hdate
      rw [hs, hdate]
    exact lattice_separated_of_sites p hd h
      (rawSites_separated _ h1.2.1 h2.2.1 hsites (hx q) (hx q')) (hw q) (hw q')
  have hr : 0 < p.S.r h := zero_lt_one.trans_le (one_le_radius p h)
  have hinj : Function.Injective w := by
    intro q q' he
    by_contra hne
    have h1 := hsep q q' hne
    rw [he, dist_self] at h1
    linarith only [h1, hr]
  have : Fintype Q' := hfin.fintype
  refine hcap h hh h9 ⟨Finset.univ.image w, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [encard_eq_coe_toFinset_card] at hcard
    rw [← toFinset_card]
    exact_mod_cast hcard
  · intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact hwz q
  · intro v hv v' hv' hne
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hv'
    exact hsep q q' (fun he => hne (he ▸ rfl))
  · intro v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hQ q (hQ' q.2)
    exact failure_of_failureSite_near
      (rawSites_subset _ h1.2.1 (hx q)) (hw q) hroot

private theorem capN_mono {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (S : ScaleParameters K α) (hm : Monotone S.m) : Monotone S.capN := by
  intro i j hij
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  have hτ : 0 ≤ K.tau α := by
    unfold DimensionalConstants.tau
    have := K.gammaA_pos
    have : 0 < α - 1 := by linarith only [hα]
    positivity
  have hsharp : 0 ≤ K.cSharp α := by
    have h1 := K.two_le_cShell
    have h2 := K.rSep_ge
    have hlog : 0 ≤ Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
      Real.logb_nonneg (by norm_num) (by linarith only [h1, h2, hc])
    unfold DimensionalConstants.cSharp
    positivity
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hm (Nat.succ_le_succ hij)) hsharp)

/-- Step 1(d) at Section 12, all dates. Fewer than `9 N` records, `N = N_{n+8}`, of the dates
`n - 8, …, n` have a failure site whose nearest lattice point lies in `z + 59T□₀`. -/
theorem encard_owners_le {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {ω : Realization d} (hd : 0 < d) (hm : Monotone p.S.m) {n : ℕ} {z : Fin d → ℤ}
    (hcap : capEvent p run (n + 1) (fun j (_hj : j < n + 1) => good p kit run j) z ω)
    (hroot : ∀ h ≤ n, ∀ D ∈ holes p (run.state h ω).labels,
      D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) ∧
        1.01 * D.rootRadius + 1 / 2 < p.S.r h)
    {Q : Set (Record d)}
    (hQ : ∀ q ∈ Q, q.date ≤ n ∧ n + 1 ≤ q.date + 9 ∧
      (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites q.date (q.sites : Set (Vec d)) ∧
      ∃ x ∈ q.sites, ∃ w : Fin d → ℤ, (∀ i, |x i - (w i : ℝ)| ≤ 1 / 2) ∧
        latticePoint w ∈ cube (latticePoint z) (59 * p.S.r (n + 1))) :
    Q.encard ≤ ((9 * p.S.capN (n + 8) : ℕ) : ℕ∞) := by
  classical
  have hcover : Q ⊆ ⋃ h ∈ Finset.Icc (n - 8) n, {q ∈ Q | q.date = h} := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := hQ q hq
    exact mem_iUnion₂.mpr ⟨q.date, Finset.mem_Icc.mpr ⟨by omega, h1⟩, hq, rfl⟩
  have hdate : ∀ h ∈ Finset.Icc (n - 8) n,
      {q ∈ Q | q.date = h}.encard ≤ (p.S.capN (n + 8) : ℕ∞) := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    by_cases h9 : n + 1 ≤ h + 9
    · have hlt := encard_owners_of_date_lt (Q := {q ∈ Q | q.date = h}) hd
        (Nat.lt_succ_of_le hh'.2) h9 hcap (hroot h hh'.2) (by
          rintro q ⟨hq, rfl⟩
          obtain ⟨_, _, h3, h4⟩ := hQ q hq
          exact ⟨rfl, h3, h4⟩)
      exact hlt.le.trans (by
        exact_mod_cast capN_mono p.S.one_lt_alpha p.S hm
          (show h + 8 ≤ n + 8 by omega))
    · have hempty : {q ∈ Q | q.date = h} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro q ⟨hq, rfl⟩
        exact h9 (hQ q hq).2.1
      rw [hempty, encard_empty]
      exact zero_le
  refine (encard_le_encard hcover).trans ?_
  refine (Finset.set_encard_biUnion_le _ _).trans ?_
  refine (Finset.sum_le_sum hdate).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  have hcard : (Finset.Icc (n - 8) n).card ≤ 9 := by
    rw [Nat.card_Icc]
    omega
  exact mul_le_mul_left (by exact_mod_cast hcard) _

end IsotropicDrift.Construction

end

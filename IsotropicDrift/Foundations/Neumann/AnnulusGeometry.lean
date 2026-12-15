/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.ConvexDomain
public import PDEFoundation.Ambient.Basis
public import PDEFoundation.Geometry.C1BoundaryBall
public import PDEFoundation.Ambient.HilbertVec
public import PDEFoundation.Geometry.ConvexSegment
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Round annuli and their star-shaped caps

A finite cover of the unit sphere produces the angular cover of each round
shell. Its caps are star-shaped about small open cores, as used in manuscript
Section 7 of an earlier version.
-/

@[expose] public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- The open round annulus of the stated center and inner and outer radii. -/
def roundAnnulus (z : Vec d) (a b : ℝ) : Set (Vec d) :=
  {x | a < vecEuclideanNorm (x - z) ∧ vecEuclideanNorm (x - z) < b}

/-- Round annuli are open. -/
theorem isOpen_roundAnnulus (z : Vec d) (a b : ℝ) :
    IsOpen (roundAnnulus z a b) :=
  isOpen_Ioo.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- A round annulus with positive outer radius is contained in the outer ball. -/
theorem roundAnnulus_subset_ball (z : Vec d) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    roundAnnulus z a b ⊆ euclideanBall z b :=
  fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hb).2 hx.2

/-- The strict radial definition is the open outer ball with the closed
inner ball removed. -/
theorem roundAnnulus_eq_ball_sdiff_closedBall (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    roundAnnulus z a b = euclideanBall z b \ euclideanClosedBall z a := by
  ext x
  simp only [roundAnnulus, mem_ofPred_eq, mem_sdiff,
    mem_euclideanBall_iff_vecEuclideanNorm_lt hb,
    mem_euclideanClosedBall_iff_vecEuclideanNorm_le ha, not_le]
  exact and_comm

private def unitDirections (d : ℕ) : Set (Vec d) :=
  {x | vecEuclideanNorm x = 1}

private theorem isCompact_unitDirections : IsCompact (unitDirections d) := by
  refine (isCompact_euclideanClosedBall (0 : Vec d) (R := 1) zero_le_one).of_isClosed_subset
    (isClosed_singleton.preimage continuous_vecEuclideanNorm) ?_
  intro x hx
  change vecNormSq (x - 0) ≤ (1 : ℝ) ^ 2
  rw [sub_zero, ← vecEuclideanNorm_sq, show vecEuclideanNorm x = 1 from hx]

private theorem isPreconnected_unitDirections (hd : 2 ≤ d) :
    IsPreconnected (unitDirections d) := by
  let E := HilbertVec d
  have hdim : Module.finrank ℝ E = d := by
    rw [(WithLp.linearEquiv 2 ℝ (Vec d)).finrank_eq]
    simp [Vec]
  have hRank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hdim]
    exact_mod_cast hd
  have hs := isPreconnected_sphere hRank (0 : E) 1
  have heq : Set.image HilbertVec.toVec (Metric.sphere (0 : E) 1) = unitDirections d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Metric.mem_sphere, dist_zero_right, HilbertVec.norm_eq_vecEuclideanNorm, unitDirections, mem_ofPred_eq]
        using hy
    · intro hx
      refine ⟨x.toHilbertVec, ?_, HilbertVec.toVec_toHilbertVec _⟩
      simpa only [Metric.mem_sphere, dist_zero_right, HilbertVec.norm_eq_vecEuclideanNorm,
        HilbertVec.toVec_toHilbertVec, unitDirections, mem_ofPred_eq] using hx
  rw [← heq]
  exact hs.image _ (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).continuousOn

private theorem smul_inv_norm_mem_unitDirections {x : Vec d} (hx : 0 < vecEuclideanNorm x) :
    (vecEuclideanNorm x)⁻¹ • x ∈ unitDirections d := by
  change vecEuclideanNorm ((vecEuclideanNorm x)⁻¹ • x) = 1
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

/-- A positive-radius round shell is preconnected in dimension at least two. -/
theorem isPreconnected_roundAnnulus (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) :
    IsPreconnected (roundAnnulus z a b) := by
  let F : ℝ × Vec d → Vec d := fun q => z + q.1 • q.2
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have heq : Set.image F (Ioo a b ×ˢ unitDirections d) = roundAnnulus z a b := by
    ext x
    constructor
    · rintro ⟨⟨r,n⟩, ⟨hr,hn⟩, rfl⟩
      change a < vecEuclideanNorm (z + r • n - z) ∧ vecEuclideanNorm (z + r • n - z) < b
      rw [add_sub_cancel_left, vecEuclideanNorm_smul,
        abs_of_pos (ha.trans_lt hr.1), show vecEuclideanNorm n = 1 from hn, mul_one]
      exact hr
    · intro hx
      let y := x - z
      have hy : 0 < vecEuclideanNorm y := ha.trans_lt hx.1
      refine ⟨(vecEuclideanNorm y, (vecEuclideanNorm y)⁻¹ • y),
        ⟨hx, smul_inv_norm_mem_unitDirections hy⟩, ?_⟩
      change z + vecEuclideanNorm y • ((vecEuclideanNorm y)⁻¹ • y) = x
      rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, add_sub_cancel]
  rw [← heq]
  exact (isPreconnected_Ioo.prod (isPreconnected_unitDirections hd)).image F hF.continuousOn

private theorem continuous_dot_right (n : Vec d) :
    Continuous (fun x => vecDot x n) := by
  unfold vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem dot_add_left (x y n : Vec d) :
    vecDot (x + y) n = vecDot x n + vecDot y n := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_smul_left (r : ℝ) (x n : Vec d) :
    vecDot (r • x) n = r * vecDot x n := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private def cap (a b k : ℝ) (n : Vec d) : Set (Vec d) :=
  roundAnnulus 0 a b ∩ {x | k * vecEuclideanNorm x < vecDot x n}

private theorem isOpen_cap (a b k : ℝ) (n : Vec d) : IsOpen (cap a b k n) :=
  (isOpen_roundAnnulus 0 a b).inter
    (isOpen_lt (continuous_const.mul continuous_vecEuclideanNorm) (continuous_dot_right n))

private theorem cap_has_core {a b m k : ℝ}
    (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hk : k < 1) (hak : a < m * k)
    {n : Vec d} (hn : n ∈ unitDirections d) :
    ∃ B : Set (Vec d), IsOpen B ∧ B.Nonempty ∧ B ⊆ cap a b k n ∧
      ∀ x ∈ cap a b k n, ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t y ∈ cap a b k n := by
  have hm := ha.trans_lt ham
  have hk₀ : 0 ≤ k := nonneg_of_mul_nonneg_right (ha.trans hak.le) hm
  let c := m • n
  let ε := m * k - a
  have hε : 0 < ε := sub_pos.mpr hak
  have hNormN : vecEuclideanNorm n = 1 := hn
  have hNormC : vecEuclideanNorm c = m := by
    rw [vecEuclideanNorm_smul, abs_of_pos hm, hNormN, mul_one]
  have hDotC : vecDot c n = m := by
    rw [dot_smul_left]
    change m * vecNormSq n = m
    rw [← vecEuclideanNorm_sq, hNormN]
    ring
  have hc : c ∈ cap a b k n := by
    change (a < vecEuclideanNorm (c - 0) ∧ vecEuclideanNorm (c - 0) < b) ∧
      k * vecEuclideanNorm c < vecDot c n
    rw [sub_zero, hNormC, hDotC]
    exact ⟨⟨ham,hmb⟩, mul_lt_of_lt_one_left hm hk⟩
  let B := cap a b k n ∩ euclideanBall c ε
  refine ⟨B, (isOpen_cap a b k n).inter (isOpen_euclideanBall c ε),
    ⟨c, hc, center_mem_euclideanBall c hε⟩, inter_subset_left, ?_⟩
  intro x hx y hy t ht
  change (a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < b) ∧
    k * vecEuclideanNorm x < vecDot x n at hx
  rw [sub_zero] at hx
  have hX : 0 < vecEuclideanNorm x := ha.trans_lt hx.1.1
  let w := (vecEuclideanNorm x)⁻¹ • x
  have hw : vecEuclideanNorm w = 1 := smul_inv_norm_mem_unitDirections hX
  have hdotX : vecDot x w = vecEuclideanNorm x := by
    rw [vecDot_comm, dot_smul_left]
    change (vecEuclideanNorm x)⁻¹ * vecNormSq x = vecEuclideanNorm x
    rw [← vecEuclideanNorm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul]
  have hdotW : k < vecDot n w := by
    rw [vecDot_comm, dot_smul_left, ← div_eq_inv_mul]
    exact (lt_div_iff₀ hX).2 hx.2
  have hdotY : a < vecDot y w := by
    have h1 := mul_lt_mul_of_pos_left hdotW hm
    have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hε).1 hy.2
    have h3 : vecDot (c - y) w ≤ vecEuclideanNorm (y - c) := by
      calc
        _ ≤ |vecDot (c - y) w| := le_abs_self _
        _ ≤ _ := by
          simpa only [hw, mul_one, vecEuclideanNorm_sub_comm c y] using
            abs_vecDot_le_vecEuclideanNorm_mul (c - y) w
    have h4 : vecDot (c - y) w + vecDot y w = m * vecDot n w := by
      rw [← dot_add_left, sub_add_cancel, dot_smul_left]
    linarith only [h1, h2, h3, h4]
  let s := segmentBlend x t y
  have hDot (v : Vec d) : vecDot s v = (1 - t) * vecDot y v + t * vecDot x v := by
    rw [show s = segmentBlend x t y from rfl, segmentBlend_eq_smul_add, dot_add_left, dot_smul_left, dot_smul_left]
  have hTriangle : vecEuclideanNorm s ≤ (1 - t) * vecEuclideanNorm y + t * vecEuclideanNorm x := by
    rw [show s = segmentBlend x t y from rfl, segmentBlend_eq_smul_add]
    exact (vecEuclideanNorm_add_le _ _).trans_eq (by
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
        abs_of_nonneg ht.1])
  have hY : a < vecEuclideanNorm y ∧ vecEuclideanNorm y < b ∧
      k * vecEuclideanNorm y < vecDot y n := by
    have h := hy.1
    change (a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b) ∧
      k * vecEuclideanNorm y < vecDot y n at h
    rw [sub_zero] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hConvex {p q r : ℝ} (hp : p < r) (hq : q < r) :
      (1 - t) * p + t * q < r := by
    calc
      _ ≤ (1 - t) * max p q + t * max p q :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = max p q := by ring
      _ < r := max_lt hp hq
  change (a < vecEuclideanNorm (s - 0) ∧ vecEuclideanNorm (s - 0) < b) ∧
    k * vecEuclideanNorm s < vecDot s n
  rw [sub_zero]
  refine ⟨⟨?_, hTriangle.trans_lt (hConvex hY.2.1 hx.1.2)⟩, ?_⟩
  · have hlow := hConvex (neg_lt_neg hdotY) (neg_lt_neg hx.1.1)
    have hbnd := (le_abs_self (vecDot s w)).trans (abs_vecDot_le_vecEuclideanNorm_mul s w)
    rw [hw, mul_one, hDot, hdotX] at hbnd
    linarith only [hlow, hbnd]
  · rw [hDot]
    have hdiff := hConvex (sub_neg.mpr hY.2.2) (sub_neg.mpr hx.2)
    have hle := mul_le_mul_of_nonneg_left hTriangle hk₀
    linarith only [hdiff, hle]

/-- Positive inner and outer radii with strict separation give a nonempty annulus
in positive dimension. -/
theorem roundAnnulus_nonempty (hd : 0 < d) (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : (roundAnnulus z a b).Nonempty := by
  let m := (a + b) / 2
  let e := basisVec (⟨0, hd⟩ : Fin d)
  have hn : vecEuclideanNorm e = 1 := by
    simp [e, vecEuclideanNorm, vecNormSq_eq_sum_sq, basisVec_apply]
  have hm : 0 < m := by dsimp [m]; linarith
  refine ⟨z + m • e, ?_⟩
  change a < vecEuclideanNorm (z + m • e - z) ∧ vecEuclideanNorm (z + m • e - z) < b
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos hm, hn, mul_one]
  dsimp only [m]
  constructor <;> linarith

/-- A round shell centered at zero admits a finite cover by open pieces with
nonempty open cores that see every point of their piece along a segment. -/
theorem exists_annulus_cap_cover {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ N : ℕ, ∃ V B : Fin N → Set (Vec d),
      (⋃ i, V i) = roundAnnulus 0 a b ∧
      (∀ i, IsOpen (V i)) ∧
      (∀ i, IsOpen (B i) ∧ (B i).Nonempty ∧ B i ⊆ V i ∧
        ∀ x ∈ V i, ∀ y ∈ B i, ∀ t ∈ Icc (0 : ℝ) 1, segmentBlend x t y ∈ V i) := by
  classical
  let m := (a + b) / 2
  let k := (1 + a / m) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hm := ha.trans_lt ham
  have hmb : m < b := by dsimp [m]; linarith
  have hk : k < 1 := by
    have h : a / m < 1 := (div_lt_one hm).2 ham
    dsimp only [k]
    linarith
  have hak : a < m * k := by
    dsimp only [k]
    field_simp
    nlinarith only [ham, mul_pos hm (sub_pos.mpr ham)]
  let O (n : unitDirections d) := {x : Vec d | k * vecEuclideanNorm x < vecDot x n.1}
  have hO (n : unitDirections d) : IsOpen (O n) :=
    isOpen_lt (continuous_const.mul continuous_vecEuclideanNorm) (continuous_dot_right _)
  have hcover : unitDirections d ⊆ ⋃ n, O n := by
    intro x hx
    have hv : vecEuclideanNorm x = 1 := hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change k * vecEuclideanNorm x < vecNormSq x
    rw [← vecEuclideanNorm_sq, hv]
    simpa only [mul_one, one_pow] using hk
  obtain ⟨t, ht⟩ := isCompact_unitDirections.elim_finite_subcover O hO hcover
  let e : Fin t.card ≃ t := (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
  let V (i : Fin t.card) := cap a b k (e i).1.1
  have hUnion : (⋃ i, V i) = roundAnnulus 0 a b := by
    apply subset_antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    have hX : 0 < vecEuclideanNorm x := by
      have hx' : a < vecEuclideanNorm (x - 0) := hx.1
      rw [sub_zero] at hx'
      exact ha.trans_lt hx'
    let w := (vecEuclideanNorm x)⁻¹ • x
    have hw : w ∈ unitDirections d := smul_inv_norm_mem_unitDirections hX
    obtain ⟨n, hn, hnw⟩ := mem_iUnion₂.mp (ht hw)
    let j : t := ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨e.symm j, hx, ?_⟩
    change k * vecEuclideanNorm x < vecDot x (e (e.symm j)).1.1
    rw [e.apply_symm_apply]
    have hh : k * vecEuclideanNorm w < vecDot w n.1 := hnw
    have hv : vecEuclideanNorm w = 1 := hw
    rw [hv, mul_one] at hh
    change k < vecDot ((vecEuclideanNorm x)⁻¹ • x) n.1 at hh
    rw [dot_smul_left, ← div_eq_inv_mul] at hh
    exact (lt_div_iff₀ hX).1 hh
  have hcores (i : Fin t.card) := cap_has_core ha ham hmb hk hak (e i).1.2
  choose B hB using hcores
  exact ⟨t.card, V, B, hUnion, fun i => isOpen_cap a b k _, hB⟩

private theorem fderiv_sqDist_ne_zero {z x : Vec d} (hx : x ≠ z) :
    fderiv ℝ (fun y => euclideanSqDist y z) x ≠ 0 := by
  let f := fun y => euclideanSqDist y z
  intro hz
  have ha : HasDerivAt (fun t : ℝ => z + t • (x-z)) (x-z) 1 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id' (1 : ℝ)).smul_const (x-z)).const_add z
  have hf := ((contDiff_euclideanSqDist_left z).differentiable (by simp) x).hasFDerivAt
  have hx₁ : z + (1 : ℝ) • (x-z) = x := by simp
  have hh := hf.comp_hasDerivAt_of_eq 1 ha hx₁.symm
  have he : (fun t : ℝ => f (z + t • (x-z))) =
      fun t => t ^ 2 * vecNormSq (x-z) := by
    funext t
    change vecNormSq (z + t • (x-z) - z) = _
    rw [add_sub_cancel_left, vecNormSq_smul]
  have hh' : HasDerivAt (fun t : ℝ => t ^ 2 * vecNormSq (x-z))
      (2 * vecNormSq (x-z)) 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).mul (hasDerivAt_id' (1 : ℝ))).mul_const (vecNormSq (x-z)) using 1
    · funext t; simp only [Pi.mul_apply, pow_two]
    · ring
  change HasDerivAt (fun t : ℝ => f (z + t • (x-z))) (fderiv ℝ f x (x-z)) 1 at hh
  rw [he, show fderiv ℝ f x = 0 from hz, zero_apply] at hh
  have h0 := hh.unique hh'
  have hx₀ : vecNormSq (x-z) = 0 := by linarith
  exact hx (sub_eq_zero.mp (vecNormSq_eq_zero hx₀))

/-- With positive, distinct radii the round annulus has a smooth local defining
function on each of its two boundary components. -/
theorem hasC1Boundary_roundAnnulus (z : Vec d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    HasC1Boundary (roundAnnulus z a b) := by
  let ρ := fun x => vecEuclideanNorm (x - z)
  have hρ : Continuous ρ := continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  intro x hx
  rw [frontier, (isOpen_roundAnnulus z a b).interior_eq] at hx
  have hcl : closure (roundAnnulus z a b) ⊆ Set.preimage ρ (Icc a b) :=
    closure_minimal (fun _ hy => ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hρ)
  have hr := hcl hx.1
  have hsq (y : Vec d) : euclideanSqDist y z = ρ y ^ 2 :=
    (vecEuclideanNorm_sq _).symm
  have hD (y : Vec d) (hy : 0 < ρ y) : y ≠ z := by
    intro heq
    rw [heq] at hy
    have hzero : vecEuclideanNorm (z - z) = 0 :=
      vecEuclideanNorm_eq_zero_iff.mpr (sub_self _)
    exact hy.ne' hzero
  have hsm : ContDiff ℝ 1 (fun y => euclideanSqDist y z) :=
    (contDiff_euclideanSqDist_left z).of_le (by simp)
  by_cases hi : ρ x = a
  · let W := Set.preimage ρ (Ioo 0 b)
    refine ⟨W, isOpen_Ioo.preimage hρ, ⟨by rwa [hi], hi ▸ hab⟩,
      fun y => a ^ 2 - euclideanSqDist y z, contDiff_const.sub hsm, ?_, ?_⟩
    · intro y hy
      rw [fderiv_const_sub (a ^ 2), neg_ne_zero]
      exact fderiv_sqDist_ne_zero (hD y hy.1)
    · ext y
      change (a < ρ y ∧ ρ y < b) ∧ (0 < ρ y ∧ ρ y < b) ↔
        (0 < ρ y ∧ ρ y < b) ∧ a ^ 2 - euclideanSqDist y z < 0
      rw [hsq]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨h2, sub_neg.mpr ((sq_lt_sq₀ ha.le h2.1.le).mpr h1.1)⟩
      · exact ⟨⟨(sq_lt_sq₀ ha.le h1.1.le).mp (sub_neg.mp h2), h1.2⟩, h1⟩
  · have hxa : a < ρ x := lt_of_le_of_ne hr.1 (Ne.symm hi)
    let W := Set.preimage ρ (Ioi a)
    refine ⟨W, isOpen_Ioi.preimage hρ, hxa,
      fun y => euclideanSqDist y z - b ^ 2, hsm.sub contDiff_const, ?_, ?_⟩
    · intro y hy
      rw [fderiv_sub_const]
      exact fderiv_sqDist_ne_zero (hD y (ha.trans hy))
    · ext y
      change (a < ρ y ∧ ρ y < b) ∧ a < ρ y ↔ a < ρ y ∧ euclideanSqDist y z - b ^ 2 < 0
      rw [hsq]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨h2, sub_neg.mpr ((sq_lt_sq₀ (ha.trans h2).le (ha.trans hab).le).mpr h1.2)⟩
      · exact ⟨⟨h1, (sq_lt_sq₀ (ha.trans h1).le (ha.trans hab).le).mp (sub_neg.mp h2)⟩, h1⟩

end IsotropicDrift.Foundations.Neumann

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Mask
public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# The holes, the selection, `E'` and `f_0` near a set (Section 11)

Under `MaskAgree c c' W R n` and `RepairCtx.AgreeBelow c c' W^{(R)} n` with `R ≥ 1300 u_n`,
`u_n = √d N_{n+8} r_n`, the union of the holes, the selected holes meeting `W`, the set
`E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)` and the datum `f_0 = 1_{E'} e_n` agree on `W`. The passing condition
involves `Δb_n = b_{m_{n+1}} - b_{m_n}`; it agrees under the extra hypothesis that `b_{m_{n+1}}`
agrees almost everywhere (`isPassingHole_iff`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `AgreeBelow` is symmetric when the parameters agree. -/
theorem RepairCtx.AgreeBelow.symm {c c' : RepairCtx d} {V : Set (PDE.Vec d)} {n : ℕ}
    (hp : c'.p = c.p) (h : c.AgreeBelow c' V n) : c'.AgreeBelow c V n := by
  refine ⟨fun k hk => ?_, h.2.1.mono fun _ hx => hx.symm, fun m hm => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.1 k hk
    refine ⟨h1.mono fun x hx => ⟨hx.1.symm, hx.2.1.symm, hx.2.2.1.symm, fun i j => (hx.2.2.2 i j).symm⟩,
      h2.symm, h3.symm, fun y hy => (h4 y hy).symm⟩
  · rw [hp] at hm
    exact (h.2.2 m hm).mono fun _ hx => hx.symm

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n : ℕ} (A : MaskAgree c c' W R n)

include A

omit A in
private theorem maskLoc_recNear_thicken {s t : ℝ} {x : PDE.Vec d} (hs : 0 ≤ s)
    (h : RecNear (thicken s W) t x) (hR : t + s ≤ R) : RecNear W R x := by
  obtain ⟨y, hy, hxy⟩ := h
  rcases hy with hy | ⟨w, hw, hyw⟩
  · exact ⟨y, hy, by linarith only [hxy, hR, hs]⟩
  · refine ⟨w, hw, ?_⟩
    have := dist_triangle x y w
    linarith only [this, hxy, hyw, hR]

/-- Agreement near `W` gives agreement near the `s`-neighbourhood of `W` with a smaller reach. -/
theorem shrink {s : ℝ} (hs : 0 ≤ s) : MaskAgree c c' (thicken s W) (R - s) n :=
  { p := A.p
    scales := A.scales
    labels := fun h hh β hβ => A.labels h hh β (maskLoc_recNear_thicken hs hβ (by linarith only))
    pending := fun h hh e he => A.pending h hh e (by
      obtain ⟨x, hx, hxn⟩ := he
      exact ⟨x, hx, maskLoc_recNear_thicken hs hxn (by linarith only)⟩)
    good := fun h hh y hy => A.good h hh y (maskLoc_recNear_thicken hs hy (by linarith only))
    rho := fun h hh x hx => A.rho h hh x (maskLoc_recNear_thicken hs hx (by linarith only))
    adm := A.adm
    adm' := A.adm'
    count := A.count
    count' := A.count'
    run := A.run
    run' := A.run' }

omit A in
private theorem maskLoc_recNear_of_euclid {x y : PDE.Vec d} {s : ℝ} (hy : y ∈ W)
    (h : PDE.vecEuclideanNorm (x - y) < s) : RecNear W s x :=
  ⟨y, hy, lt_of_le_of_lt (UpdateRecords.dist_le_euclidean x y) h⟩

/-- The union of the holes of stage `n` agrees on `W`, if `R ≥ 6 u_n`. -/
theorem mem_holeUnion_iff (hR : 6 * c.maskUnit n ≤ R) {x : PDE.Vec d} (hx : x ∈ W) :
    x ∈ holeUnion c.p (c.st n) ↔ x ∈ holeUnion c'.p (c'.st n) := by
  have hu := A.maskUnit_pos (n := n)
  have hun := A.unit_ge_radius (n := n) (le_refl n)
  have key {c c' : RepairCtx d} (A : MaskAgree c c' W R n) (hR : 6 * c.maskUnit n ≤ R)
      (hx : x ∈ W) (hm : x ∈ holeUnion c.p (c.st n)) : x ∈ holeUnion c'.p (c'.st n) := by
    have hu := A.maskUnit_pos (n := n)
    have hun := A.unit_ge_radius (n := n) (le_refl n)
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hm
    obtain ⟨_, _, _, hsub, hrad, _⟩ :=
      (A.scales.facts.holeFacts n (c.st n) (A.adm n le_rfl)).hole D hD
    have h1 : PDE.vecEuclideanNorm (x - D.rootCenter) < 1.85 * D.rootRadius := hsub hxD
    have hnr := hierarchy_radius_pos c.p.S n
    have hnear : RecNear W (c.p.S.r n) D.rootCenter := by
      refine ⟨x, hx, ?_⟩
      have := UpdateRecords.dist_le_euclidean D.rootCenter x
      rw [PDE.vecEuclideanNorm_sub_comm] at this
      linarith only [this, h1, hrad, hnr]
    exact mem_iUnion₂.mpr ⟨D, A.hole_mem le_rfl hD hnear (by linarith only [hR, hun, hu]), hxD⟩
  exact ⟨key A hR hx, key A.symm (by rwa [A.maskUnit_eq]) hx⟩

end MaskAgree

end IsotropicDrift.Construction

end

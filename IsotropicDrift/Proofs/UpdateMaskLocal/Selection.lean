/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Inputs
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# The selection, `E'` and `f_0` near a set (Section 11)

Selected holes meeting `W` (`isSelectedHole_iff`), the passing condition for the part not involving
`Δb_n` (`isPassingHole_iff`), the set `E'` (`mem_trialSet_iff`) and `f_0 = 1_{E'} e_n`
(`f0_ae_eq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The residual `e_n` of two histories agrees almost everywhere on `V` under `AgreeBelow`. -/
theorem maskLoc_residual_ae {c c' : RepairCtx d} {V : Set (PDE.Vec d)} {n : ℕ}
    (hp : c'.p = c.p) (hag : c.AgreeBelow c' V n) :
    ∀ᵐ x ∂(volume.restrict V),
      (c.st n).residual c.ω (c.p.S.m n) x = (c'.st n).residual c'.ω (c'.p.S.m n) x := by
  have hm : c'.p.S.m n = c.p.S.m n := congrArg (fun q : ConstructionParams d => q.S.m n) hp
  have h1 := (hag.1 n le_rfl).1
  have h2 := hag.2.1
  have h3 := hag.2.2 (c.p.S.m n) le_rfl
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  obtain ⟨hρ, hdρ, _, hdh⟩ := h1
  rw [hm]
  funext j
  change PDE.matVecMul (c.ω.a x).transpose ((c.st n).fields.drho x) j +
      (c.st n).fields.rho x * c.ω.b (c.p.S.m n) x j - ∑ i, (c.st n).fields.dh i j x i =
    PDE.matVecMul (c'.ω.a x).transpose ((c'.st n).fields.drho x) j +
      (c'.st n).fields.rho x * c'.ω.b (c.p.S.m n) x j - ∑ i, (c'.st n).fields.dh i j x i
  simp only [h2, h3, hρ, hdρ, hdh]

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n : ℕ} (A : MaskAgree c c' W R n)

include A

/-- `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)` agrees on `W`, if `R ≥ 1240 u_n`. -/
theorem mem_trialSet_iff (hR : 1240 * c.maskUnit n ≤ R) {x : PDE.Vec d} (hx : x ∈ W) :
    x ∈ (c.mask n ∪ holeUnion c.p (c.st n))ᶜ ↔ x ∈ (c'.mask n ∪ holeUnion c'.p (c'.st n))ᶜ := by
  have hu := A.maskUnit_pos (n := n)
  simp only [mem_compl_iff, mem_union, not_or]
  rw [A.mask_iff hR hx, A.mem_holeUnion_iff (by linarith only [hR, hu]) hx]

/-- **`f_0`** (Section 11): `f_0 = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} e_n` agrees almost everywhere on a
measurable `W`. -/
theorem f0_ae_eq (hW : MeasurableSet W) (hR : 1240 * c.maskUnit n ≤ R)
    (hag : c.AgreeBelow c' (thicken R W) n) :
    vecIndicator (c.mask n ∪ holeUnion c.p (c.st n))ᶜ ((c.st n).residual c.ω (c.p.S.m n)) =ᵐ[volume.restrict W]
      vecIndicator (c'.mask n ∪ holeUnion c'.p (c'.st n))ᶜ
        ((c'.st n).residual c'.ω (c'.p.S.m n)) := by
  have hres := ae_restrict_of_ae_restrict_of_subset (s := W) (t := thicken R W)
    (fun x hx => Or.inl hx) (maskLoc_residual_ae A.p hag)
  filter_upwards [hres, ae_restrict_mem hW] with x hx hxW
  unfold vecIndicator
  have hiff := A.mem_trialSet_iff hR hxW
  by_cases h : x ∈ (c.mask n ∪ holeUnion c.p (c.st n))ᶜ
  · simp only [h, hiff.mp h, ↓reduceIte, hx]
  · have h' : x ∉ (c'.mask n ∪ holeUnion c'.p (c'.st n))ᶜ := fun h' => h (hiff.mpr h')
    simp only [h, h', ↓reduceIte]

/-- A hole `D` of stage `n` meeting `W` lies in `W^{(r_n)}`, and its root is within `r_n` of `W`. -/
theorem hole_near {D : Hole d} (hD : D ∈ c.holes n) {w : PDE.Vec d} (hwD : w ∈ D.carrier)
    (hwW : w ∈ W) :
    D.carrier ⊆ thicken (c.p.S.r n) W ∧ RecNear W (c.p.S.r n) D.rootCenter := by
  have hnr := hierarchy_radius_pos c.p.S n
  obtain ⟨_, hroot, _, hsub, hrad, _⟩ :=
    (A.scales.facts.holeFacts n (c.st n) (A.adm n le_rfl)).hole D hD
  have hw : PDE.vecEuclideanNorm (w - D.rootCenter) < 1.85 * D.rootRadius := hsub hwD
  refine ⟨fun x hx => Or.inr ⟨w, hwW, ?_⟩, ⟨w, hwW, ?_⟩⟩
  · have h1 : PDE.vecEuclideanNorm (x - D.rootCenter) < 1.85 * D.rootRadius := hsub hx
    have h2 := norm_sub_triangle x D.rootCenter w
    have h3 := PDE.vecEuclideanNorm_sub_comm D.rootCenter w
    have := UpdateRecords.dist_le_euclidean x w
    linarith only [h1, hw, h2, h3, hrad, hnr, this]
  · have := UpdateRecords.dist_le_euclidean D.rootCenter w
    rw [PDE.vecEuclideanNorm_sub_comm] at this
    linarith only [this, hw, hrad, hnr]

/-- A selected hole of `c` meeting `W` is a selected hole of `c'`, if `R ≥ 1300 u_n`
(`isSelectedHole_iff`). -/
theorem isSelectedHole_imp (hR : 1300 * c.maskUnit n ≤ R) (hag : c.AgreeBelow c' (thicken R W) n)
    {D : Hole d} (hDW : (D.carrier ∩ W).Nonempty)
    (hsel : IsSelectedHole c.p n (c.mask n) (c.st n) c.ω D) :
    IsSelectedHole c'.p n (c'.mask n) (c'.st n) c'.ω D := by
  obtain ⟨hDh, hdisj, hres, hrho⟩ := hsel
  obtain ⟨w, hwD, hwW⟩ := hDW
  have hu := A.maskUnit_pos (n := n)
  have hun := A.unit_ge_radius (n := n) (le_refl n)
  have hnr := hierarchy_radius_pos c.p.S n
  obtain ⟨hsub, hroot⟩ := A.hole_near hDh hwD hwW
  have hD' : D ∈ c'.holes n :=
    A.hole_mem le_rfl hDh hroot (by linarith only [hR, hun, hu])
  have hV : thicken (c.p.S.r n) W ⊆ thicken R W := by
    rintro x (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨y, hy, by linarith only [hxy, hR, hun, hu]⟩
  have hAs := A.shrink (s := c.p.S.r n) hnr.le
  refine ⟨hD', Set.disjoint_left.mpr fun x hxD hxm => ?_, ?_, fun x hx => ?_⟩
  · have hxm' := (hAs.mask_iff (by linarith only [hR, hun, hu]) (hsub hxD)).mpr hxm
    exact Set.disjoint_left.mp hdisj hxD hxm'
  · have hae := ae_restrict_of_ae_restrict_of_subset (hsub.trans hV)
      (maskLoc_residual_ae A.p hag)
    have hm : c'.p.S.m n = c.p.S.m n := congrArg (fun q : ConstructionParams d => q.S.m n) A.p
    filter_upwards [hae, hres] with x h1 h2
    rw [hm]
    rw [hm] at h1
    exact h1.symm.trans h2
  · have hr := A.rho n le_rfl x (hV (hsub hx) |> fun h => by
      rcases h with h | ⟨y, hy, hxy⟩
      · exact recNear_of_mem h (by linarith only [hR, hun, hu])
      · exact ⟨y, hy, hxy⟩)
    have hδ : c'.p.K.delta1 c'.p.α = c.p.K.delta1 c.p.α :=
      congrArg (fun q : ConstructionParams d => q.K.delta1 q.α) A.p
    have hrr : c'.p.S.r n = c.p.S.r n := A.radius_eq n
    change c'.p.S.r n ^ (-(c'.p.K.delta1 c'.p.α)) ≤ (c'.st n).fields.rho x ∧
      (c'.st n).fields.rho x ≤ c'.p.S.r n ^ (c'.p.K.delta1 c'.p.α)
    rw [hδ, hrr, ← hr]
    exact hrho x hx

/-- **The selection** (Section 11): a hole of stage `n` meeting `W` is selected for `c` iff it is
selected for `c'`, if `R ≥ 1300 u_n`. -/
theorem isSelectedHole_iff (hR : 1300 * c.maskUnit n ≤ R) (hag : c.AgreeBelow c' (thicken R W) n)
    {D : Hole d} (hDW : (D.carrier ∩ W).Nonempty) :
    IsSelectedHole c.p n (c.mask n) (c.st n) c.ω D ↔
      IsSelectedHole c'.p n (c'.mask n) (c'.st n) c'.ω D :=
  ⟨A.isSelectedHole_imp hR hag hDW,
    A.symm.isSelectedHole_imp (by rwa [A.maskUnit_eq]) (hag.symm A.p) hDW⟩

/-- **The passing condition** (Section 11), one direction: a passing hole of `c` meeting `W` passes for
`c'`, if in addition `b_{m_{n+1}}` agrees almost everywhere on `W^{(R)}`. -/
theorem isPassingHole_imp (hR : 1300 * c.maskUnit n ≤ R) (hag : c.AgreeBelow c' (thicken R W) n)
    (hb : ∀ᵐ x ∂(volume.restrict (thicken R W)),
      c.ω.b (c.p.S.m (n + 1)) x = c'.ω.b (c.p.S.m (n + 1)) x)
    {D : Hole d} (hDW : (D.carrier ∩ W).Nonempty)
    (hpass : IsPassingHole c.p n (c.mask n) (c.st n) c.ω D) :
    IsPassingHole c'.p n (c'.mask n) (c'.st n) c'.ω D := by
  have hsel := A.isSelectedHole_imp hR hag hDW hpass.1
  refine ⟨hsel, ?_⟩
  obtain ⟨w, hwD, hwW⟩ := hDW
  have hu := A.maskUnit_pos (n := n)
  have hun := A.unit_ge_radius (n := n) (le_refl n)
  obtain ⟨hsub, _⟩ := A.hole_near hpass.1.1 hwD hwW
  have hV : thicken (c.p.S.r n) W ⊆ thicken R W := by
    rintro x (hx | ⟨y, hy, hxy⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨y, hy, by linarith only [hxy, hR, hun, hu]⟩
  have hb0 := hag.2.2 (c.p.S.m n) le_rfl
  have hρ (x : PDE.Vec d) (hx : x ∈ D.carrier) :
      (c.st n).fields.rho x = (c'.st n).fields.rho x := by
    refine A.rho n le_rfl x ?_
    rcases hV (hsub hx) with h | ⟨y, hy, hxy⟩
    · exact recNear_of_mem h (by linarith only [hR, hun, hu])
    · exact ⟨y, hy, hxy⟩
  have hae : ∀ᵐ x ∂(volume.restrict D.carrier),
      PDE.vecEuclideanNorm ((c.st n).fields.rho x • deltaB c.p n c.ω x) =
        PDE.vecEuclideanNorm ((c'.st n).fields.rho x • deltaB c.p n c'.ω x) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (hsub.trans hV) hb
    have h2 := ae_restrict_of_ae_restrict_of_subset (hsub.trans hV) hb0
    filter_upwards [h1, h2, ae_restrict_mem ((A.scales.facts.holeFacts n (c.st n) (A.adm n le_rfl)).hole D hpass.1.1).1.measurableSet] with x h1 h2 hx
    simp only [deltaB, h1, h2, hρ x hx]
  have hnorm : vecAvgLpNorm (2 * d : ℕ) D.carrier
        (fun x => (c.st n).fields.rho x • deltaB c.p n c.ω x) =
      vecAvgLpNorm (2 * d : ℕ) D.carrier
        (fun x => (c'.st n).fields.rho x • deltaB c.p n c'.ω x) := by
    unfold vecAvgLpNorm avgLpNorm
    refine eLpNorm_congr_ae ?_
    exact (hae.filter_mono (Measure.ae_smul_measure_le _))
  have h := hpass.2
  rw [hnorm] at h
  rw [A.p]
  exact h

/-- **The passing condition** (Section 11): a selected hole meeting `W` passes for `c` iff it passes for
`c'`, if `R ≥ 1300 u_n` and `b_{m_{n+1}}` agrees almost everywhere on `W^{(R)}`. -/
theorem isPassingHole_iff (hR : 1300 * c.maskUnit n ≤ R) (hag : c.AgreeBelow c' (thicken R W) n)
    (hb : ∀ᵐ x ∂(volume.restrict (thicken R W)),
      c.ω.b (c.p.S.m (n + 1)) x = c'.ω.b (c.p.S.m (n + 1)) x)
    {D : Hole d} (hDW : (D.carrier ∩ W).Nonempty) :
    IsPassingHole c.p n (c.mask n) (c.st n) c.ω D ↔
      IsPassingHole c'.p n (c'.mask n) (c'.st n) c'.ω D := by
  have hm : c'.p.S.m (n + 1) = c.p.S.m (n + 1) :=
    congrArg (fun q : ConstructionParams d => q.S.m (n + 1)) A.p
  refine ⟨A.isPassingHole_imp hR hag hb hDW,
    A.symm.isPassingHole_imp (by rwa [A.maskUnit_eq]) (hag.symm A.p) ?_ hDW⟩
  rw [hm]
  exact hb.mono fun _ hx => hx.symm

end MaskAgree

end IsotropicDrift.Construction

end

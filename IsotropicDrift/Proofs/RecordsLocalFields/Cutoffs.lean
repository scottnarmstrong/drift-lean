/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.RecordsLocal.LocalGeometry
import IsotropicDrift.Proofs.RecordsLocal.LocalAdmission
import IsotropicDrift.Proofs.RecordsLocal.LocalSearch
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# The cutoffs `ζ_γ`, `θ_γ`, the new labels and the unit-trace problem near `U` (Section 13)

For two histories agreeing near `U`: the truncated quotient distance `min{dist_n(·, y), T/200}`
agrees at points within `2T` of `U`; hence so do `ζ_γ` (for `R_rep ≤ T/1000`) and `θ_γ`. The
labels of `ℋ_t` with centres within `.49 T` of `U` are common, and the unit-trace problem of a
group meeting `U` is the same problem for both histories.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

private theorem reclocF_label_radius_le {β : Label d} (hβ : β ∈ (c.st n).labels) :
    4 * cRad d * β.radius ≤ c.p.S.r (n + 1) / 2000 := by
  have h1 := A.cRad_radius_le le_rfl hβ
  have h2 := A.small_r (le_refl n)
  rw [mul_assoc]
  linarith only [h1, h2, hierarchy_radius_pos c.p.S n]

/-- The quotient distances of the two histories at points within `2T` of `U` agree after
truncation at `T/200`, `T = r_{n+1}`. -/
theorem reclocF_distN_trunc {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x)
    (y : PDE.Vec d) :
    min (distN c.p (c.st n).labels x y) (c.p.S.r (n + 1) / 200) =
      min (distN c'.p (c'.st n).labels x y) (c.p.S.r (n + 1) / 200) := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have h14 := A.fourteen_le_cRad
  let σ := c.p.S.r (n + 1) / 200
  have hσ : 0 < σ := by positivity
  let L (H : Set (Label d)) : Set (LBall d) :=
    (fun β : Label d => (⟨β, β.center, 4 * cRad d * β.radius⟩ : LBall d)) '' H
  have hL (H : Set (Label d)) (hH : IsAdmissibleHierarchy c.p.S n H) :
      IsRescaledList H (4 * cRad d) (L H) := by
    constructor
    · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
      cases he
      rfl
    · rintro _ ⟨a, ha, rfl⟩
      have hp := (hH.1.1 a ha).1.le
      refine ⟨ha, le_mul_of_one_le_left hp (by linarith only [h14]), le_rfl, ?_⟩
      change PDE.vecEuclideanNorm (a.center - a.center) ≤ _
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (by linarith only [h14]) hp
  have hballs (H : Set (Label d)) :
      ballsOfList (L H) = (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' H := by
    unfold ballsOfList L
    rw [image_image]
  have hrad' (β : Label d) (hβ : β ∈ (c'.st n).labels) :
      4 * cRad d * β.radius ≤ c.p.S.r (n + 1) / 2000 := by
    have h := A.symm.reclocF_label_radius_le hβ
    rwa [A.radius_eq] at h
  have hmeet : meetingRadius (ballsOfList (L (c.st n).labels)) (closedEBall x (2 * σ)) ≤
      ENNReal.ofReal (σ / 10) := by
    rw [hballs]
    refine iSup₂_le fun B hB => iSup_le fun _ => ?_
    obtain ⟨β, hβ, rfl⟩ := hB
    exact ENNReal.ofReal_le_ofReal
      ((A.reclocF_label_radius_le hβ).trans (le_of_eq (by dsimp only [σ]; ring)))
  have hlab : {B ∈ ballsOfList (L (c.st n).labels) |
        (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} =
      {B ∈ ballsOfList (L (c'.st n).labels) |
        (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} := by
    have key (β : Label d)
        (hβ : β ∈ (c.st n).labels ∨ β ∈ (c'.st n).labels)
        (hm : (closedEBall β.center (4 * cRad d * β.radius) ∩
          closedEBall x (2 * σ)).Nonempty) :
        (β ∈ (c.st n).labels ↔ β ∈ (c'.st n).labels) := by
      obtain ⟨z, hz1, hz2⟩ := hm
      have hsmall : 4 * cRad d * β.radius ≤ c.p.S.r (n + 1) / 2000 := by
        rcases hβ with hβ | hβ
        · exact A.reclocF_label_radius_le hβ
        · exact hrad' β hβ
      have h1 : PDE.vecEuclideanNorm (z - β.center) ≤ 4 * cRad d * β.radius := hz1
      have h2 : PDE.vecEuclideanNorm (z - x) ≤ 2 * σ := hz2
      have htri : PDE.vecEuclideanNorm (β.center - x) ≤
          PDE.vecEuclideanNorm (z - β.center) + PDE.vecEuclideanNorm (z - x) := by
        have h := PDE.vecEuclideanNorm_add_le (β.center - z) (z - x)
        rwa [sub_add_sub_cancel, PDE.vecEuclideanNorm_sub_comm β.center z] at h
      refine A.labels n le_rfl β (hx.step (ρ := c.p.S.r (n + 1) / 50) ?_
        (by linarith only [hT]))
      dsimp only [σ] at h2
      linarith only [htri, h1, h2, hsmall, hT]
    rw [hballs, hballs]
    ext B
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hm⟩
      exact ⟨⟨β, (key β (Or.inl hβ) hm).mp hβ, rfl⟩, hm⟩
    · rintro ⟨⟨β, hβ, rfl⟩, hm⟩
      exact ⟨⟨β, (key β (Or.inr hβ) hm).mpr hβ, rfl⟩, hm⟩
  have hq := A.scales.quot n _ _ (A.adm n le_rfl) (A.adm' n le_rfl) (4 * cRad d)
    (by linarith only [h14]) (by
      have h1 : 2 ≤ cAttach d := by linarith only [h14, A.cRad_le_cAttach]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * cRad d by linarith only [h14])
      linarith only [h2])
    _ _ (hL _ (A.adm n le_rfl)) (hL _ (A.adm' n le_rfl)) σ hσ x hmeet hlab
    {y} {y} isClosed_singleton (singleton_nonempty _) isClosed_singleton
    (singleton_nonempty _) rfl
  rw [quotientDistSet_singleton, quotientDistSet_singleton] at hq
  have hnn (H : Set (Label d)) :
      0 ≤ quotientDistBalls (ballsOfList (L H)) x y := quotientDistBalls_nonneg _ _ _
  have hmin : min (quotientDistBalls (ballsOfList (L (c.st n).labels)) x y) σ =
      min (quotientDistBalls (ballsOfList (L (c'.st n).labels)) x y) σ := by
    rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_min] at hq
    exact (ENNReal.ofReal_eq_ofReal_iff (le_min (hnn _) hσ.le) (le_min (hnn _) hσ.le)).mp hq
  have hdist (H : Set (Label d)) :
      distN c.p H x y = quotientDistBalls (ballsOfList (L H)) x y := by
    rw [hballs]
    rfl
  have hp' : distN c'.p (c'.st n).labels x y = distN c.p (c'.st n).labels x y :=
    congrArg (fun q : ConstructionParams d => distN q (c'.st n).labels x y) A.p
  rw [hp', hdist, hdist]
  exact hmin

/-- The cutoffs `ζ_γ` of a group with `0 ≤ R_rep ≤ T/1000` agree within `2T` of `U`. -/
theorem reclocF_zeta_eq {γ : GroupBall d} (h0 : 0 ≤ γ.radius)
    (hR : γ.radius ≤ c.p.S.r (n + 1) / 1000) {x : PDE.Vec d}
    (hx : RecNear U (2 * c.p.S.r (n + 1)) x) : c.zeta n γ x = c'.zeta n γ x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have ha : 1.47 * γ.radius ≤ c.p.S.r (n + 1) / 200 := by linarith only [h0, hR, hT]
  have htrunc (t : ℝ) : max (1.47 * γ.radius - t) 0 =
      max (1.47 * γ.radius - min t (c.p.S.r (n + 1) / 200)) 0 := by
    rcases le_total t (c.p.S.r (n + 1) / 200) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, max_eq_right (by linarith only [ha, h]),
        max_eq_right (by linarith only [ha])]
  unfold RepairCtx.zeta
  rw [htrunc, A.reclocF_distN_trunc hx, ← htrunc]

/-- The cutoffs `θ_γ` of a group of the history agree within `2T` of `U`. -/
theorem reclocF_theta_eq (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n) {x : PDE.Vec d}
    (hx : RecNear U (2 * c.p.S.r (n + 1)) x) : c.theta n γ x = c'.theta n γ x := by
  refine A.theta_eq (fun α hα => ?_) hx
  have h1 := ((A.group_geometry hn hγ).1 α hα).2.1
  have hC : 0 ≤ cRad d := by unfold cRad; positivity
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC) (by norm_num))
    (A.sep_le (le_refl n))

/-- The points of the repair ball of a group meeting `U` are within `T/200` of `U`. -/
theorem reclocF_repairBall_near (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n) (hm : (repairBall γ ∩ U).Nonempty)
    {x : PDE.Vec d} (hx : x ∈ repairBall γ) : RecNear U (c.p.S.r (n + 1) / 200) x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hs := ((A.sizes hn).2.2 γ hγ).2
  obtain ⟨z, hz, hzU⟩ := hm
  have h1 : PDE.vecEuclideanNorm (x - γ.center) < 2 * γ.radius := hx
  have h2 : PDE.vecEuclideanNorm (z - γ.center) < 2 * γ.radius := hz
  have htri : PDE.vecEuclideanNorm (x - z) ≤
      PDE.vecEuclideanNorm (x - γ.center) + PDE.vecEuclideanNorm (z - γ.center) := by
    have h := PDE.vecEuclideanNorm_add_le (x - γ.center) (γ.center - z)
    rwa [sub_add_sub_cancel, PDE.vecEuclideanNorm_sub_comm γ.center z] at h
  exact (recNear_of_mem (s := c.p.S.r (n + 1) / 10000) hzU (by positivity)).step
    (ρ := c.p.S.r (n + 1) / 250) (by linarith only [htri, h1, h2, hs])
    (by linarith only [hT])

/-- An admitted group whose repair ball meets `U` is admitted for both histories. -/
theorem reclocF_admitted (hn : 8 ≤ n) {γ : GroupBall d} (hγ : γ ∈ c.admitted n)
    (hm : (repairBall γ ∩ U).Nonempty) : γ ∈ c'.admitted n := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hs := (A.sizes hn).2.2 γ hγ.2.1
  obtain ⟨z, hz, hzU⟩ := hm
  have h2 : PDE.vecEuclideanNorm (z - γ.center) < 2 * γ.radius := hz
  rw [PDE.vecEuclideanNorm_sub_comm] at h2
  refine A.admitted_mem hγ ((recNear_of_mem (s := c.p.S.r (n + 1) / 10000) hzU
    (by positivity)).step (ρ := c.p.S.r (n + 1) / 250) ?_ (by linarith only [hT]))
  linarith only [h2, hs.2, hT]

/-- The labels of `ℋ_t = ℋ_n ∪ (new labels)` with centres within `.49 T` of `U` belong to both
histories. -/
theorem reclocF_nextLabels_mem {β : Label d} (hβ : β ∈ c.nextLabels n)
    (hx : RecNear U (0.49 * c.p.S.r (n + 1)) β.center) : β ∈ c'.nextLabels n := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  rcases hβ with hβ | hβ
  · exact Or.inl ((A.labels n le_rfl β (hx.mono (by linarith only [hT]))).mp hβ)
  obtain ⟨γ, hγ, α, hα, rfl⟩ := hβ
  have hn : 8 ≤ n := by
    have := hγ.1
    omega
  obtain ⟨hα', _, hsub⟩ := (A.group_geometry hn hγ.2.1).1 α hα
  have hmem : α.center ∈ α.carrier := by
    change PDE.vecEuclideanNorm (α.center - α.center) ≤ α.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ((A.sizes hn).2.1 α hα').1.le
  exact Or.inr ⟨γ, A.admitted_of_meets hγ (hsub hmem) (hx.mono (by linarith only [hT])),
    α, hα, rfl⟩

/-- The unit-trace problem of a group meeting `U` is solved by the same pairs for both
histories (Section 13). -/
theorem reclocF_isUnitSolution (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n) (hm : (repairBall γ ∩ U).Nonempty)
    (ha : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      RecNear U (3 * c.p.S.r (n + 1)) x → c.aNew n x = c'.aNew n x)
    {u : PDE.Vec d → ℝ} {du : PDE.Vec d → PDE.Vec d} (h : c.IsUnitSolution n γ u du) :
    c'.IsUnitSolution n γ u du := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hae : ∀ᵐ x ∂(volume.restrict (repairBall γ)), ∀ v : PDE.Vec d,
      PDE.matVecMul (c.aNew n x).transpose v + (u x * c.theta n γ x) • c.eNew n x =
        PDE.matVecMul (c'.aNew n x).transpose v + (u x * c'.theta n γ x) • c'.eNew n x := by
    have hopen : IsOpen (repairBall γ) := isOpen_eBall _ _
    refine (ae_restrict_iff' hopen.measurableSet).mpr ?_
    filter_upwards [ha, A.eNew] with x ha he hxB v
    have hxn := A.reclocF_repairBall_near hn hγ hm hxB
    rw [ha (hxn.mono (by linarith only [hT])), he (hxn.mono (by linarith only [hT])),
      A.reclocF_theta_eq hn hγ (hxn.mono (by linarith only [hT]))]
  refine ⟨h.1, fun φ => ?_⟩
  obtain ⟨hint, heq⟩ := h.2 φ
  have hflux : (fun x => PDE.vecDot
        (PDE.matVecMul (c.aNew n x).transpose (du x) + (u x * c.theta n γ x) • c.eNew n x)
        (fun i => φ.partialDeriv i x)) =ᵐ[volume.restrict (repairBall γ)]
      fun x => PDE.vecDot
        (PDE.matVecMul (c'.aNew n x).transpose (du x) + (u x * c'.theta n γ x) • c'.eNew n x)
        (fun i => φ.partialDeriv i x) := by
    filter_upwards [hae] with x hx
    rw [hx (du x)]
  exact ⟨hint.congr_fun_ae hflux, (integral_congr_ae hflux).symm.trans heq⟩

end RecordsAgree

end IsotropicDrift.Construction

end

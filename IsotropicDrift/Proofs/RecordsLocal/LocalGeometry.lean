/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Proofs.RecordsLocal.LocalScales
public import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Two histories agreeing near a set: holes, old obstacle and cutoffs (Section 13)

`RecordsAgree c c' U n` records that the data read by the step `n` agree on the sup-norm
neighbourhood of `U` of radius `3T`, `T = r_{n+1}`. Under it the holes, the old obstacle and the
cutoffs `φ_α`, `θ_γ` near `U` agree.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `x` is within sup distance `s` of `U`. -/
def RecNear (U : Set (PDE.Vec d)) (s : ℝ) (x : PDE.Vec d) : Prop := ∃ u ∈ U, dist x u < s

theorem RecNear.mono {U : Set (PDE.Vec d)} {s t : ℝ} {x : PDE.Vec d} (h : RecNear U s x)
    (hst : s ≤ t) : RecNear U t x := by
  obtain ⟨u, hu, hd⟩ := h
  exact ⟨u, hu, hd.trans_le hst⟩

theorem RecNear.step {U : Set (PDE.Vec d)} {s t ρ : ℝ} {x y : PDE.Vec d} (h : RecNear U s x)
    (hxy : PDE.vecEuclideanNorm (y - x) ≤ ρ) (hst : s + ρ ≤ t) : RecNear U t y := by
  obtain ⟨u, hu, hd⟩ := h
  refine ⟨u, hu, ?_⟩
  have h1 := (UpdateRecords.dist_le_euclidean y x).trans hxy
  have h2 := dist_triangle y x u
  linarith only [h1, h2, hd, hst]

theorem recNear_of_mem {U : Set (PDE.Vec d)} {s : ℝ} {x : PDE.Vec d} (hx : x ∈ U) (hs : 0 < s) :
    RecNear U s x := ⟨x, hx, by rwa [dist_self]⟩

theorem RecNear.mem_thicken {U : Set (PDE.Vec d)} {s R : ℝ} {x : PDE.Vec d}
    (h : RecNear U s x) (hs : s ≤ R) : x ∈ thicken R U := Or.inr (h.mono hs)

/-- The data read by the step `n` of the two histories agree within sup distance `3T` of `U`,
`T = r_{n+1}`; both histories satisfy (H2) and the pending clause of the earlier steps. -/
structure RecordsAgree (c c' : RepairCtx d) (U : Set (PDE.Vec d)) (n : ℕ) : Prop where
  p : c'.p = c.p
  scales : RecLocScales c.p
  labels : ∀ h ≤ n, ∀ β : Label d, RecNear U (3 * c.p.S.r (n + 1)) β.center →
    (β ∈ (c.st h).labels ↔ β ∈ (c'.st h).labels)
  pending : ∀ h ≤ n, ∀ e : PendingEntry d,
    (∃ x ∈ eBall e.baseCenter e.baseRadius, RecNear U (3 * c.p.S.r (n + 1)) x) →
      (e ∈ (c.st h).pending ↔ e ∈ (c'.st h).pending)
  good : ∀ h ≤ n, ∀ y : Fin d → ℤ, RecNear U (3 * c.p.S.r (n + 1)) (latticePoint y) →
    (c.good h y ↔ c'.good h y)
  rho : ∀ h ≤ n, ∀ x, RecNear U (3 * c.p.S.r (n + 1)) x →
    (c.st h).fields.rho x = (c'.st h).fields.rho x
  eNew : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    RecNear U (3 * c.p.S.r (n + 1)) x → c.eNew n x = c'.eNew n x
  adm : ∀ h ≤ n, IsAdmissibleHierarchy c.p.S h (c.st h).labels
  adm' : ∀ h ≤ n, IsAdmissibleHierarchy c.p.S h (c'.st h).labels
  count : LabelCountFive c.p.S (c.st n).labels
  count' : LabelCountFive c.p.S (c'.st n).labels
  run : ∀ m, m + 1 ≤ n → (c.st (m + 1)).pending = c.pendingNext m
  run' : ∀ m, m + 1 ≤ n → (c'.st (m + 1)).pending = c'.pendingNext m

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n h : ℕ} (A : RecordsAgree c c' U n)

include A

theorem symm : RecordsAgree c' c U n := by
  have hp := A.p
  have hr : c'.p.S.r (n + 1) = c.p.S.r (n + 1) :=
    congrArg (fun q : ConstructionParams d => q.S.r (n + 1)) hp
  have hadm (k : ℕ) (H : Set (Label d)) :
      IsAdmissibleHierarchy c'.p.S k H ↔ IsAdmissibleHierarchy c.p.S k H :=
    Iff.of_eq (congrArg (fun q : ConstructionParams d => IsAdmissibleHierarchy q.S k H) hp)
  have hcount (H : Set (Label d)) : LabelCountFive c'.p.S H ↔ LabelCountFive c.p.S H :=
    Iff.of_eq (congrArg (fun q : ConstructionParams d => LabelCountFive q.S H) hp)
  exact
    { p := hp.symm
      scales := hp ▸ A.scales
      labels := fun h hh β hβ => (A.labels h hh β (hr ▸ hβ)).symm
      pending := fun h hh e he => (A.pending h hh e (hr ▸ he)).symm
      good := fun h hh y hy => (A.good h hh y (hr ▸ hy)).symm
      rho := fun h hh x hx => (A.rho h hh x (hr ▸ hx)).symm
      eNew := A.eNew.mono fun x hx h => (hx (hr ▸ h)).symm
      adm := fun h hh => (hadm _ _).mpr (A.adm' h hh)
      adm' := fun h hh => (hadm _ _).mpr (A.adm h hh)
      count := (hcount _).mpr A.count'
      count' := (hcount _).mpr A.count
      run := A.run'
      run' := A.run }

theorem scales' : RecLocScales c'.p := A.symm.scales

theorem dim : 3 ≤ d := A.scales.facts.dim

/-- `10⁴ C_rad r_h ≤ T` for `h ≤ n`. -/
theorem sep_le (hh : h ≤ n) : 10000 * (cRad d * c.p.S.r h) ≤ c.p.S.r (n + 1) := by
  have hC : 0 ≤ cRad d := by unfold cRad; positivity
  have hm : c.p.S.r h ≤ c.p.S.r n := hierarchy_radius_mono c.p.S hh
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hC) (by norm_num)).trans
    (A.scales.separation n)

theorem fourteen_le_cRad : (14 : ℝ) ≤ cRad d := by
  have h12 : (12 : ℝ) ^ 1 ≤ 12 ^ d :=
    pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) A.dim)
  unfold cRad
  linarith only [h12]

theorem small_r (hh : h ≤ n) : 100000 * c.p.S.r h ≤ c.p.S.r (n + 1) := by
  have h1 := A.sep_le hh
  have h2 := mul_le_mul_of_nonneg_right A.fourteen_le_cRad (hierarchy_radius_pos c.p.S h).le
  linarith only [h1, h2, hierarchy_radius_pos c.p.S h]

theorem cRad_radius_le (hh : h ≤ n) {β : Label d} (hβ : β ∈ (c.st h).labels) :
    cRad d * β.radius ≤ c.p.S.r h := by
  have hH := A.adm h hh
  obtain ⟨_, _, hgen⟩ := hH.1.1 β hβ
  refine (hH.2.2.1 β hβ).2.trans ?_
  have h1 : c.p.S.r (β.generation - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos
      ((by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S _)) ?_
    have := (RecLocScales.recLoc_tau_pos (p := c.p)).le
    linarith only [this]
  exact (mul_le_of_le_one_left (hierarchy_radius_pos c.p.S _).le h1).trans
    (hierarchy_radius_mono c.p.S hgen)

theorem labels_pos (hh : h ≤ n) {β : Label d} (hβ : β ∈ (c.st h).labels) : 0 < β.radius :=
  ((A.adm h hh).1.1 β hβ).1

omit A in
private theorem recLoc_component_transfer {Bs Bs' : Set (LBall d)} {E : Set (PDE.Vec d)}
    (hE : ballsMeeting E Bs = ballsMeeting E Bs') {x : PDE.Vec d} (hx : x ∈ ballsUnion Bs)
    (hsub : connectedComponentIn (ballsUnion Bs) x ⊆ E) :
    x ∈ ballsUnion Bs' ∧
      connectedComponentIn (ballsUnion Bs') x = connectedComponentIn (ballsUnion Bs) x := by
  set C := connectedComponentIn (ballsUnion Bs) x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCW : C ⊆ ballsUnion Bs' := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
    have hB' : B ∈ ballsMeeting E Bs' := hE ▸ ⟨hB, y, hyB, hsub hy⟩
    exact mem_iUnion₂.mpr ⟨B, hB'.1, hyB⟩
  have hx' : x ∈ ballsUnion Bs' := hCW hxC
  refine ⟨hx', Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hxC hCW)⟩
  have hopen : IsOpen C := (isOpen_biUnion fun B _ =>
    isOpen_eBall B.center B.radius).connectedComponentIn
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨x, mem_connectedComponentIn hx', hxC⟩ ?_
  rintro y ⟨hyC, hy⟩
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
  obtain ⟨z, hzB, hzC⟩ := mem_closure_iff.mp hyC B.ball (isOpen_eBall _ _) hyB
  have hB' : B ∈ ballsMeeting E Bs := hE.symm ▸ ⟨hB, z, hzB, hsub hzC⟩
  have hBW : B.ball ⊆ ballsUnion Bs := fun w hw => mem_iUnion₂.mpr ⟨B, hB'.1, hw⟩
  have hBz : B.ball ⊆ connectedComponentIn (ballsUnion Bs) z :=
    (eBall_preconnected B.center B.radius).subset_connectedComponentIn hzB hBW
  rw [hC, connectedComponentIn_eq hzC]
  exact hBz hyB

/-- Two admissible lists of the stage `h` whose labels near `U` agree have the same retained
balls near a point within `2.9T` of `U` (`p.fixed`(f)). -/
private theorem ballsMeeting_eq (hh : h ≤ n) {L L' : Set (LBall d)} {S₀ : ℝ} {ρ : Label d → ℝ}
    (hL : L = (fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' (c.st h).labels)
    (hL' : L' = (fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' (c'.st h).labels)
    {κ : ℝ} (hκ : 1 ≤ κ) (hκ' : κ ≤ 2 * cAttach d)
    (hR : IsRescaledList (c.st h).labels κ L) (hR' : IsRescaledList (c'.st h).labels κ L')
    {x : PDE.Vec d} {s : ℝ} (hx : RecNear U s x)
    (hs : s + S₀ + 2 * c.p.S.r h ≤ 3 * c.p.S.r (n + 1)) :
    ballsMeeting (eBall x S₀) (obstacleBalls 2.50 L) =
      ballsMeeting (eBall x S₀) (obstacleBalls 2.50 L') := by
  refine A.scales.fixed h _ (A.adm h hh) κ hκ hκ' L hR 2.50 (by norm_num) le_rfl _ L'
    (A.adm' h hh) hR' _ ?_
  have key (β : Label d)
      (hβ : eucInfDist β.center (eBall x S₀) ≤ ENNReal.ofReal (c.p.S.r h)) :
      (β ∈ (c.st h).labels ↔ β ∈ (c'.st h).labels) := by
    have hr := hierarchy_radius_pos c.p.S h
    have hlt : eucInfDist β.center (eBall x S₀) < ENNReal.ofReal (2 * c.p.S.r h) :=
      hβ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hr]))
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hyE, hy⟩ := iInf_lt_iff.mp hy
    have hy1 : PDE.vecEuclideanNorm (β.center - y) < 2 * c.p.S.r h :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    have hy2 : PDE.vecEuclideanNorm (y - x) < S₀ := hyE
    have htri := norm_sub_triangle β.center y x
    refine A.labels h hh β (hx.step (ρ := S₀ + 2 * c.p.S.r h) ?_ (by linarith only [hs]))
    linarith only [htri, hy1, hy2]
  ext b
  rw [hL, hL']
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hb⟩
    exact ⟨⟨β, (key β hb).mp hβ, rfl⟩, hb⟩
  · rintro ⟨⟨β, hβ, rfl⟩, hb⟩
    exact ⟨⟨β, (key β hb).mpr hβ, rfl⟩, hb⟩

omit A in
private theorem recLoc_rescaled {S : ScaleParameters c.p.K c.p.α} {k : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S k H) {κ : ℝ} {ρ : Label d → ℝ}
    (hlo : ∀ β ∈ H, β.radius ≤ ρ β) (hhi : ∀ β ∈ H, ρ β ≤ κ * β.radius) (hκ : 0 ≤ κ) :
    IsRescaledList H κ ((fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ha, hlo a ha, hhi a ha, ?_⟩
    change PDE.vecEuclideanNorm (a.center - a.center) ≤ _
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_nonneg hκ (hH.1.1 a ha).1.le

theorem cRad_le_cAttach : cRad d ≤ cAttach d :=
  ((cRad_lt_mAttach_pow_lt_cAttach A.dim).1.trans (cRad_lt_mAttach_pow_lt_cAttach A.dim).2).le

/-- A hole of stage `h ≤ n` rooted within `2.9T` of `U` is a hole of both histories. -/
theorem hole_mem (hh : h ≤ n) {D : Hole d} (hD : D ∈ c.holes h)
    (hnear : RecNear U (2.9 * c.p.S.r (n + 1)) D.rootCenter) : D ∈ c'.holes h := by
  have hF := (A.scales.facts.holeFacts h (c.st h) (A.adm h hh)).hole D hD
  obtain ⟨_, hroot, hsub, _, hrad, _⟩ := hF
  have hr := hierarchy_radius_pos c.p.S h
  have hsmall := A.small_r hh
  have h14 := A.fourteen_le_cRad
  have hrD : 0 < D.rootRadius := by
    have h0 : PDE.vecEuclideanNorm (D.rootCenter - D.rootCenter) < 1.01 * D.rootRadius :=
      hsub hroot
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl] at h0
    linarith only [h0]
  have hlo (H : Set (Label d)) (hH : IsAdmissibleHierarchy c.p.S h H) (β : Label d)
      (hβ : β ∈ H) : β.radius ≤ 1.2 * (cRad d * β.radius) := by
    have hp := (hH.1.1 β hβ).1
    have h1 := mul_le_mul_of_nonneg_right h14 hp.le
    linarith only [h1, hp]
  have hrs (H : Set (Label d)) (hH : IsAdmissibleHierarchy c.p.S h H) :
      IsRescaledList H (1.2 * cRad d) (holeList H) :=
    recLoc_rescaled (c := c) (ρ := fun β => 1.2 * (cRad d * β.radius)) hH (hlo H hH)
      (fun β _ => (mul_assoc _ _ _).symm.le) (by linarith only [h14])
  have hκ : 1 ≤ 1.2 * cRad d := by linarith only [h14]
  have hκ' : 1.2 * cRad d ≤ 2 * cAttach d := by
    linarith only [h14, A.cRad_le_cAttach]
  have heq := A.ballsMeeting_eq hh (L := holeList (c.st h).labels)
    (L' := holeList (c'.st h).labels) (S₀ := 3 * c.p.S.r h)
    (ρ := fun β => 1.2 * (cRad d * β.radius)) rfl rfl hκ hκ' (hrs _ (A.adm h hh))
    (hrs _ (A.adm' h hh)) hnear (by
      have hT := hierarchy_radius_pos c.p.S (n + 1)
      linarith only [hsmall, hT, hr])
  set Bs := obstacleBalls 2.50 (holeList (c.st h).labels) with hBs
  set Bs' := obstacleBalls 2.50 (holeList (c'.st h).labels) with hBs'
  have hinE : D.carrier ⊆ eBall D.rootCenter (3 * c.p.S.r h) := fun y hy => by
    have h0 : PDE.vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hsub hy
    change PDE.vecEuclideanNorm (y - D.rootCenter) < 3 * c.p.S.r h
    linarith only [h0, hrad, hr]
  have hcenterE : D.rootCenter ∈ eBall D.rootCenter (3 * c.p.S.r h) := hinE hroot
  obtain ⟨⟨y, hy, hyD⟩, R, ⟨hRB, hRroot, hRsub⟩, hRc, hRr⟩ := hD
  change y ∈ ballsUnion Bs at hy
  change connectedComponentIn (ballsUnion Bs) y = D.carrier at hyD
  have hrootD : D.rootCenter ∈ connectedComponentIn (ballsUnion Bs) y := hyD.symm ▸ hroot
  have hcc : connectedComponentIn (ballsUnion Bs) D.rootCenter = D.carrier :=
    (connectedComponentIn_eq hrootD).symm.trans hyD
  have hrootW : D.rootCenter ∈ ballsUnion Bs := connectedComponentIn_subset _ _ hrootD
  have htr := recLoc_component_transfer heq hrootW (hcc ▸ hinE)
  have hRball : D.rootCenter ∈ R.ball := by
    change PDE.vecEuclideanNorm (D.rootCenter - R.center) < R.radius
    rw [← hRc, sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, ← hRr]
    exact hrD
  have hRB' : R ∈ Bs' := by
    have h0 : R ∈ ballsMeeting (eBall D.rootCenter (3 * c.p.S.r h)) Bs' :=
      heq ▸ ⟨hRB, D.rootCenter, hRball, hcenterE⟩
    exact h0.1
  refine ⟨⟨D.rootCenter, htr.1, htr.2.trans hcc⟩, R, ⟨hRB', ?_, hRsub⟩, hRc, hRr⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro w ⟨hw, hwhigh⟩
  obtain ⟨B, ⟨hB, hgen⟩, hwB⟩ := mem_iUnion₂.mp hwhigh
  have hwE : w ∈ eBall D.rootCenter (3 * c.p.S.r h) := by
    have h0 : PDE.vecEuclideanNorm (w - R.center) < 2.4 * R.radius := hw
    rw [← hRc, ← hRr] at h0
    change PDE.vecEuclideanNorm (w - D.rootCenter) < 3 * c.p.S.r h
    linarith only [h0, hrad, hr]
  have hB' : B ∈ ballsMeeting (eBall D.rootCenter (3 * c.p.S.r h)) Bs :=
    heq.symm ▸ ⟨hB, w, hwB, hwE⟩
  have hmem : w ∈ eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation :=
    ⟨hw, mem_iUnion₂.mpr ⟨B, ⟨hB'.1, hgen⟩, hwB⟩⟩
  rw [hRroot] at hmem
  exact hmem

/-- The old obstacles agree on `B(x, S₀)`, and so do the components contained in it. -/
private theorem oldBalls_eq {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x) :
    ballsMeeting (eBall x (c.p.S.r (n + 1) / 50))
        (obstacleBalls 2.50 (nominalList (c.st n).labels)) =
      ballsMeeting (eBall x (c.p.S.r (n + 1) / 50))
        (obstacleBalls 2.50 (nominalList (c'.st n).labels)) := by
  have hrs (H : Set (Label d)) (hH : IsAdmissibleHierarchy c.p.S n H) :
      IsRescaledList H 1 (nominalList H) :=
    recLoc_rescaled (c := c) (ρ := fun β => β.radius) hH (fun _ _ => le_rfl)
      (fun β _ => (one_mul _).symm.le) zero_le_one
  have h14 := A.fourteen_le_cRad
  have hκ' : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [h14, A.cRad_le_cAttach]
  refine A.ballsMeeting_eq le_rfl (ρ := fun β => β.radius) rfl rfl le_rfl hκ'
    (hrs _ (A.adm n le_rfl)) (hrs _ (A.adm' n le_rfl)) hx ?_
  have h1 := A.small_r (le_refl n)
  have h2 := hierarchy_radius_pos c.p.S (n + 1)
  linarith only [h1, h2]

/-- The old obstacles of stage `n` agree at points within `2T` of `U`. -/
theorem oldObstacle_iff {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x) :
    x ∈ oldObstacle c.p (c.st n).labels ↔ x ∈ oldObstacle c'.p (c'.st n).labels := by
  have heq := A.oldBalls_eq hx
  have hxE : x ∈ eBall x (c.p.S.r (n + 1) / 50) := by
    change PDE.vecEuclideanNorm (x - x) < _
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    have := hierarchy_radius_pos c.p.S (n + 1)
    positivity
  change x ∈ ballsUnion (obstacleBalls 2.50 (nominalList (c.st n).labels)) ↔
    x ∈ ballsUnion (obstacleBalls 2.50 (nominalList (c'.st n).labels))
  simp only [ballsUnion, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨B, hB, hxB⟩
    have h : B ∈ ballsMeeting (eBall x (c.p.S.r (n + 1) / 50))
        (obstacleBalls 2.50 (nominalList (c'.st n).labels)) := heq ▸ ⟨hB, x, hxB, hxE⟩
    exact ⟨B, h.1, hxB⟩
  · rintro ⟨B, hB, hxB⟩
    have h : B ∈ ballsMeeting (eBall x (c.p.S.r (n + 1) / 50))
        (obstacleBalls 2.50 (nominalList (c.st n).labels)) := heq.symm ▸ ⟨hB, x, hxB, hxE⟩
    exact ⟨B, h.1, hxB⟩

/-- A component of the old obstacle through a point near `U` and contained in `B(x, T/50)` is a
component of the other old obstacle. -/
theorem oldComponent_eq {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x)
    (hxK : x ∈ oldObstacle c.p (c.st n).labels)
    (hsub : connectedComponentIn (oldObstacle c.p (c.st n).labels) x ⊆
      eBall x (c.p.S.r (n + 1) / 50)) :
    connectedComponentIn (oldObstacle c'.p (c'.st n).labels) x =
      connectedComponentIn (oldObstacle c.p (c.st n).labels) x :=
  (recLoc_component_transfer (A.oldBalls_eq hx) hxK hsub).2

/-- The cutoffs `φ_α` of a candidate with `C_rad r̃_α ≤ T/10⁴` agree near `U`. -/
theorem phi_eq {α : CandBall d} (hα : 10000 * (cRad d * α.radius) ≤ c.p.S.r (n + 1))
    {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x) :
    c.phi n α x = c'.phi n α x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have h14 := A.fourteen_le_cRad
  let σ := c.p.S.r (n + 1) / 1000
  have hσ : 0 < σ := by positivity
  let L (H : Set (Label d)) : Set (LBall d) :=
    (fun β : Label d => (⟨β, β.center, 4 * cRad d * β.radius⟩ : LBall d)) '' H
  have hL (H : Set (Label d)) (hH : IsAdmissibleHierarchy c.p.S n H) :
      IsRescaledList H (4 * cRad d) (L H) := by
    refine recLoc_rescaled (c := c) hH (fun β hβ => ?_) (fun _ _ => le_rfl)
      (by linarith only [h14])
    exact le_mul_of_one_le_left (hH.1.1 β hβ).1.le (by linarith only [h14])
  have hballs (H : Set (Label d)) :
      ballsOfList (L H) = (fun β : Label d => (β.center, 4 * cRad d * β.radius)) '' H := by
    unfold ballsOfList L
    rw [image_image]
  have hrad (β : Label d) (hβ : β ∈ (c.st n).labels) :
      4 * cRad d * β.radius ≤ c.p.S.r (n + 1) / 10000 := by
    have h1 := A.cRad_radius_le le_rfl hβ
    have h2 := A.sep_le (le_refl n)
    have h3 := mul_le_mul_of_nonneg_right h14 (hierarchy_radius_pos c.p.S n).le
    rw [mul_assoc]
    linarith only [h1, h2, h3, hierarchy_radius_pos c.p.S n]
  have hmeet : meetingRadius (ballsOfList (L (c.st n).labels)) (closedEBall x (2 * σ)) ≤
      ENNReal.ofReal (σ / 10) := by
    rw [hballs]
    refine iSup₂_le fun B hB => iSup_le fun _ => ?_
    obtain ⟨β, hβ, rfl⟩ := hB
    exact ENNReal.ofReal_le_ofReal ((hrad β hβ).trans (le_of_eq (by dsimp only [σ]; ring)))
  have hlab : {B ∈ ballsOfList (L (c.st n).labels) |
        (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} =
      {B ∈ ballsOfList (L (c'.st n).labels) |
        (closedEBall B.1 B.2 ∩ closedEBall x (2 * σ)).Nonempty} := by
    have key (β : Label d)
        (hβ : β ∈ (c.st n).labels ∨ β ∈ (c'.st n).labels)
        (hm : (closedEBall β.center (4 * cRad d * β.radius) ∩
          closedEBall x (2 * σ)).Nonempty) :
        (β ∈ (c.st n).labels ↔ β ∈ (c'.st n).labels) := by
      obtain ⟨y, hy1, hy2⟩ := hm
      have hsmall : 4 * cRad d * β.radius ≤ c.p.S.r (n + 1) / 10000 := by
        rcases hβ with hβ | hβ
        · exact hrad β hβ
        · have h1 := A.symm.cRad_radius_le le_rfl hβ
          have hr : c'.p.S.r n = c.p.S.r n :=
            congrArg (fun q : ConstructionParams d => q.S.r n) A.p
          have h2 := A.sep_le (le_refl n)
          have h3 := mul_le_mul_of_nonneg_right h14 (hierarchy_radius_pos c.p.S n).le
          rw [mul_assoc]
          linarith only [h1, h2, h3, hierarchy_radius_pos c.p.S n, hr]
      have h1 : PDE.vecEuclideanNorm (y - β.center) ≤ 4 * cRad d * β.radius := hy1
      have h2 : PDE.vecEuclideanNorm (y - x) ≤ 2 * σ := hy2
      have htri := norm_sub_triangle β.center y x
      rw [PDE.vecEuclideanNorm_sub_comm β.center y] at htri
      refine A.labels n le_rfl β (hx.step (ρ := c.p.S.r (n + 1) / 100) ?_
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
    {α.center} {α.center} isClosed_singleton (singleton_nonempty _) isClosed_singleton
    (singleton_nonempty _) rfl
  rw [quotientDistSet_singleton, quotientDistSet_singleton] at hq
  have hnn (H : Set (Label d)) :
      0 ≤ quotientDistBalls (ballsOfList (L H)) x α.center := quotientDistBalls_nonneg _ _ _
  have hmin : min (quotientDistBalls (ballsOfList (L (c.st n).labels)) x α.center) σ =
      min (quotientDistBalls (ballsOfList (L (c'.st n).labels)) x α.center) σ := by
    rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_min] at hq
    exact (ENNReal.ofReal_eq_ofReal_iff (le_min (hnn _) hσ.le) (le_min (hnn _) hσ.le)).mp hq
  have hdist (H : Set (Label d)) :
      distN c.p H x α.center = quotientDistBalls (ballsOfList (L H)) x α.center := by
    rw [hballs]
    rfl
  have ha : 3.92 * (cRad d * α.radius) ≤ σ := by
    dsimp only [σ]
    by_cases h0 : 0 ≤ cRad d * α.radius
    · linarith only [hα, h0]
    · linarith only [h0, hT]
  have htrunc (t : ℝ) : max (3.92 * (cRad d * α.radius) - t) 0 =
      max (3.92 * (cRad d * α.radius) - min t σ) 0 := by
    rcases le_total t σ with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, max_eq_right (by linarith only [ha, h]),
        max_eq_right (by linarith only [ha])]
  have hp' : distN c'.p (c'.st n).labels x α.center = distN c.p (c'.st n).labels x α.center :=
    rfl
  unfold RepairCtx.phi
  rw [hp', hdist, hdist, htrunc, hmin, ← htrunc]

/-- The cutoffs `θ_γ` of a group of such candidates agree near `U`. -/
theorem theta_eq {γ : GroupBall d}
    (hγ : ∀ α ∈ γ.ancestry, 10000 * (cRad d * α.radius) ≤ c.p.S.r (n + 1))
    {x : PDE.Vec d} (hx : RecNear U (2 * c.p.S.r (n + 1)) x) :
    c.theta n γ x = c'.theta n γ x := by
  unfold RepairCtx.theta
  exact congrArg (1 - ·) (finprod_mem_congr rfl fun α hα => by rw [A.phi_eq (hγ α hα) hx])

end RecordsAgree

end IsotropicDrift.Construction

end

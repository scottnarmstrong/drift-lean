/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Agree
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing

/-!
# Holes and failure sites near a set under `MaskAgree` (Section 11, Section 13)

Under `MaskAgree c c' W R n` the holes of stage `h ≤ n` rooted within `R - 5 r_h` of `W` are holes
of both histories, and a failure site of date `h ≤ n` within `R - 5 r_h` of `W` is one for both
histories. The proofs follow `RecordsAgree.hole_mem` and `RecordsAgree.failure_mem`
(`RecordsLocal/LocalGeometry`, `LocalRecords`) with an explicit reach `R` in place of `3 r_{n+1}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace MaskAgree

variable {c c' : RepairCtx d} {W : Set (PDE.Vec d)} {R : ℝ} {n h : ℕ} (A : MaskAgree c c' W R n)

include A

theorem symm : MaskAgree c' c W R n := by
  have hp := A.p
  have hadm (k : ℕ) (H : Set (Label d)) :
      IsAdmissibleHierarchy c'.p.S k H ↔ IsAdmissibleHierarchy c.p.S k H :=
    Iff.of_eq (congrArg (fun q : ConstructionParams d => IsAdmissibleHierarchy q.S k H) hp)
  have hcount (H : Set (Label d)) : LabelCountFive c'.p.S H ↔ LabelCountFive c.p.S H :=
    Iff.of_eq (congrArg (fun q : ConstructionParams d => LabelCountFive q.S H) hp)
  exact
    { p := hp.symm
      scales := hp ▸ A.scales
      labels := fun h hh β hβ => (A.labels h hh β hβ).symm
      pending := fun h hh e he => (A.pending h hh e he).symm
      good := fun h hh y hy => (A.good h hh y hy).symm
      rho := fun h hh x hx => (A.rho h hh x hx).symm
      adm := fun h hh => (hadm _ _).mpr (A.adm' h hh)
      adm' := fun h hh => (hadm _ _).mpr (A.adm h hh)
      count := (hcount _).mpr A.count'
      count' := (hcount _).mpr A.count
      run := A.run'
      run' := A.run }

theorem scales' : RecLocScales c'.p := A.symm.scales

theorem dim : 3 ≤ d := A.scales.facts.dim

theorem fourteen_le_cRad : (14 : ℝ) ≤ cRad d := by
  have h12 : (12 : ℝ) ^ 1 ≤ 12 ^ d :=
    pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) A.dim)
  unfold cRad
  linarith only [h12]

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

theorem cRad_le_cAttach : cRad d ≤ cAttach d :=
  ((cRad_lt_mAttach_pow_lt_cAttach A.dim).1.trans (cRad_lt_mAttach_pow_lt_cAttach A.dim).2).le

theorem radius_eq (k : ℕ) : c'.p.S.r k = c.p.S.r k :=
  congrArg (fun q : ConstructionParams d => q.S.r k) A.p

theorem recBRad_eq (k : ℕ) : c'.bRad k = c.bRad k :=
  congrArg (fun q : ConstructionParams d => 66 * Real.sqrt d * q.S.r k) A.p

theorem recARad_eq (k : ℕ) : c'.aRad k = c.aRad k :=
  congrArg (fun q : ConstructionParams d =>
    262 * Real.sqrt d * (q.S.capN (k + 8) : ℝ) * q.S.r k) A.p

theorem recCluster_eq (q : Record d) : c'.cluster q = c.cluster q := by
  unfold RepairCtx.cluster RepairCtx.clusterSet
  rw [A.recBRad_eq]

theorem recIsLeastBallOf_iff (q : Record d) (y : PDE.Vec d) (r : ℝ) :
    c'.IsLeastBallOf q y r ↔ c.IsLeastBallOf q y r := by
  unfold RepairCtx.IsLeastBallOf
  rw [A.recCluster_eq]

theorem recIsBase_iff (q : Record d) (t : ℕ) (B : Set (PDE.Vec d)) :
    c'.IsBase q t B ↔ c.IsBase q t B := by
  simp only [RepairCtx.IsBase, A.recIsLeastBallOf_iff]

omit A in
private theorem maskLoc_component_transfer {Bs Bs' : Set (LBall d)} {E : Set (PDE.Vec d)}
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

/-- Two admissible lists of the stage `h` whose labels near `W` agree have the same retained
balls near a point within `s` of `W`, if `s + S₀ + 2 r_h ≤ R`. -/
private theorem maskLoc_ballsMeeting_eq (hh : h ≤ n) {L L' : Set (LBall d)} {S₀ : ℝ}
    {ρ : Label d → ℝ}
    (hL : L = (fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' (c.st h).labels)
    (hL' : L' = (fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' (c'.st h).labels)
    {κ : ℝ} (hκ : 1 ≤ κ) (hκ' : κ ≤ 2 * cAttach d)
    (hR : IsRescaledList (c.st h).labels κ L) (hR' : IsRescaledList (c'.st h).labels κ L')
    {x : PDE.Vec d} {s : ℝ} (hx : RecNear W s x)
    (hs : s + S₀ + 2 * c.p.S.r h ≤ R) :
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
private theorem maskLoc_rescaled {S : ScaleParameters c.p.K c.p.α} {k : ℕ} {H : Set (Label d)}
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

/-- A hole of stage `h ≤ n` rooted within `s` of `W`, `s + 5 r_h ≤ R`, is a hole of both
histories. -/
theorem hole_mem (hh : h ≤ n) {D : Hole d} (hD : D ∈ c.holes h) {s : ℝ}
    (hnear : RecNear W s D.rootCenter) (hs : s + 5 * c.p.S.r h ≤ R) : D ∈ c'.holes h := by
  have hF := (A.scales.facts.holeFacts h (c.st h) (A.adm h hh)).hole D hD
  obtain ⟨_, hroot, hsub, _, hrad, _⟩ := hF
  have hr := hierarchy_radius_pos c.p.S h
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
    maskLoc_rescaled (c := c) (ρ := fun β => 1.2 * (cRad d * β.radius)) hH (hlo H hH)
      (fun β _ => (mul_assoc _ _ _).symm.le) (by linarith only [h14])
  have hκ : 1 ≤ 1.2 * cRad d := by linarith only [h14]
  have hκ' : 1.2 * cRad d ≤ 2 * cAttach d := by
    linarith only [h14, A.cRad_le_cAttach]
  have heq := maskLoc_ballsMeeting_eq A hh (L := holeList (c.st h).labels)
    (L' := holeList (c'.st h).labels) (S₀ := 3 * c.p.S.r h)
    (ρ := fun β => 1.2 * (cRad d * β.radius)) rfl rfl hκ hκ' (hrs _ (A.adm h hh))
    (hrs _ (A.adm' h hh)) hnear (by linarith only [hs])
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
  have htr := maskLoc_component_transfer heq hrootW (hcc ▸ hinE)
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

/-- A failure site of date `h ≤ n` within `s` of `W`, `s + 5 r_h ≤ R`, is one for both
histories. -/
theorem failure_mem (hh : h ≤ n) {x : PDE.Vec d} (hx : x ∈ c.failureSites h) {s : ℝ}
    (hnear : RecNear W s x) (hs : s + 5 * c.p.S.r h ≤ R) : x ∈ c'.failureSites h := by
  have hr := hierarchy_radius_pos c.p.S h
  rcases hx with ⟨w, rfl, hg⟩ | ⟨D, hD, rfl, hdis, y, hy, hρ⟩
  · refine Or.inl ⟨w, rfl, fun hg' => hg ?_⟩
    exact (A.good h hh w (hnear.mono (by linarith only [hs, hr]))).mpr hg'
  have hD' : D ∈ c'.holes h := A.hole_mem hh hD hnear hs
  have hF := (A.scales.facts.holeFacts h (c.st h) (A.adm h hh)).hole D hD
  have hF' := A.scales'.facts.holeFacts h (c'.st h) (A.symm.adm h hh)
  obtain ⟨_, _, hsub, _, hrad, _⟩ := hF
  have hnearD (v : PDE.Vec d)
      (hv : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius) :
      RecNear W R v := by
    have h0 := PDE.vecEuclideanNorm_nonneg (v - D.rootCenter)
    exact hnear.step (ρ := c.p.S.r h) (by linarith only [hv, hrad, hr, h0])
      (by linarith only [hs, hr])
  have h185 (v : PDE.Vec d) (hv : v ∈ D.carrier) :
      PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius := by
    have h0 : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.01 * D.rootRadius := hsub hv
    have h1 := PDE.vecEuclideanNorm_nonneg (v - D.rootCenter)
    linarith only [h0, h1]
  refine Or.inr ⟨D, hD', rfl, ?_, y, hy, ?_⟩
  · refine disjoint_left.mpr fun z hzD hz => ?_
    obtain ⟨e, he, hzr⟩ := mem_iUnion₂.mp hz
    have hmat (hmem : e ∈ (c.st h).pending)
        (hzc : z ∈ region (c.holes h) (eBall e.baseCenter e.baseRadius)) : False :=
      disjoint_left.mp hdis hzD (mem_iUnion₂.mpr ⟨e, hmem, hzc⟩)
    have hback (v : PDE.Vec d) (hv : v ∈ eBall e.baseCenter e.baseRadius)
        (hvD : PDE.vecEuclideanNorm (v - D.rootCenter) < 1.85 * D.rootRadius) :
        e ∈ (c.st h).pending := (A.pending h hh e ⟨v, hv, hnearD v hvD⟩).mpr he
    rcases hzr with hzB | hzH
    · exact hmat (hback z hzB (h185 z hzD)) (Or.inl hzB)
    obtain ⟨H, hH, hzH⟩ := mem_iUnion₂.mp hzH
    obtain ⟨⟨v, hvH, hvB⟩, hzH⟩ := mem_iUnion.mp hzH
    have heq : H = D := hF'.disjoint H hH D hD' ⟨z, hzH, hzD⟩
    subst heq
    refine hmat (hback v hvB hvH) (Or.inr ?_)
    exact mem_iUnion₂.mpr ⟨H, hD, mem_iUnion.mpr ⟨⟨v, hvH, hvB⟩, hzD⟩⟩
  · rw [← A.rho h hh y (hnearD y (h185 y hy)), A.radius_eq,
      show c'.p.K.delta1 c'.p.α = c.p.K.delta1 c.p.α from
        congrArg (fun q : ConstructionParams d => q.K.delta1 q.α) A.p]
    exact hρ

end MaskAgree

end IsotropicDrift.Construction

end

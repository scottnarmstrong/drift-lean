/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Scales
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent

/-!
# Holes and obstacles of two hierarchies which agree near a point (Section 11)

Two admissible hierarchies whose labels with centres near a point agree have there the same
holes with the same root generations, the same union of holes and the same old obstacle.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The two label families contain the same labels with centre within Euclidean distance `M`
of `x`. -/
@[expose] def SubLocLabels (H H' : Set (Label d)) (x : Vec d) (M : ℝ) : Prop :=
  ∀ β : Label d, vecEuclideanNorm (β.center - x) ≤ M → (β ∈ H ↔ β ∈ H')

theorem SubLocLabels.symm {H H' : Set (Label d)} {x : Vec d} {M : ℝ}
    (h : SubLocLabels H H' x M) : SubLocLabels H' H x M := fun β hβ => (h β hβ).symm

/-- Agreement of labels near `x` gives agreement near `y`. -/
theorem SubLocLabels.shift {H H' : Set (Label d)} {x y : Vec d} {M M' : ℝ}
    (h : SubLocLabels H H' x M) (hxy : vecEuclideanNorm (y - x) + M' ≤ M) :
    SubLocLabels H H' y M' := by
  intro β hβ
  refine h β ?_
  have := norm_sub_triangle β.center y x
  linarith only [this, hxy, hβ]

theorem SubLocLabels.mono {H H' : Set (Label d)} {x : Vec d} {M M' : ℝ}
    (h : SubLocLabels H H' x M) (hM : M' ≤ M) : SubLocLabels H H' x M' :=
  fun β hβ => h β (hβ.trans hM)

theorem subLoc_norm_self (x : Vec d) : vecEuclideanNorm (x - x) = 0 := by
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]

theorem subLoc_mem_eBall_self (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ eBall x r := by
  change vecEuclideanNorm (x - x) < r
  rwa [subLoc_norm_self]

namespace SubLocScales

theorem r_pos {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    (_ : SubLocScales κ p kit) (n : ℕ) : 0 < p.S.r n := hierarchy_radius_pos p.S n

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit)

include F

theorem dim : 3 ≤ d := F.base.facts.dim

theorem fourteen_le_cRad : (14 : ℝ) ≤ cRad d := by
  have h12 : (12 : ℝ) ^ 1 ≤ 12 ^ d :=
    pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) F.dim)
  unfold cRad
  linarith only [h12]

theorem cRad_le_cAttach : cRad d ≤ cAttach d :=
  ((cRad_lt_mAttach_pow_lt_cAttach F.dim).1.trans (cRad_lt_mAttach_pow_lt_cAttach F.dim).2).le

variable {n : ℕ} {H H' : Set (Label d)}

omit F in
theorem cRad_radius_le (_ : SubLocScales κ p kit) (hH : IsAdmissibleHierarchy p.S n H)
    {β : Label d} (hβ : β ∈ H) : cRad d * β.radius ≤ p.S.r n := by
  obtain ⟨_, _, hgen⟩ := hH.1.1 β hβ
  refine (hH.2.2.1 β hβ).2.trans ?_
  have h1 : p.S.r (β.generation - 1) ^ (-(2.25 * p.K.tau p.α)) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos
      ((by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r p.S _)) ?_
    have := (RecLocScales.recLoc_tau_pos (p := p)).le
    linarith only [this]
  exact (mul_le_of_le_one_left (hierarchy_radius_pos p.S _).le h1).trans
    (hierarchy_radius_mono p.S hgen)

omit F in
theorem label_radius_pos (_ : SubLocScales κ p kit) (hH : IsAdmissibleHierarchy p.S n H)
    {β : Label d} (hβ : β ∈ H) : 0 < β.radius := (hH.1.1 β hβ).1

theorem fourteen_label_radius_le (hH : IsAdmissibleHierarchy p.S n H) {β : Label d}
    (hβ : β ∈ H) : 14 * β.radius ≤ p.S.r n :=
  (mul_le_mul_of_nonneg_right F.fourteen_le_cRad (F.label_radius_pos hH hβ).le).trans
    (F.cRad_radius_le hH hβ)

/-- A centred list `(x_β, ρ_β)` with `r̃_β ≤ ρ_β ≤ A r̃_β` is rescaled. -/
theorem rescaled (hH : IsAdmissibleHierarchy p.S n H) {A : ℝ} {ρ : Label d → ℝ}
    (hlo : ∀ β ∈ H, β.radius ≤ ρ β) (hhi : ∀ β ∈ H, ρ β ≤ A * β.radius) (hA : 0 ≤ A) :
    IsRescaledList H A ((fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' H) := by
  constructor
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    cases he
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ha, hlo a ha, hhi a ha, ?_⟩
    change vecEuclideanNorm (a.center - a.center) ≤ _
    rw [subLoc_norm_self]
    exact mul_nonneg hA (F.label_radius_pos hH ha).le

/-- **`p.fixed`(f)**: two centred lists over hierarchies which agree within `M` of `x` have the
same retained balls near `x`. -/
theorem ballsMeeting_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {A : ℝ} {ρ : Label d → ℝ} (hA1 : 1 ≤ A)
    (hA2 : A ≤ 2 * cAttach d) (hlo : ∀ β : Label d, 0 < β.radius → β.radius ≤ ρ β)
    (hhi : ∀ β : Label d, 0 < β.radius → ρ β ≤ A * β.radius) {x : Vec d} {s M : ℝ}
    (hlab : SubLocLabels H H' x M) (hs : s + 2 * p.S.r n ≤ M) :
    ballsMeeting (eBall x s)
        (obstacleBalls 2.50 ((fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' H)) =
      ballsMeeting (eBall x s)
        (obstacleBalls 2.50 ((fun β : Label d => (⟨β, β.center, ρ β⟩ : LBall d)) '' H')) := by
  have hr := F.r_pos n
  have hrs (J : Set (Label d)) (hJ : IsAdmissibleHierarchy p.S n J) :=
    F.rescaled hJ (ρ := ρ) (fun β hβ => hlo β (F.label_radius_pos hJ hβ))
      (fun β hβ => hhi β (F.label_radius_pos hJ hβ)) (zero_le_one.trans hA1)
  refine F.base.fixed n H hH A hA1 hA2 _ (hrs H hH) 2.50 (by norm_num) le_rfl H' _ hH'
    (hrs H' hH') _ ?_
  have key (β : Label d) (hβ : eucInfDist β.center (eBall x s) ≤ ENNReal.ofReal (p.S.r n)) :
      (β ∈ H ↔ β ∈ H') := by
    have hlt : eucInfDist β.center (eBall x s) < ENNReal.ofReal (2 * p.S.r n) :=
      hβ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hr]))
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hyE, hy⟩ := iInf_lt_iff.mp hy
    have hy1 : vecEuclideanNorm (β.center - y) < 2 * p.S.r n :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    have hy2 : vecEuclideanNorm (y - x) < s := hyE
    have htri := norm_sub_triangle β.center y x
    exact hlab β (by linarith only [htri, hy1, hy2, hs])
  ext b
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hb⟩
    exact ⟨⟨β, (key β hb).mp hβ, rfl⟩, hb⟩
  · rintro ⟨⟨β, hβ, rfl⟩, hb⟩
    exact ⟨⟨β, (key β hb).mpr hβ, rfl⟩, hb⟩

/-- The retained balls of the old obstacle meeting `B_s(x)` agree. -/
theorem oldMeeting_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {x : Vec d} {s M : ℝ}
    (hlab : SubLocLabels H H' x M) (hs : s + 2 * p.S.r n ≤ M) :
    ballsMeeting (eBall x s) (obstacleBalls 2.50 (nominalList H)) =
      ballsMeeting (eBall x s) (obstacleBalls 2.50 (nominalList H')) := by
  have h14 := F.fourteen_le_cRad
  exact F.ballsMeeting_eq hH hH' (A := 1) (ρ := fun β => β.radius) le_rfl
    (by linarith only [h14, F.cRad_le_cAttach]) (fun _ _ => le_rfl)
    (fun β _ => (one_mul _).symm.le) hlab hs

/-- The retained balls of the hole lists meeting `B_s(x)` agree. -/
theorem holeMeeting_eq (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {x : Vec d} {s M : ℝ}
    (hlab : SubLocLabels H H' x M) (hs : s + 2 * p.S.r n ≤ M) :
    ballsMeeting (eBall x s) (obstacleBalls 2.50 (holeList H)) =
      ballsMeeting (eBall x s) (obstacleBalls 2.50 (holeList H')) := by
  have h14 := F.fourteen_le_cRad
  refine F.ballsMeeting_eq hH hH' (A := 1.2 * cRad d) (ρ := fun β => 1.2 * (cRad d * β.radius))
    (by linarith only [h14]) (by linarith only [h14, F.cRad_le_cAttach]) (fun β hβ => ?_)
    (fun β _ => (mul_assoc _ _ _).symm.le) hlab hs
  have := mul_le_mul_of_nonneg_right h14 hβ.le
  linarith only [this, hβ]

end SubLocScales

/-- A component of `⋃ Bs` contained in `E` is a component of `⋃ Bs'`, if the balls meeting `E`
agree. -/
theorem subLoc_component_transfer {Bs Bs' : Set (LBall d)} {E : Set (Vec d)}
    (hE : ballsMeeting E Bs = ballsMeeting E Bs') {x : Vec d} (hx : x ∈ ballsUnion Bs)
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
    eBall_isOpen B.center B.radius).connectedComponentIn
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨x, mem_connectedComponentIn hx', hxC⟩ ?_
  rintro y ⟨hyC, hy⟩
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
  obtain ⟨z, hzB, hzC⟩ := mem_closure_iff.mp hyC B.ball (eBall_isOpen _ _) hyB
  have hB' : B ∈ ballsMeeting E Bs := hE.symm ▸ ⟨hB, z, hzB, hsub hzC⟩
  have hBW : B.ball ⊆ ballsUnion Bs := fun w hw => mem_iUnion₂.mpr ⟨B, hB'.1, hw⟩
  have hBz : B.ball ⊆ connectedComponentIn (ballsUnion Bs) z :=
    (eBall_preconnected B.center B.radius).subset_connectedComponentIn hzB hBW
  rw [hC, connectedComponentIn_eq hzC]
  exact hBz hyB

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {H H' : Set (Label d)}

include F

theorem hole_radius_pos (hH : IsAdmissibleHierarchy p.S n H) {D : Hole d} (hD : D ∈ holes p H) :
    0 < D.rootRadius := by
  obtain ⟨⟨β, hβ, _, hR, _⟩, _⟩ := F.holeRoots n H hH D hD
  rw [hR]
  have h14 := F.fourteen_le_cRad
  have := F.label_radius_pos hH hβ
  exact mul_pos (by norm_num) (mul_pos (by linarith only [h14]) this)

theorem hole_radius_le (hH : IsAdmissibleHierarchy p.S n H) {D : Hole d} (hD : D ∈ holes p H) :
    D.rootRadius ≤ p.S.r n := (F.holeRoots n H hH D hD).2.1

theorem hole_subset_ball (hH : IsAdmissibleHierarchy p.S n H) {D : Hole d}
    (hD : D ∈ holes p H) : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius) :=
  (F.holeRoots n H hH D hD).2.2.2

theorem hole_center_mem (hH : IsAdmissibleHierarchy p.S n H) {D : Hole d}
    (hD : D ∈ holes p H) : D.rootCenter ∈ D.carrier :=
  (F.holeRoots n H hH D hD).2.2.1 (subLoc_mem_eBall_self _ (F.hole_radius_pos hH hD))

/-- A hole rooted at `x_D` is a hole of any admissible hierarchy which agrees within `6 r_n` of
`x_D`, with the same root generations (`p.fixed`(f)). -/
theorem hole_transfer (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H) {M : ℝ}
    (hlab : SubLocLabels H H' D.rootCenter M) (hM : 6 * p.S.r n ≤ M) :
    D ∈ holes p H' ∧ ∀ k, HasRootGeneration (obstacleBalls 2.50 (holeList H)) D k →
      HasRootGeneration (obstacleBalls 2.50 (holeList H')) D k := by
  have hr := F.r_pos n
  have hrD := F.hole_radius_pos hH hD
  have hrad := F.hole_radius_le hH hD
  have hsub := F.hole_subset_ball hH hD
  have hroot := F.hole_center_mem hH hD
  have heq := F.holeMeeting_eq hH hH' (s := 3 * p.S.r n) hlab (by linarith only [hM, hr])
  set Bs := obstacleBalls 2.50 (holeList H) with hBs
  set Bs' := obstacleBalls 2.50 (holeList H') with hBs'
  have hinE : D.carrier ⊆ eBall D.rootCenter (3 * p.S.r n) := fun y hy => by
    have h0 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hsub hy
    change vecEuclideanNorm (y - D.rootCenter) < 3 * p.S.r n
    linarith only [h0, hrad, hr]
  have hcenterE : D.rootCenter ∈ eBall D.rootCenter (3 * p.S.r n) := hinE hroot
  -- the transfer of a root ball of `D`
  have transfer (R : LBall d) (hR : IsRootIn Bs D.carrier R) (hRc : D.rootCenter = R.center)
      (hRr : D.rootRadius = R.radius) : IsRootIn Bs' D.carrier R := by
    obtain ⟨hRB, hRroot, hRsub⟩ := hR
    have hRball : D.rootCenter ∈ R.ball := by
      change vecEuclideanNorm (D.rootCenter - R.center) < R.radius
      rw [← hRc, subLoc_norm_self, ← hRr]
      exact hrD
    have hRB' : R ∈ Bs' := by
      have h0 : R ∈ ballsMeeting (eBall D.rootCenter (3 * p.S.r n)) Bs' :=
        heq ▸ ⟨hRB, D.rootCenter, hRball, hcenterE⟩
      exact h0.1
    refine ⟨hRB', ?_, hRsub⟩
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨hw, hwhigh⟩
    obtain ⟨B, ⟨hB, hgen⟩, hwB⟩ := mem_iUnion₂.mp hwhigh
    have hwE : w ∈ eBall D.rootCenter (3 * p.S.r n) := by
      have h0 : vecEuclideanNorm (w - R.center) < 2.4 * R.radius := hw
      rw [← hRc, ← hRr] at h0
      change vecEuclideanNorm (w - D.rootCenter) < 3 * p.S.r n
      linarith only [h0, hrad, hr]
    have hB' : B ∈ ballsMeeting (eBall D.rootCenter (3 * p.S.r n)) Bs :=
      heq.symm ▸ ⟨hB, w, hwB, hwE⟩
    have hmem : w ∈ eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation :=
      ⟨hw, mem_iUnion₂.mpr ⟨B, ⟨hB'.1, hgen⟩, hwB⟩⟩
    rw [hRroot] at hmem
    exact hmem
  obtain ⟨⟨y, hy, hyD⟩, R, hR, hRc, hRr⟩ := hD
  change y ∈ ballsUnion Bs at hy
  change connectedComponentIn (ballsUnion Bs) y = D.carrier at hyD
  have hrootD : D.rootCenter ∈ connectedComponentIn (ballsUnion Bs) y := hyD.symm ▸ hroot
  have hcc : connectedComponentIn (ballsUnion Bs) D.rootCenter = D.carrier :=
    (connectedComponentIn_eq hrootD).symm.trans hyD
  have hrootW : D.rootCenter ∈ ballsUnion Bs := connectedComponentIn_subset _ _ hrootD
  have htr := subLoc_component_transfer heq hrootW (hcc ▸ hinE)
  refine ⟨⟨⟨D.rootCenter, htr.1, htr.2.trans hcc⟩, R, transfer R hR hRc hRr, hRc, hRr⟩, ?_⟩
  rintro k ⟨R₁, hR₁, hc₁, hr₁, hk⟩
  exact ⟨R₁, transfer R₁ hR₁ hc₁ hr₁, hc₁, hr₁, hk⟩

/-- The root generation of a common hole is the same for the two hierarchies. -/
theorem holeGen_transfer (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {D : Hole d} (hD : D ∈ holes p H) {M : ℝ}
    (hlab : SubLocLabels H H' D.rootCenter M) (hM : 6 * p.S.r n ≤ M) :
    holeGen p H D = holeGen p H' D := by
  have h1 := F.hole_transfer hH hH' hD hlab hM
  have h2 := F.hole_transfer hH' hH h1.1 hlab.symm hM
  unfold holeGen holeRootGen
  exact congrArg sInf (Set.ext fun k => ⟨h1.2 k, h2.2 k⟩)

/-- The unions of the holes agree at a point near which the labels agree within `8 r_n`. -/
theorem mem_holeUnion_transfer {st st' : State d} (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {x : Vec d} {M : ℝ}
    (hlab : SubLocLabels st.labels st'.labels x M) (hM : 8 * p.S.r n ≤ M)
    (hx : x ∈ holeUnion p st) : x ∈ holeUnion p st' := by
  obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx
  have hr := F.r_pos n
  have h1 : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
    F.hole_subset_ball hH hD hxD
  have h2 := F.hole_radius_le hH hD
  have hlab' : SubLocLabels st.labels st'.labels D.rootCenter (6 * p.S.r n) := by
    refine hlab.shift ?_
    rw [vecEuclideanNorm_sub_comm]
    linarith only [h1, h2, hM, hr]
  exact mem_iUnion₂.mpr ⟨D, (F.hole_transfer hH hH' hD hlab' le_rfl).1, hxD⟩

/-- The closures of the unions of two families of holes agree at points near which the labels
agree. -/
theorem mem_closure_holeUnion_transfer {st st' : State d}
    (hH : IsAdmissibleHierarchy p.S n st.labels)
    (hH' : IsAdmissibleHierarchy p.S n st'.labels) {x : Vec d} {M : ℝ}
    (hlab : SubLocLabels st.labels st'.labels x M) (hM : 10 * p.S.r n ≤ M)
    (hx : x ∈ closure (holeUnion p st)) : x ∈ closure (holeUnion p st') := by
  have hr := F.r_pos n
  rw [mem_closure_iff] at hx ⊢
  intro O hO hxO
  obtain ⟨y, ⟨hyO, hyB⟩, hy⟩ := hx (O ∩ eBall x (p.S.r n))
    (hO.inter (eBall_isOpen _ _)) ⟨hxO, subLoc_mem_eBall_self x hr⟩
  have hy1 : vecEuclideanNorm (y - x) < p.S.r n := hyB
  have hlab' : SubLocLabels st.labels st'.labels y (8 * p.S.r n) :=
    hlab.shift (by linarith only [hy1, hM, hr])
  exact ⟨y, hyO, F.mem_holeUnion_transfer hH hH' hlab' le_rfl hy⟩

/-- The old obstacles agree at a point near which the labels agree within `3 r_n`. -/
theorem mem_oldObstacle_transfer {H H' : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {x : Vec d} {M : ℝ}
    (hlab : SubLocLabels H H' x M) (hM : 3 * p.S.r n ≤ M)
    (hx : x ∈ oldObstacle p H) : x ∈ oldObstacle p H' := by
  have hr := F.r_pos n
  have heq := F.oldMeeting_eq hH hH' (s := p.S.r n) hlab (by linarith only [hM, hr])
  change x ∈ ballsUnion (obstacleBalls 2.50 (nominalList H)) at hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  have h : B ∈ ballsMeeting (eBall x (p.S.r n)) (obstacleBalls 2.50 (nominalList H')) :=
    heq ▸ ⟨hB, x, hxB, subLoc_mem_eBall_self x hr⟩
  exact mem_iUnion₂.mpr ⟨B, h.1, hxB⟩

/-- `V_ext` agrees at a point near which the labels agree within `5 r_n`. -/
theorem mem_Vext_transfer {H H' : Set (Label d)} (hH : IsAdmissibleHierarchy p.S n H)
    (hH' : IsAdmissibleHierarchy p.S n H') {x : Vec d} {M : ℝ}
    (hlab : SubLocLabels H H' x M) (hM : 5 * p.S.r n ≤ M)
    (hx : x ∈ Vext p H) : x ∈ Vext p H' := by
  have hr := F.r_pos n
  intro hcl
  refine hx ?_
  rw [mem_closure_iff] at hcl ⊢
  intro O hO hxO
  obtain ⟨y, ⟨hyO, hyB⟩, hy⟩ := hcl (O ∩ eBall x (p.S.r n))
    (hO.inter (eBall_isOpen _ _)) ⟨hxO, subLoc_mem_eBall_self x hr⟩
  have hy1 : vecEuclideanNorm (y - x) < p.S.r n := hyB
  have hlab' : SubLocLabels H' H y (3 * p.S.r n) :=
    hlab.symm.shift (by linarith only [hy1, hM, hr])
  exact ⟨y, hyO, F.mem_oldObstacle_transfer hH' hH hlab' le_rfl hy⟩

end SubLocScales

end IsotropicDrift.Construction

end

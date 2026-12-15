/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsLocal.LocalMerges
public import IsotropicDrift.Construction.Locality
import IsotropicDrift.Proofs.RecordsLocal.LocalRecords
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.FixedObstacle.Decision

/-!
# Admission, labels and pending family near a set (Section 13)

The tests (T1)–(T3) of the groups near `U` agree, so the admitted groups, the new labels and the
pending family meeting `U` are the same for two histories agreeing near `U`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RecordsAgree

variable {c c' : RepairCtx d} {U : Set (PDE.Vec d)} {n : ℕ} (A : RecordsAgree c c' U n)

include A

/-- The geometry of a group near `U`: its candidates and cores are small and lie in it, and
the records of its ancestry have their raw clusters in it. -/
theorem group_geometry (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n) :
    (∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n ∧
      α.radius ≤ c.p.S.r n ∧ α.carrier ⊆ γ.carrier) ∧
    (∀ co ∈ groupCores γ, co.radius ≤ c.p.S.r n ∧ 0 ≤ co.radius ∧ co.center ∈ γ.carrier) ∧
    ∀ q ∈ groupRecords γ, c.cluster q ⊆ γ.carrier ∧ (c.cluster q).Nonempty := by
  have hI := A.scales.inputs c rfl n hn (A.adm n le_rfl) A.count
  have hr := hierarchy_radius_pos c.p.S n
  have hr1 : 1 ≤ c.p.S.r n :=
    (by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S n)
  have hτ := (RecLocScales.recLoc_tau_pos (p := c.p))
  have hlow := ((A.scales.sizes c rfl n hn (A.adm n le_rfl) A.count).2.2 γ hγ).1
  have hru : c.p.S.r n ≤ 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1) := by
    refine le_trans ?_ hlow
    conv_lhs => rw [← Real.rpow_one (c.p.S.r n)]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hτ])
  have hcand (α : CandBall d) (hα : α ∈ γ.ancestry) :
      α ∈ c.candidates (c.activeAfter n) n ∧ α.radius ≤ c.p.S.r n ∧
        α.carrier ⊆ γ.carrier := by
    obtain ⟨hα', _, hsub⟩ := c.group_ancestor hI.2.2.2 hγ hα
    have hs := ((A.sizes hn).2.1 α hα').2
    refine ⟨hα', hs, fun x hx => hsub ?_⟩
    exact le_trans (show PDE.vecEuclideanNorm (x - α.center) ≤ α.radius from hx)
      (hs.trans hru)
  have hcore (α : CandBall d) (hα : α ∈ γ.ancestry) (co : CoreBall d)
      (hco : co ∈ α.ancestry) :
      co ∈ c.cores (c.activeAfter n) n ∧ co.carrier ⊆ α.carrier := by
    obtain ⟨hco', hsub⟩ := c.candidate_ancestor hI.2.2.1 (hcand α hα).1 hco
    have h0 := A.core_radius_nonneg hn hco'
    refine ⟨hco', fun x hx => hsub ?_⟩
    exact le_trans (show PDE.vecEuclideanNorm (x - co.center) ≤ co.radius from hx)
      (le_mul_of_one_le_left h0 (Real.one_le_rpow hr1 (by positivity)))
  have hcores (co : CoreBall d) (hco : co ∈ groupCores γ) :
      ∃ α ∈ γ.ancestry, co ∈ α.ancestry := by
    obtain ⟨α, hα, h⟩ := mem_iUnion₂.mp hco
    exact ⟨α, hα, h⟩
  refine ⟨hcand, fun co hco => ?_, fun q hq => ?_⟩
  · obtain ⟨α, hα, hcoα⟩ := hcores co hco
    obtain ⟨hco', hsub⟩ := hcore α hα co hcoα
    have h0 := A.core_radius_nonneg hn hco'
    refine ⟨(A.sizes hn).1 co hco', h0, (hcand α hα).2.2 (hsub ?_)⟩
    change PDE.vecEuclideanNorm (co.center - co.center) ≤ co.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact h0
  · obtain ⟨co, hco, hqco⟩ := hq
    obtain ⟨α, hα, hcoα⟩ := hcores co hco
    obtain ⟨hco', hsub⟩ := hcore α hα co hcoα
    set u := max (2.3 * c.aRad (n + 1 - 5))
      (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) with hu
    have hu0 : 0 ≤ u := le_trans (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (hierarchy_radius_pos c.p.S _).le _)) hr.le) (le_max_right _ _)
    obtain ⟨hrec, _, _, hcl⟩ := c.core_record hu0 hI.1 (A.adm n le_rfl) (le_max_right _ _)
      hco' hqco
    exact ⟨fun x hx => (hcand α hα).2.2 (hsub (hcl hx)),
      UpdateRecords.IsRecord.cluster_nonempty hrec.2 (A.bRad_pos_of _)⟩

private theorem repairBall_near (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n)
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) {x : PDE.Vec d}
    (hx : x ∈ repairBall γ) : RecNear U (0.52 * c.p.S.r (n + 1)) x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hs := ((A.sizes hn).2.2 γ hγ).2
  have h1 : PDE.vecEuclideanNorm (x - γ.center) < 2 * γ.radius := hx
  exact hc.step h1.le (by linarith only [hs, hT])

private theorem t1_mp {γ : GroupBall d}
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) (h : c.T1 n γ) : c'.T1 n γ := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  intro k h9 h5
  have hk : k ≤ n := by omega
  refine le_trans (encard_le_encard ?_) (le_trans (h k h9 h5) (le_of_eq ?_))
  swap
  · exact congrArg (fun q : ConstructionParams d => ((20 + q.S.capN (k + 8) : ℕ) : ℕ∞)) A.p.symm
  rintro q ⟨hq, p, hp, hpc⟩
  rw [A.radius_eq] at hpc
  have hdist : dist p γ.center < 1.5 * c.p.S.r (n + 1) := by
    refine (dist_pi_lt_iff (by positivity)).mpr fun i => ?_
    have hi := hpc i (mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hpn : RecNear U (2.01 * c.p.S.r (n + 1)) p := by
    obtain ⟨u, hu, hd⟩ := hc
    have htri := dist_triangle p γ.center u
    exact ⟨u, hu, by linarith only [htri, hd, hdist]⟩
  refine ⟨A.symm.recordsOfDate_transfer (h := k) hk hq hp hpn
    (by rw [A.radius_eq]; linarith only [hT]), p, ?_, hpc⟩
  rwa [A.recCluster_eq] at hp

private theorem theta_residual (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n)
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) :
    ∀ᵐ x ∂(volume.restrict (repairBall γ)),
      c.theta n γ x • c.eNew n x = c'.theta n γ x • c'.eNew n x := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hopen : IsOpen (repairBall γ) := isOpen_eBall _ _
  refine (ae_restrict_iff' hopen.measurableSet).mpr ?_
  filter_upwards [A.eNew] with x hx hxB
  have hxn := A.repairBall_near hn hγ hc hxB
  have hα (α : CandBall d) (hα : α ∈ γ.ancestry) :
      10000 * (cRad d * α.radius) ≤ c.p.S.r (n + 1) := by
    have h1 := ((A.group_geometry hn hγ).1 α hα).2.1
    have hC : 0 ≤ cRad d := by unfold cRad; positivity
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC) (by norm_num))
      (A.sep_le (le_refl n))
  rw [A.theta_eq hα (hxn.mono (by linarith only [hT])),
    hx (hxn.mono (by linarith only [hT]))]

private theorem t2_iff (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n)
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) : c.T2 n γ ↔ c'.T2 n γ := by
  have hae : ∀ᵐ x ∂(volume.restrict (coreExterior γ)),
      c.theta n γ x • c.eNew n x = c'.theta n γ x • c'.eNew n x :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset (A.theta_residual hn hγ hc)
  have h : eLpNorm (fun x => PDE.vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) =
      eLpNorm (fun x => PDE.vecEuclideanNorm (c'.theta n γ x • c'.eNew n x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) :=
    eLpNorm_congr_ae (hae.mono fun _ hx => congrArg PDE.vecEuclideanNorm hx)
  have hr : ENNReal.ofReal (c'.p.S.r (n + 1) ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (c.p.S.r (n + 1) ^ (1 / 2 : ℝ)) :=
    congrArg (fun q : ConstructionParams d => ENNReal.ofReal (q.S.r (n + 1) ^ (1 / 2 : ℝ))) A.p
  have hb : ENNReal.ofReal (2 * c'.p.S.eps (n + 1) * c'.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) =
      ENNReal.ofReal (2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) :=
    congrArg (fun q : ConstructionParams d =>
      ENNReal.ofReal (2 * q.S.eps (n + 1) * q.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))) A.p
  unfold RepairCtx.T2
  rw [h, hr, hb]

private theorem t3_mp (hn : 8 ≤ n) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter n) n)
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) (h : c.T3 n γ) : c'.T3 n γ := by
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hr := hierarchy_radius_pos c.p.S n
  have hsmall := A.small_r (le_refl n)
  have hset : coreExterior γ ∩ oldObstacle c'.p (c'.st n).labels =
      coreExterior γ ∩ oldObstacle c.p (c.st n).labels := by
    ext x
    refine and_congr_right fun hx => ?_
    exact (A.oldObstacle_iff ((A.repairBall_near hn hγ hc hx.1).mono
      (by linarith only [hT]))).symm
  refine ⟨?_, fun co hco x hx y hy y' hy' => ?_⟩
  · rw [hset]
    have hae : ∀ᵐ x ∂(volume.restrict (coreExterior γ ∩ oldObstacle c.p (c.st n).labels)),
        c.theta n γ x • c.eNew n x = c'.theta n γ x • c'.eNew n x :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans sdiff_subset)
        (A.theta_residual hn hγ hc)
    filter_upwards [h.1, hae] with x h0 he
    rw [← he]
    exact h0
  · obtain ⟨hcor, hco0, hcoc⟩ := (A.group_geometry hn hγ).2.1 co hco
    have hγr := ((A.sizes hn).2.2 γ hγ).2
    have hxco : PDE.vecEuclideanNorm (x - co.center) ≤ 4 * co.radius := hx.2.1
    have hxn : RecNear U (0.53 * c.p.S.r (n + 1)) x := by
      have h1 : PDE.vecEuclideanNorm (co.center - γ.center) ≤ γ.radius := hcoc
      have htri := norm_sub_triangle x co.center γ.center
      exact hc.step (ρ := 4 * c.p.S.r n + c.p.S.r (n + 1) / 1000)
        (by linarith only [htri, h1, hxco, hcor, hγr])
        (by linarith only [hsmall, hT])
    have hxn' : RecNear U (2 * c.p.S.r (n + 1)) x := hxn.mono (by linarith only [hT])
    have hxK : x ∈ oldObstacle c.p (c.st n).labels := (A.oldObstacle_iff hxn').mpr hx.1
    have hbound := h.2 co hco x ⟨hxK, hx.2⟩
    have hsub : connectedComponentIn (oldObstacle c.p (c.st n).labels) x ⊆
        eBall x (c.p.S.r (n + 1) / 50) := by
      intro z hz
      have h1 := hbound z hz x (mem_connectedComponentIn hxK)
      have hg : gammaStar c.p.S ≤ 1 := by
        unfold gammaStar
        refine Real.rpow_le_one_of_one_le_of_nonpos
          ((by norm_num : (1 : ℝ) ≤ 3).trans (UpdateRecords.three_le_r c.p.S 0)) ?_
        have := (RecLocScales.recLoc_tau_pos (p := c.p)).le
        linarith only [this]
      have h2 : min (gammaStar c.p.S)
            (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) * co.radius ≤ c.p.S.r n :=
        le_trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hg) hco0)
          (by rw [one_mul]; exact hcor)
      change PDE.vecEuclideanNorm (z - x) < c.p.S.r (n + 1) / 50
      linarith only [h1, h2, hsmall, hr]
    have hcc := A.oldComponent_eq hxn' hxK hsub
    rw [hcc] at hy hy'
    refine (hbound y hy y' hy').trans (le_of_eq ?_)
    exact congrArg (fun q : ConstructionParams d => min (gammaStar q.S)
      (q.S.r (n + 1 - 9) ^ (-(0.25 * q.K.tau q.α))) * co.radius) A.p.symm

/-- An admitted group near `U` is admitted for both histories. -/
theorem admitted_mem {γ : GroupBall d} (hγ : γ ∈ c.admitted n)
    (hc : RecNear U (0.51 * c.p.S.r (n + 1)) γ.center) : γ ∈ c'.admitted n := by
  obtain ⟨h9, hg, h1, h2, h3⟩ := hγ
  have hn : 8 ≤ n := by omega
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have h0 := ((A.sizes hn).2.2 γ hg).1
  have hmem : γ.center ∈ γ.carrier := by
    change PDE.vecEuclideanNorm (γ.center - γ.center) ≤ γ.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact h0
  have hg' := (A.groups_agree hn γ ⟨_, hmem, hc.mono (by linarith only [hT])⟩).mp hg
  exact ⟨h9, hg', A.t1_mp hc h1, (A.t2_iff hn hg hc).mp h2, A.t3_mp hn hg hc h3⟩

/-- An admitted group meeting the neighbourhood of `U` of radius `T/2` is admitted for both
histories. -/
theorem admitted_of_meets {γ : GroupBall d} (hγ : γ ∈ c.admitted n) {x : PDE.Vec d}
    (hx : x ∈ γ.carrier) (hxn : RecNear U (0.5 * c.p.S.r (n + 1)) x) : γ ∈ c'.admitted n := by
  have hn : 8 ≤ n := by
    have := hγ.1
    omega
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hs := ((A.sizes hn).2.2 γ hγ.2.1).2
  have h1 : PDE.vecEuclideanNorm (x - γ.center) ≤ γ.radius := hx
  rw [PDE.vecEuclideanNorm_sub_comm] at h1
  exact A.admitted_mem hγ (hxn.step (h1.trans hs) (by linarith only [hT]))

/-- The new labels meeting `U` agree. -/
theorem newLabels_mem {β : Label d} (hβ : β ∈ c.newLabels n)
    (hm : (eBall β.center β.radius ∩ U).Nonempty) : β ∈ c'.newLabels n := by
  obtain ⟨γ, hγ, α, hα, rfl⟩ := hβ
  have hn : 8 ≤ n := by
    have := hγ.1
    omega
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hsmall := A.small_r (le_refl n)
  obtain ⟨hα', hαr, hsub⟩ := (A.group_geometry hn hγ.2.1).1 α hα
  obtain ⟨x, hx, hxU⟩ := hm
  have h1 : PDE.vecEuclideanNorm (x - α.center) < α.radius := hx
  rw [PDE.vecEuclideanNorm_sub_comm] at h1
  have hcn : RecNear U (0.5 * c.p.S.r (n + 1)) α.center :=
    (recNear_of_mem (s := c.p.S.r (n + 1) / 100) hxU (by positivity)).step
      (h1.le.trans hαr) (by linarith only [hsmall, hT])
  have hmem : α.center ∈ α.carrier := by
    change PDE.vecEuclideanNorm (α.center - α.center) ≤ α.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ((A.sizes hn).2.1 α hα').1.le
  exact ⟨γ, A.admitted_of_meets hγ (hsub hmem) hcn, α, hα, rfl⟩

private theorem continuing_mem {e : PendingEntry d} (he : e ∈ c.continuing n)
    (hm : (eBall e.baseCenter e.baseRadius ∩ U).Nonempty) : e ∈ c'.continuing n := by
  obtain ⟨q, hq, y, r, hball, rfl⟩ := he
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  obtain ⟨hqA, hdate, hadm⟩ := hq
  obtain ⟨hrec, hqn, _⟩ := UpdateRecords.activeAfter_record hqA
  have hbpos := A.bRad_pos_of q.date
  obtain ⟨x, hx, hxU⟩ := hm
  obtain ⟨p, hp⟩ := UpdateRecords.IsRecord.cluster_nonempty hrec hbpos
  have hbase : c.IsBase q (n + 1) (recordBase q (n + 1) y r) := ⟨y, r, hball, rfl⟩
  have hxB : x ∈ recordBase q (n + 1) y r := hx
  have hpx := UpdateRecords.base_near_cluster (lt_of_lt_of_le (by norm_num) A.dim) hqA hbpos
    hbase hxB hp
  have hA := A.aRad_le hqn
  have hpn : RecNear U (0.47 * c.p.S.r (n + 1)) p := by
    rw [PDE.vecEuclideanNorm_sub_comm] at hpx
    exact (recNear_of_mem (s := c.p.S.r (n + 1) / 1000) hxU (by positivity)).step hpx
      (by linarith only [hA, hT])
  have hqA' := A.active_transfer hqA hp hpn (by linarith only [hT])
  refine ⟨q, ⟨hqA', hdate, fun γ hγ hqγ => ?_⟩, y, r,
    (A.recIsLeastBallOf_iff q y r).mpr hball, rfl⟩
  have hn : 8 ≤ n := by
    have := hγ.1
    omega
  have hcl := ((A.symm.group_geometry hn hγ.2.1).2.2 q hqγ).1
  rw [A.recCluster_eq] at hcl
  have hγ' : γ ∈ c.admitted n := by
    refine A.symm.admitted_of_meets hγ (hcl hp) ?_
    rw [A.radius_eq]
    exact hpn.mono (by linarith only [hT])
  exact hadm γ hγ' hqγ

private theorem omissions_mem {e : PendingEntry d} (he : e ∈ c.omissions n)
    (hm : (eBall e.baseCenter e.baseRadius ∩ U).Nonempty) : e ∈ c'.omissions n := by
  obtain ⟨h9, α, hα, hqual, q, hveto, rfl⟩ := he
  have hn : 8 ≤ n := by omega
  have hT := hierarchy_radius_pos c.p.S (n + 1)
  have hsmall := A.small_r (le_refl n)
  have hsep := A.sep_le (le_refl n)
  obtain ⟨x, hx, hxU⟩ := hm
  have h1 : PDE.vecEuclideanNorm (x - α.center) < 6 * (cRad d * α.radius) := hx
  rw [PDE.vecEuclideanNorm_sub_comm] at h1
  have hαr := ((A.sizes hn).2.1 α hα).2
  have hC : 0 ≤ cRad d := by unfold cRad; positivity
  have hcn : RecNear U (0.7 * c.p.S.r (n + 1)) α.center :=
    (recNear_of_mem (s := c.p.S.r (n + 1) / 100) hxU (by positivity)).step
      (ρ := 6 * (cRad d * c.p.S.r n))
      (h1.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαr hC) (by norm_num)))
      (by linarith only [hsep, hT])
  have hmem : α.center ∈ α.carrier := by
    change PDE.vecEuclideanNorm (α.center - α.center) ≤ α.radius
    rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact ((A.sizes hn).2.1 α hα).1.le
  have hα' := (A.candidates_agree hn α ⟨_, hmem, hcn.mono (by linarith only [hT])⟩).mp hα
  exact ⟨h9, α, hα', hqual, q,
    (A.vetoes_iff hn hα (hcn.mono (by linarith only [hT])) q).mp hveto, rfl⟩

/-- The new pending entries whose base meets `U` agree. -/
theorem pendingNext_mem {e : PendingEntry d} (he : e ∈ c.pendingNext n)
    (hm : (eBall e.baseCenter e.baseRadius ∩ U).Nonempty) : e ∈ c'.pendingNext n := by
  rcases he with he | he
  · exact Or.inl (A.continuing_mem he hm)
  · exact Or.inr (A.omissions_mem he hm)

/-- **The reach of the step** (Section 13): two histories agreeing near `U` give the same new labels,
pending entries and records of date `n` meeting `U`. -/
theorem meeting_eq :
    labelsMeeting U (c.newLabels n) = labelsMeeting U (c'.newLabels n) ∧
    pendingMeeting U (c.pendingNext n) = pendingMeeting U (c'.pendingNext n) ∧
    {q ∈ c.recordsOfDate n | (c.cluster q ∩ U).Nonempty} =
      {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ U).Nonempty} := by
  refine ⟨?_, ?_, ?_⟩
  · ext β
    exact ⟨fun h => ⟨A.newLabels_mem h.1 h.2, h.2⟩, fun h => ⟨A.symm.newLabels_mem h.1 h.2, h.2⟩⟩
  · ext e
    exact ⟨fun h => ⟨A.pendingNext_mem h.1 h.2, h.2⟩,
      fun h => ⟨A.symm.pendingNext_mem h.1 h.2, h.2⟩⟩
  · have key {c c' : RepairCtx d} (A : RecordsAgree c c' U n) (q : Record d)
        (hq : q ∈ c.recordsOfDate n) (hm : (c.cluster q ∩ U).Nonempty) :
        q ∈ c'.recordsOfDate n ∧ (c'.cluster q ∩ U).Nonempty := by
      have hT := hierarchy_radius_pos c.p.S (n + 1)
      obtain ⟨p, hp, hpU⟩ := hm
      exact ⟨A.recordsOfDate_transfer le_rfl hq hp (recNear_of_mem hpU hT)
        (by linarith only [hT]), p, by rwa [A.recCluster_eq], hpU⟩
    ext q
    exact ⟨fun h => key A q h.1 h.2, fun h => key A.symm q h.1 h.2⟩

end RecordsAgree

end IsotropicDrift.Construction

end

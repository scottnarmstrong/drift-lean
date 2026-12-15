/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.RunObligations.InstallAssembly
import IsotropicDrift.Foundations.RunObligations.InstallCorrection
import IsotropicDrift.Foundations.RunObligations.InstallNeighborhood
import IsotropicDrift.Proofs.Merge.Repair

/-! # The installed Sobolev field pair (Section 13) -/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem install_weak_add {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : Vec d → ℝ}
    {Da Db : Vec d → Vec d} (ha : Continuous a) (hb : Continuous b)
    (hwa : HasWeakGradientOn univ a Da) (hwb : HasWeakGradientOn univ b Db)
    (hDa : ∀ K : Set (Vec d), Bornology.IsBounded K → GradMemLpOn K p Da)
    (hDb : ∀ K : Set (Vec d), Bornology.IsBounded K → GradMemLpOn K p Db) :
    HasWeakGradientOn univ (a + b) (Da + Db) := by
  have hl {D : Vec d → Vec d}
      (hD : ∀ K : Set (Vec d), Bornology.IsBounded K → GradMemLpOn K p D) (i : Fin d) :
      LocallyIntegrable (fun x => D x i) (volumeOn univ) := by
    rw [volumeOn, Measure.restrict_univ]
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    exact (hD K hK.isBounded i).integrable hp
  exact hwa.add hwb ha.locallyIntegrable hb.locallyIntegrable (hl hDa) (hl hDb)

private theorem RepairCtx.install_locallyFinite (c : RepairCtx d) (n : ℕ) (hd : 0 < d) :
    LocallyFinite (fun γ : c.admitted n => repairBall γ.1) := by
  intro x
  obtain ⟨V, hV, hx, hs⟩ := c.exists_install_neighborhood n hd x
  refine ⟨V, hV.mem_nhds hx, Set.Subsingleton.finite ?_⟩
  intro γ hγ γ' hγ'
  apply Subtype.ext
  change (repairBall γ.1 ∩ V).Nonempty at hγ
  change (repairBall γ'.1 ∩ V).Nonempty at hγ'
  exact hs ⟨γ.2, inter_comm (repairBall γ.1) V ▸ hγ⟩
    ⟨γ'.2, inter_comm (repairBall γ'.1) V ▸ hγ'⟩

private theorem install_support_subset {γ : GroupBall d} (hr : 0 < γ.radius) :
    closedEBall γ.center (1.49 * γ.radius) ⊆ repairBall γ := by
  intro x hx
  change vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius at hx
  change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
  linarith only [hx, hr]

private theorem install_primitive_ball_subset {γ : GroupBall d} (hr : 0 < γ.radius) :
    eBall γ.center (1.50 * γ.radius) ⊆ repairBall γ := by
  intro x hx
  change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius at hx
  change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
  linarith only [hx, hr]

private theorem install_support_subset_primitive_ball {γ : GroupBall d} (hr : 0 < γ.radius) :
    closedEBall γ.center (1.49 * γ.radius) ⊆ eBall γ.center (1.50 * γ.radius) := by
  intro x hx
  change vecEuclideanNorm (x - γ.center) ≤ 1.49 * γ.radius at hx
  change vecEuclideanNorm (x - γ.center) < 1.50 * γ.radius
  linarith only [hx, hr]

private theorem RepairCtx.install_correction_value (c : RepairCtx d) (n : ℕ)
    {γ : GroupBall d} (hr : 0 < γ.radius) (w : InstallWitness d)
    (hs : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (a : Vec d → ℝ) (x : Vec d) :
    c.zeta n γ x * ((w.u x - 1) * a x) = (c.gGroup n γ w x - 1) * a x := by
  by_cases hx : x ∈ repairBall γ
  · rw [RepairCtx.gGroup, ite_eq_left hx]
    ring
  · have hz := image_eq_zero_of_notMem_tsupport (f := c.zeta n γ)
      (fun ht => hx (install_support_subset hr (hs ht)))
    rw [RepairCtx.gGroup, ite_eq_right hx, hz, zero_mul, sub_self, zero_mul]

private theorem RepairCtx.install_primitive_value_ae (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    {γ : GroupBall d} (hr : 0 < γ.radius) (w : InstallWitness d)
    (hs : tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    {b : Vec d → ℝ} {i j : Fin d}
    (hb : b =ᵐ[volume.restrict (eBall γ.center (1.50 * γ.radius))]
      fun x => c.pGroup kit n γ w x i j) :
    (fun x => c.zeta n γ x * b x) =ᵐ[volume] fun x => c.haddGroup kit n γ w x i j := by
  let B := eBall γ.center (1.50 * γ.radius)
  have hm : MeasurableSet B :=
    (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
      |>.isOpen_preimage _ (isOpen_Iio (a := 1.50 * γ.radius))).measurableSet
  filter_upwards [(ae_restrict_iff' hm).mp hb] with x hx
  by_cases h : x ∈ B
  · rw [RepairCtx.haddGroup, ite_eq_left h]
    change c.zeta n γ x * b x = c.zeta n γ x * c.pGroup kit n γ w x i j
    rw [hx h]
  · have hz := image_eq_zero_of_notMem_tsupport (f := c.zeta n γ)
      (fun ht => h (install_support_subset_primitive_ball hr (hs ht)))
    change x ∉ eBall γ.center (1.50 * γ.radius) at h
    rw [RepairCtx.haddGroup, ite_eq_right h, hz, zero_mul, Matrix.zero_apply]

/-- A locally finite assembly adds the scalar and matrix corrections to the updated pair. -/
@[expose] noncomputable def installFieldPair {ι : Type*} (F : FieldPair d)
    (q : ι → W1pFunction (univ : Set (Vec d)) (2 * d : ℕ))
    (s : Fin d → Fin d → ι → W1pFunction (univ : Set (Vec d)) (2 * d : ℕ)) :
    FieldPair d where
  rho := F.rho + installSum q
  drho := F.drho + installSumGrad q
  h x i j := F.h x i j + installSum (s i j) x
  dh i j := F.dh i j + installSumGrad (s i j)

private theorem installFieldPair_isRepresentative {ι : Type*} (hd : 0 < d)
    (F : FieldPair d) (hF : F.IsRepresentative)
    (q : ι → W1pFunction (univ : Set (Vec d)) (2 * d : ℕ))
    (s : Fin d → Fin d → ι → W1pFunction (univ : Set (Vec d)) (2 * d : ℕ))
    {V : ι → Set (Vec d)} (hV : LocallyFinite V)
    (hqC : ∀ γ, Continuous (q γ).toFun) (hqS : ∀ γ, support (q γ).toFun ⊆ V γ)
    (hqD : ∀ γ, support (q γ).grad ⊆ V γ)
    (hsC : ∀ i j γ, Continuous (s i j γ).toFun) (hsS : ∀ i j γ, support (s i j γ).toFun ⊆ V γ)
    (hsD : ∀ i j γ, support (s i j γ).grad ⊆ V γ) :
    (installFieldPair F q s).IsRepresentative := by
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  let : Fact ((1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  obtain ⟨hq, hDq, hLpQ⟩ := installSum_regular q hV hqC hqS hqD
  have hs i j := installSum_regular (s i j) hV (hsC i j) (hsS i j) (hsD i j)
  have hFij (i j : Fin d) : Continuous (fun x => F.h x i j) :=
    hF.2.1.matrix_elem i j
  refine ⟨hF.1.add hq, continuous_matrix fun i j => (hFij i j).add (hs i j).1,
    install_weak_add hp hF.1 hq hF.2.2.1 hDq (fun K hK => (hF.2.2.2.2 K hK).1) hLpQ,
    ?_, ?_⟩
  · intro i j
    exact install_weak_add hp (hFij i j) (hs i j).1 (hF.2.2.2.1 i j) (hs i j).2.1
      (fun K hK => (hF.2.2.2.2 K hK).2 i j) (hs i j).2.2
  · intro K hK
    exact ⟨fun i => ((hF.2.2.2.2 K hK).1 i).add (hLpQ K hK i),
      fun i j k => ((hF.2.2.2.2 K hK).2 i j k).add ((hs i j).2.2 K hK k)⟩

private theorem install_sum_eq_selected {p : ℝ≥0∞} {ι : Type*}
    (v : ι → W1pFunction (univ : Set (Vec d)) p) {x : Vec d} (j : ι)
    (hv : ∀ k, k ≠ j → (v k).toFun x = 0) :
    installSum v x = (v j).toFun x := by
  classical
  show (∑ᶠ k, (v k).toFun x) = _
  rw [finsum_eq_sum_of_support_subset (s := {j}) _, Finset.sum_singleton]
  intro k hk
  apply Finset.mem_singleton.mpr
  by_contra hne
  exact hk (hv k hne)

private theorem install_sum_eq_zero {p : ℝ≥0∞} {ι : Type*}
    (v : ι → W1pFunction (univ : Set (Vec d)) p) {x : Vec d}
    (hv : ∀ k, (v k).toFun x = 0) :
    installSum v x = 0 := by
  simp only [installSum, hv, finsum_zero]

private theorem RepairCtx.install_factor_eq_of_selected (c : RepairCtx d) (kit : Kit d)
    (n : ℕ) (hd : 0 < d) (w : GroupBall d → InstallWitness d) {x : Vec d}
    (γ : c.admitted n) (hoff : ∀ γ' : c.admitted n, γ' ≠ γ → x ∉ repairBall γ'.1) :
    c.gAll n w x = c.gGroup n γ (w γ) x ∧
      c.hAddAll kit n w x = c.haddGroup kit n γ (w γ) x := by
  classical
  have hsub : (↑({γ.1} : Finset (GroupBall d)) : Set (GroupBall d)) ⊆ c.admitted n := by
    simpa only [Finset.coe_singleton, singleton_subset_iff] using γ.2
  have hg (k : GroupBall d) (hk : k ∈ c.admitted n) (hne : k ≠ γ.1) :
      x ∉ repairBall k := hoff ⟨k, hk⟩ (fun e => hne (congrArg Subtype.val e))
  constructor
  · rw [RepairCtx.gAll, finprod_mem_eq_prod_of_subset _ (t := {γ.1}) ?_ hsub,
      Finset.prod_singleton]
    intro k hk
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact hk.2 (by simp only [RepairCtx.gGroup, ite_eq_right (hg k hk.1 hne)])
  · rw [RepairCtx.hAddAll, finsum_mem_eq_sum_of_subset _ (t := {γ.1}) ?_ hsub,
      Finset.sum_singleton]
    intro k hk
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact hk.2 (by simp only [RepairCtx.haddGroup,
      ite_eq_right (fun hx => hg k hk.1 hne (install_primitive_ball_subset
        (c.install_radius_pos n hd hk.1) hx))])

private theorem RepairCtx.install_factor_eq_of_off (c : RepairCtx d) (kit : Kit d)
    (n : ℕ) (hd : 0 < d) (w : GroupBall d → InstallWitness d) {x : Vec d}
    (hoff : ∀ γ : c.admitted n, x ∉ repairBall γ.1) :
    c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0 := by
  refine ⟨finprod_mem_eq_one_of_forall_eq_one fun γ hγ => ?_,
    finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ => ?_⟩
  · simp only [RepairCtx.gGroup, ite_eq_right (hoff ⟨γ, hγ⟩)]
  · simp only [RepairCtx.haddGroup, ite_eq_right (fun hx => hoff ⟨γ, hγ⟩
      (install_primitive_ball_subset (c.install_radius_pos n hd hγ) hx))]

/-- Sobolev gluing for installation (Section 13). The incoming representative is
from Section 13. The witnesses use Section 13. The cutoff support is the
closed `1.49 R` ball of Section 13. The primitive has the `W^{1,2d}(B)` regularity of
Section 13, obtained by the inward sweep at Section 13. The fields are the continuous
representatives and the locally `L^{2d}` gradients. -/
theorem RepairCtx.exists_install_representative (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (hd : 3 ≤ d) (hUpd : (c.upd n).IsRepresentative)
    (w : GroupBall d → InstallWitness d)
    (hWitness : ∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ))
    (hSupport : ∀ γ ∈ c.admitted n,
      tsupport (c.zeta n γ) ⊆ closedEBall γ.center (1.49 * γ.radius))
    (hPrimitive : ∀ γ ∈ c.admitted n, ∃ DP,
      IsW1pMat (2 * d : ℕ) (eBall γ.center (1.50 * γ.radius)) (c.pGroup kit n γ (w γ)) DP) :
    ∃ next, next.IsRepresentative ∧ c.InstallRel kit n next := by
  classical
  have hd0 : 0 < d := by omega
  let A := c.admitted n
  let F := c.upd n
  have hr (γ : A) := c.install_radius_pos n hd0 γ.2
  have ho (γ : A) : IsOpen (repairBall γ.1) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
      |>.isOpen_preimage _ isOpen_Iio
  have hS (γ : A) := hSupport γ.1 γ.2
  have hζ (γ : A) {x : Vec d} (hx : x ∉ repairBall γ.1) : c.zeta n γ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (install_support_subset (hr γ) (hS γ ht)))
  have hq (γ : A) := c.exists_install_correction n γ.1 hd0 (hr γ) (hWitness γ γ.2) (hS γ)
    hUpd.1 hUpd.2.2.1 (fun K hK => (hUpd.2.2.2.2 K hK).1)
    (b := 0) (Db := 0) continuousOn_const HasWeakGradientOn.zero (fun _ => MemLp.zero)
  choose q hqC hqD hqVal using hq
  have hs (i j : Fin d) (γ : A) : ∃ v : W1pFunction univ (2 * d : ℕ),
      Continuous v.toFun ∧ support v.toFun ⊆ repairBall γ.1 ∧ support v.grad ⊆ repairBall γ.1 ∧
      v.toFun =ᵐ[volume] fun x =>
        (c.gGroup n γ (w γ) x - 1) * F.h x i j + c.haddGroup kit n γ (w γ) x i j := by
    obtain ⟨DP, hP⟩ := hPrimitive γ γ.2
    obtain ⟨b, hb, hbC, hbD⟩ := exists_install_continuous_primitive (by omega : 2 ≤ d)
      (mul_pos (by norm_num : (0 : ℝ) < 1.50) (hr γ)) hP i j
    have ha : Continuous (fun x => F.h x i j) :=
      hUpd.2.1.matrix_elem i j
    obtain ⟨v, hvC, hvD, hv⟩ := c.exists_install_correction n γ.1 hd0 (hr γ)
      (hWitness γ γ.2) (hS γ) ha (hUpd.2.2.2.1 i j) (fun K hK => (hUpd.2.2.2.2 K hK).2 i j)
      hbC hbD (hP.2.2 i j)
    refine ⟨v, hvC, ?_, hvD, ?_⟩
    · intro x hx
      by_contra h
      exact hx ((congrFun hv x).trans (by rw [hζ γ h, zero_mul]))
    · filter_upwards [c.install_primitive_value_ae kit n (hr γ) (w γ) (hS γ) hb] with x hx
      rw [hv]
      dsimp only
      rw [mul_add, c.install_correction_value n (hr γ) (w γ) (hS γ)
        (fun y => F.h y i j) x, hx]
  choose s hsC hsS hsD hsVal using hs
  have hqS (γ : A) : support (q γ).toFun ⊆ repairBall γ.1 := by
    intro x hx
    by_contra h
    exact hx ((congrFun (hqVal γ) x).trans (by rw [hζ γ h, zero_mul]))
  let next := installFieldPair F q s
  have hnext : next.IsRepresentative :=
    installFieldPair_isRepresentative hd0 F hUpd q s (c.install_locallyFinite n hd0)
      hqC hqS hqD hsC hsS hsD
  have hAgroups : A ⊆ c.groups (c.activeAfter n) n := fun _ h => h.2.1
  have hdis : A.PairwiseDisjoint repairBall :=
    fun _ hγ _ hγ' hne =>
      c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n (hAgroups hγ) (hAgroups hγ') hne
  have hct : A.Countable := by
    apply hdis.countable_of_isOpen (fun γ hγ => ho ⟨γ, hγ⟩)
    intro γ hγ
    refine ⟨γ.center, ?_⟩
    change vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact mul_pos (by norm_num) (hr ⟨γ, hγ⟩)
  let : Countable A := hct.to_subtype
  have hmatrix : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j (γ : A),
      (s i j γ).toFun x =
        (c.gGroup n γ (w γ) x - 1) * F.h x i j + c.haddGroup kit n γ (w γ) x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hsVal i j)
  refine ⟨next, hnext, hnext, w, hWitness, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro x
    dsimp only [next, installFieldPair, Pi.add_apply]
    by_cases he : ∃ γ : A, x ∈ repairBall γ.1
    · obtain ⟨γ, hγ⟩ := he
      have hoff (k : A) (hk : k ≠ γ) : x ∉ repairBall k.1 :=
        fun hx => Set.disjoint_left.mp (hdis k.2 γ.2 (fun e => hk (Subtype.ext e))) hx hγ
      rw [(c.install_factor_eq_of_selected kit n hd0 w γ hoff).1,
        install_sum_eq_selected q γ (fun k hk => notMem_support.mp (fun h => hoff k hk (hqS k h))),
        hqVal γ]
      simp only [Pi.zero_apply, add_zero, c.install_correction_value n (hr γ) (w γ) (hS γ)]
      ring
    · have hoff (γ : A) : x ∉ repairBall γ.1 := fun hx => he ⟨γ, hx⟩
      rw [(c.install_factor_eq_of_off kit n hd0 w hoff).1,
        install_sum_eq_zero q (fun k => notMem_support.mp (fun h => hoff k (hqS k h))),
        add_zero, one_mul]
  · filter_upwards [hmatrix] with x hEq
    ext i j
    dsimp only [next, installFieldPair]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases he : ∃ γ : A, x ∈ repairBall γ.1
    · obtain ⟨γ, hγ⟩ := he
      have hoff (k : A) (hk : k ≠ γ) : x ∉ repairBall k.1 :=
        fun hx => Set.disjoint_left.mp (hdis k.2 γ.2 (fun e => hk (Subtype.ext e))) hx hγ
      obtain ⟨hg, hh⟩ := c.install_factor_eq_of_selected kit n hd0 w γ hoff
      rw [hg, hh, install_sum_eq_selected (s i j) γ
        (fun k hk => notMem_support.mp (fun h => hoff k hk (hsS i j k h))), hEq i j γ]
      ring
    · have hoff (γ : A) : x ∉ repairBall γ.1 := fun hx => he ⟨γ, hx⟩
      obtain ⟨hg, hh⟩ := c.install_factor_eq_of_off kit n hd0 w hoff
      rw [hg, hh, install_sum_eq_zero (s i j)
        (fun k => notMem_support.mp (fun h => hoff k (hsS i j k h)))]
      simp only [add_zero, one_mul, Matrix.zero_apply, F]

end IsotropicDrift.Construction

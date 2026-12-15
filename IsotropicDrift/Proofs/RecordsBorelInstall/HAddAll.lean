/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Proofs.RecordsBorelInstall.Windows
import IsotropicDrift.Foundations.MeasFields.Basic

/-!
# The installed correction `h^add_all` is a measurable random field (Section 13)

`h^add_all = ∑_γ ζ_γ 𝐏_γ 1_{B_{1.50 R}(x_γ)}` (Section 13) is a locally finite sum over the groups
admitted at step `n`.  Given a measurable listing of those groups, a jointly measurable `dist_n`
and measurable versions `P_i(ω, ·)` of the skew primitives `𝐏_γ` on `B_{1.50 R}(x_γ)` (the Borel
clause of `p.sweep`(iv)), the sum has a jointly measurable version, valid for
every family of witnesses.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields PDE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {I : Type*} [Countable I]

/-- A locally finite sum of matrices is the matrix of the entrywise sums. -/
private theorem recInst_finsum_mem_apply {ι : Type*} (s : Set ι) (f : ι → Mat d) (T : Set ι)
    (hT : T.Finite) (hsupp : ∀ i ∈ s, i ∉ T → f i = 0) (a b : Fin d) :
    (∑ᶠ i ∈ s, f i) a b = ∑ᶠ i ∈ s, f i a b := by
  classical
  have hfin : (s ∩ T).Finite := hT.subset inter_subset_right
  have h1 : ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ s ∩ T, f i := by
    refine finsum_mem_inter_support_eq' _ _ _ fun i hi => ?_
    constructor
    · intro his
      refine ⟨his, ?_⟩
      by_contra hiT
      exact hi (hsupp i his hiT)
    · exact fun h => h.1
  have h2 : ∑ᶠ i ∈ s, f i a b = ∑ᶠ i ∈ s ∩ T, f i a b := by
    refine finsum_mem_inter_support_eq' _ _ _ fun i hi => ?_
    constructor
    · intro his
      refine ⟨his, ?_⟩
      by_contra hiT
      exact hi (by simp only [hsupp i his hiT]; rfl)
    · exact fun h => h.1
  rw [h1, h2, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [Matrix.sum_apply]

/-- **A jointly measurable version of `h^add_all`**, for every family of witnesses. -/
theorem exists_measurable_hAddAll (kit : Kit d) (n : ℕ) (c : Ω → RepairCtx d)
    (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (hℓc : ∀ i, Measurable fun ω => (ℓ i ω).center)
    (hℓr : ∀ i, Measurable fun ω => (ℓ i ω).radius) (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (himg : ∀ ω, (fun i => ℓ i ω) '' S ω = (c ω).admitted n)
    (hfin : ∀ ω k, (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite)
    (hdist : Measurable fun q : Ω × Vec d × Vec d =>
      distN (c q.1).p ((c q.1).st n).labels q.2.1 q.2.2)
    (hP : ∀ i, ∃ P : Ω × Vec d → Mat d, Measurable P ∧ ∀ ω, i ∈ S ω →
      ∀ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius))),
          P (ω, x) = (c ω).pGroup kit n (ℓ i ω) w x) :
    ∃ H : Ω × Vec d → Mat d, Measurable H ∧ ∀ ω, ∀ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (c ω).admitted n, (c ω).IsWitness n γ (w γ)) →
        ∀ᵐ x ∂(volume : Measure (Vec d)), H (ω, x) = (c ω).hAddAll kit n w x := by
  classical
  choose P hPm hPw using hP
  let ζ : I → Ω × Vec d → ℝ := fun i q =>
    min 1 (max (1.47 * (ℓ i q.1).radius -
      distN (c q.1).p ((c q.1).st n).labels q.2 (ℓ i q.1).center) 0 / (0.21 * (ℓ i q.1).radius))
  have hζ : ∀ i, Measurable (ζ i) := fun i => by
    have hmap : Measurable fun q : Ω × Vec d => (q.1, q.2, (ℓ i q.1).center) :=
      measurable_fst.prodMk (measurable_snd.prodMk ((hℓc i).comp measurable_fst))
    have h1c := hdist.comp hmap
    have h1 : Measurable fun q : Ω × Vec d =>
        distN (c q.1).p ((c q.1).st n).labels q.2 (ℓ i q.1).center := h1c
    have h2 : Measurable fun q : Ω × Vec d => (ℓ i q.1).radius := (hℓr i).comp measurable_fst
    have h3 : Measurable fun q : Ω × Vec d => (1.47 : ℝ) * (ℓ i q.1).radius -
        distN (c q.1).p ((c q.1).st n).labels q.2 (ℓ i q.1).center := (h2.const_mul _).sub h1
    have h4 : Measurable fun q : Ω × Vec d => max ((1.47 : ℝ) * (ℓ i q.1).radius -
        distN (c q.1).p ((c q.1).st n).labels q.2 (ℓ i q.1).center) 0 :=
      h3.max measurable_const
    have h5 : Measurable fun q : Ω × Vec d => (0.21 : ℝ) * (ℓ i q.1).radius := h2.const_mul _
    exact Measurable.min measurable_const (h4.div h5)
  have hgraph : ∀ i, MeasurableSet {q : Ω × Vec d |
      q.2 ∈ eBall (ℓ i q.1).center (1.50 * (ℓ i q.1).radius)} := fun i =>
    recInst_measurableSet_graph_eBall (Ω := Ω) (hℓc i) ((hℓr i).const_mul 1.50)
  have hsupp : ∀ i k, MeasurableSet {ω | (repairBall (ℓ i ω) ∩ recInstWindow d k).Nonempty} :=
    fun i k => recInst_measurableSet_ball_meets_window (hℓc i)
      (measurable_const.mul (hℓr i)) k
  -- entrywise
  have hentry : ∀ a b : Fin d, ∃ H : Ω × Vec d → ℝ, Measurable H ∧ ∀ ω,
      ∀ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (c ω).admitted n, (c ω).IsWitness n γ (w γ)) →
        ∀ᵐ x ∂(volume : Measure (Vec d)), H (ω, x) = (c ω).hAddAll kit n w x a b := by
    intro a b
    let F : I → Ω → Vec d → ℝ := fun i ω x =>
      if x ∈ eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius) then ζ i (ω, x) * P i (ω, x) a b else 0
    have hF : ∀ i, HasMeasVersion volume (F i) := fun i =>
      HasMeasVersion.of_measurable (Measurable.ite (hgraph i)
        ((hζ i).mul ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hPm i))))
        measurable_const)
    have hout : ∀ i ω x, x ∉ repairBall (ℓ i ω) → F i ω x = 0 := fun i ω x hx => by
      have : x ∉ eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius) := fun hmem => hx (by
        have h0 : 0 < (ℓ i ω).radius := by
          have := vecEuclideanNorm_nonneg (x - (ℓ i ω).center)
          have h' : vecEuclideanNorm (x - (ℓ i ω).center) < 1.50 * (ℓ i ω).radius := hmem
          linarith only [this, h']
        have h' : vecEuclideanNorm (x - (ℓ i ω).center) < 1.50 * (ℓ i ω).radius := hmem
        change vecEuclideanNorm (x - (ℓ i ω).center) < 2 * (ℓ i ω).radius
        linarith only [h', h0])
      simp only [F, this, ↓reduceIte]
    obtain ⟨G, hG, hGF⟩ := hasMeasVersion_finsum_locallyFinite (S := S)
      (supp := fun i ω => repairBall (ℓ i ω)) (fun k => recInst_window_measurable k)
      recInst_window_cover hS hsupp hfin hout hF
    refine ⟨G, hG, fun ω w hw => ?_⟩
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ S ω,
        x ∈ eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius) →
          P i (ω, x) = (c ω).pGroup kit n (ℓ i ω) (w (ℓ i ω)) x := by
      refine (ae_all_iff.2 fun i => ?_)
      by_cases hi : i ∈ S ω
      · have hadm : ℓ i ω ∈ (c ω).admitted n := himg ω ▸ ⟨i, hi, rfl⟩
        have h := hPw i ω hi (w (ℓ i ω)) (hw _ hadm)
        exact (ae_restrict_iff' (recInst_isOpen_eBall _ _).measurableSet).1 h |>.mono
          fun x hx _ hxb => hx hxb
      · exact Eventually.of_forall fun x h => absurd h hi
    filter_upwards [hGF ω, hall] with x hx hall'
    rw [hx]
    obtain ⟨k, hk⟩ : ∃ k, x ∈ recInstWindow d k := by
      have : x ∈ ⋃ k, recInstWindow d k := by rw [recInst_window_cover]; trivial
      exact mem_iUnion.1 this
    have hT : {i | i ∈ S ω ∧ x ∈ repairBall (ℓ i ω)}.Finite :=
      (hfin ω k).subset fun i hi =>
        (⟨hi.1, x, hi.2, hk⟩ : i ∈ S ω ∧ (repairBall (ℓ i ω) ∩ recInstWindow d k).Nonempty)
    unfold RepairCtx.hAddAll
    rw [← himg ω, finsum_mem_image (hinj ω)]
    rw [recInst_finsum_mem_apply (S ω) _ _ hT _ a b]
    · refine finsum_mem_congr rfl fun i hi => ?_
      simp only [F, RepairCtx.haddGroup]
      by_cases hxb : x ∈ eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius)
      · simp only [hxb, ↓reduceIte, hall' i hi hxb]
        rfl
      · simp only [hxb, ↓reduceIte]
        rfl
    · intro i hi hiT
      have : x ∉ eBall (ℓ i ω).center (1.50 * (ℓ i ω).radius) := fun hmem => hiT ⟨hi, by
        have h0 : 0 < (ℓ i ω).radius := by
          have := vecEuclideanNorm_nonneg (x - (ℓ i ω).center)
          have h' : vecEuclideanNorm (x - (ℓ i ω).center) < 1.50 * (ℓ i ω).radius := hmem
          linarith only [this, h']
        have h' : vecEuclideanNorm (x - (ℓ i ω).center) < 1.50 * (ℓ i ω).radius := hmem
        change vecEuclideanNorm (x - (ℓ i ω).center) < 2 * (ℓ i ω).radius
        linarith only [h', h0]⟩
      simp only [RepairCtx.haddGroup, this, ↓reduceIte]
  choose H hHm hHw using hentry
  refine ⟨fun q => Matrix.of fun a b => H a b q, ?_, fun ω w hw => ?_⟩
  · refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => hHm a b
  · have : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ a b : Fin d,
        H a b (ω, x) = (c ω).hAddAll kit n w x a b :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun b => hHw a b ω w hw
    filter_upwards [this] with x hx
    ext a b
    exact hx a b

end IsotropicDrift.Proofs.RecordsBorelInstall

end

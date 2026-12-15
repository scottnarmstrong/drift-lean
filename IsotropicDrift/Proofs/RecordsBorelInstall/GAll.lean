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
# The installed factor `g_all` is a measurable random field (Section 13)

For a measurable listing `ℓ i ω` of the groups admitted at step `n` (random countable index set
with measurable membership events, injective, locally finite), a jointly measurable cutoff distance
`dist_n`, and measurable versions `U_i(ω, ·)` of the unit solutions `u_γ` on `W_γ`, the product
`g_all = ∏_γ g_γ` (Section 13) has a jointly measurable version `G(ω, x)`, valid for every family of
witnesses of the admitted groups.  The witnesses of `d.install` are only determined almost
everywhere on `W_γ` (`l.unit`), which is all `g_γ` uses.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Proofs.RecordsBorelInstall

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields PDE

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {I : Type*} [Countable I]

/-- **A jointly measurable version of `g_all`**, for every family of witnesses. -/
theorem exists_measurable_gAll (n : ℕ) (c : Ω → RepairCtx d) (ℓ : I → Ω → GroupBall d)
    (S : Ω → Set I) (hℓc : ∀ i, Measurable fun ω => (ℓ i ω).center)
    (hℓr : ∀ i, Measurable fun ω => (ℓ i ω).radius) (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hinj : ∀ ω, InjOn (fun i => ℓ i ω) (S ω))
    (himg : ∀ ω, (fun i => ℓ i ω) '' S ω = (c ω).admitted n)
    (hfin : ∀ ω k, (windowIdx S (fun i ω => repairBall (ℓ i ω)) (recInstWindow d k) ω).Finite)
    (hdist : Measurable fun q : Ω × Vec d × Vec d =>
      distN (c q.1).p ((c q.1).st n).labels q.2.1 q.2.2)
    (hU : ∀ i, ∃ U : Ω × Vec d → ℝ, Measurable U ∧ ∀ ω, i ∈ S ω →
      ∀ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w →
        ∀ᵐ x ∂(volume.restrict (repairBall (ℓ i ω))), U (ω, x) = w.u x) :
    ∃ G : Ω × Vec d → ℝ, Measurable G ∧ ∀ ω, ∀ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (c ω).admitted n, (c ω).IsWitness n γ (w γ)) →
        ∀ᵐ x ∂(volume : Measure (Vec d)), G (ω, x) = (c ω).gAll n w x := by
  classical
  choose U hUm hUw using hU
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
  have hgraph : ∀ i, MeasurableSet {q : Ω × Vec d | q.2 ∈ repairBall (ℓ i q.1)} := fun i =>
    recInst_measurableSet_graph_eBall (Ω := Ω) (hℓc i) ((hℓr i).const_mul 2)
  let F : I → Ω → Vec d → ℝ := fun i ω x =>
    if x ∈ repairBall (ℓ i ω) then 1 + ζ i (ω, x) * (U i (ω, x) - 1) else 1
  have hF : ∀ i, HasMeasVersion volume (F i) := fun i =>
    HasMeasVersion.of_measurable (Measurable.ite (hgraph i)
      (measurable_const.add ((hζ i).mul ((hUm i).sub measurable_const))) measurable_const)
  have hsupp : ∀ i k, MeasurableSet {ω | (repairBall (ℓ i ω) ∩ recInstWindow d k).Nonempty} :=
    fun i k => recInst_measurableSet_ball_meets_window (hℓc i)
      (measurable_const.mul (hℓr i)) k
  have hout : ∀ i ω x, x ∉ repairBall (ℓ i ω) → F i ω x = 1 := fun i ω x hx => by
    simp only [F, hx, ite_false]
  obtain ⟨G, hG, hGF⟩ := hasMeasVersion_finprod_locallyFinite (S := S)
    (supp := fun i ω => repairBall (ℓ i ω)) (fun k => recInst_window_measurable k)
    recInst_window_cover hS hsupp hfin hout hF
  · refine ⟨G, hG, fun ω w hw => ?_⟩
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ S ω,
        x ∈ repairBall (ℓ i ω) → U i (ω, x) = (w (ℓ i ω)).u x := by
      refine (ae_all_iff.2 fun i => ?_)
      by_cases hi : i ∈ S ω
      · have hadm : ℓ i ω ∈ (c ω).admitted n := himg ω ▸ ⟨i, hi, rfl⟩
        have h := hUw i ω hi (w (ℓ i ω)) (hw _ hadm)
        exact (ae_restrict_iff' (recInst_isOpen_eBall _ _).measurableSet).1 h |>.mono
          fun x hx _ hxb => hx hxb
      · exact Eventually.of_forall fun x h => absurd h hi
    filter_upwards [hGF ω, hall] with x hx hall'
    rw [hx]
    unfold RepairCtx.gAll
    rw [← himg ω, finprod_mem_image (hinj ω)]
    refine finprod_mem_congr rfl fun i hi => ?_
    simp only [F, RepairCtx.gGroup]
    by_cases hxb : x ∈ repairBall (ℓ i ω)
    · simp only [hxb, ↓reduceIte, hall' i hi hxb]
      rfl
    · simp only [hxb, ↓reduceIte]

end IsotropicDrift.Proofs.RecordsBorelInstall

end

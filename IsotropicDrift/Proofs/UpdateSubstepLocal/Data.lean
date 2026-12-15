/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Cutoffs
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The inputs of one run of the update at two realizations (Section 11)

`SubLocSide` collects the standing facts about one run of `d.update` (from the induction
hypothesis and the update data), `SubLocData` says that the inputs of two runs agree on a set,
and `SubLocStep` that they agree, together with `f_ν`, within `8.1 s_{ν+1}` of a point.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The standing facts about one run of `d.update` at one realization. -/
structure SubLocSide (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (dat : UpdateData d) : Prop where
  adm : IsAdmissibleHierarchy p.S n st.labels
  real : InRealizationSpace p.Lam ω
  lam : 1 ≤ p.Lam
  lam_le : p.Lam ≤ 1 + p.K.c0
  sigma : |σ - 1| ≤ 2 * p.K.cEff
  mask : MeasurableSet Pm
  rep : st.fields.IsRepresentative
  pos : ∀ x, 0 < st.fields.rho x
  skew : ∀ x, (st.fields.h x).transpose = -st.fields.h x
  off : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
    vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
      (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
        vecEuclideanNorm ξ
  data : IsUpdateData p kit dat n σ Pm st ω

theorem SubLocSide.sigma_pos {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {dat : UpdateData d}
    (h : SubLocSide p kit n σ Pm st ω dat) : 0 < σ := by
  have := p.K.cEff_le
  linarith only [(abs_le.mp h.sigma).1, h.sigma, this]

/-- The inputs of two runs of the update agree on `V`: the labels with centres in `V`, the mask,
the union of the holes and `ρ_n` at the points of `V`, and `a_n`, `e_n` almost everywhere on
`V`. -/
structure SubLocData (p : ConstructionParams d) (n : ℕ) (Pm Pm' : Set (Vec d))
    (st st' : State d) (ω ω' : Realization d) (V : Set (Vec d)) : Prop where
  labels : ∀ β : Label d, β.center ∈ V → (β ∈ st.labels ↔ β ∈ st'.labels)
  mask : ∀ x ∈ V, (x ∈ Pm ↔ x ∈ Pm')
  holeU : ∀ x ∈ V, (x ∈ holeUnion p st ↔ x ∈ holeUnion p st')
  rho : ∀ x ∈ V, st.fields.rho x = st'.fields.rho x
  coeff : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → st.coeff ω x = st'.coeff ω' x
  resid : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V →
    st.residual ω (p.S.m n) x = st'.residual ω' (p.S.m n) x

namespace SubLocData

variable {p : ConstructionParams d} {n : ℕ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {V W : Set (Vec d)}

theorem symm (h : SubLocData p n Pm Pm' st st' ω ω' V) :
    SubLocData p n Pm' Pm st' st ω' ω V where
  labels β hβ := (h.labels β hβ).symm
  mask x hx := (h.mask x hx).symm
  holeU x hx := (h.holeU x hx).symm
  rho x hx := (h.rho x hx).symm
  coeff := h.coeff.mono fun _ hx hv => (hx hv).symm
  resid := h.resid.mono fun _ hx hv => (hx hv).symm

theorem mono (h : SubLocData p n Pm Pm' st st' ω ω' V) (hW : W ⊆ V) :
    SubLocData p n Pm Pm' st st' ω ω' W where
  labels β hβ := h.labels β (hW hβ)
  mask x hx := h.mask x (hW hx)
  holeU x hx := h.holeU x (hW hx)
  rho x hx := h.rho x (hW hx)
  coeff := h.coeff.mono fun _ hx hv => hx (hW hv)
  resid := h.resid.mono fun _ hx hv => hx (hW hv)

theorem labelsAt (h : SubLocData p n Pm Pm' st st' ω ω' V) {x : Vec d} {M : ℝ}
    (hV : ∀ y, vecEuclideanNorm (y - x) ≤ M → y ∈ V) :
    SubLocLabels st.labels st'.labels x M :=
  fun β hβ => h.labels β (hV _ hβ)

/-- The trial coefficients `a_n^Z` agree a.e. on `V`. -/
theorem trialCoeff_ae (h : SubLocData p n Pm Pm' st st' ω ω' V) (σ : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V →
      trialCoeff σ Pm st ω x = trialCoeff σ Pm' st' ω' x := by
  filter_upwards [h.coeff] with x hx hv
  unfold trialCoeff
  by_cases hm : x ∈ Pm
  · rw [ite_eq_left hm, ite_eq_left ((h.mask x hv).mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (fun h' => hm ((h.mask x hv).mpr h')), hx hv]

end SubLocData

/-- The inputs and `f_ν` of two runs of the update agree within Euclidean distance
`8.1 s_{ν+1}` of the point `w` (the data are given on a set `V` containing that ball). -/
structure SubLocStep (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (σ : ℝ)
    (Pm Pm' : Set (Vec d)) (st st' : State d) (ω ω' : Realization d)
    (dat dat' : UpdateData d) (V : Set (Vec d)) (ν : ℕ) (w : Vec d) : Prop where
  side : SubLocSide p kit n σ Pm st ω dat
  side' : SubLocSide p kit n σ Pm' st' ω' dat'
  agree : SubLocData p n Pm Pm' st st' ω ω' V
  lt : ν < nSub d
  ball : ∀ y, vecEuclideanNorm (y - w) < 8.1 * substepScale p n (ν + 1) → y ∈ V
  f : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → dat.f ν x = dat'.f ν x

namespace SubLocStep

variable {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)}
  {st st' : State d} {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)}
  {ν : ℕ} {w : Vec d}

theorem symm (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) :
    SubLocStep p kit n σ Pm' Pm st' st ω' ω dat' dat V ν w where
  side := h.side'
  side' := h.side
  agree := h.agree.symm
  lt := h.lt
  ball := h.ball
  f := h.f.mono fun _ hx hv => (hx hv).symm

theorem mem (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) {x : Vec d} {R : ℝ}
    (hx : vecEuclideanNorm (x - w) < R) (hR : R ≤ 8.1 * substepScale p n (ν + 1)) : x ∈ V :=
  h.ball x (hx.trans_le hR)

theorem labelsAt (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w) {x : Vec d}
    {R M : ℝ} (hx : vecEuclideanNorm (x - w) ≤ R)
    (hR : R + M < 8.1 * substepScale p n (ν + 1)) : SubLocLabels st.labels st'.labels x M := by
  refine h.agree.labelsAt fun y hy => h.ball y ?_
  have h1 := vecEuclideanNorm_add_le (y - x) (x - w)
  rw [sub_add_sub_cancel] at h1
  linarith only [h1, hy, hx, hR]

end SubLocStep

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)}

include F

/-- A selected hole of one run, near which the inputs agree, is a selected hole of the other
run. -/
theorem selectedHoles_transfer (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') (ha : SubLocData p n Pm Pm' st st' ω ω' V)
    {D : Hole d} (hD : D ∈ selectedHoles p n Pm st ω)
    (hV : ∀ y, vecEuclideanNorm (y - D.rootCenter) ≤ 6 * p.S.r n → y ∈ V) :
    D ∈ selectedHoles p n Pm' st' ω' := by
  obtain ⟨hDH, hdis, hres, hrho⟩ := hD
  have hr := F.r_pos n
  have hsub : D.carrier ⊆ V := fun y hy => by
    have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius :=
      F.hole_subset_ball hs.adm hDH hy
    have h2 := F.hole_radius_le hs.adm hDH
    exact hV y (by linarith only [h1, h2, hr])
  have hDm : MeasurableSet D.carrier := (((F.geom n st hs.adm).hole D hDH).1).measurableSet
  refine ⟨(F.hole_transfer hs.adm hs'.adm hDH (ha.labelsAt hV) le_rfl).1,
    Set.disjoint_left.mpr fun x hx hx' => ?_, ?_, fun x hx => ?_⟩
  · exact Set.disjoint_left.mp hdis hx ((ha.mask x (hsub hx)).mpr hx')
  · filter_upwards [hres, ae_restrict_of_ae ha.resid, ae_restrict_mem hDm] with x h1 h2 h3
    rw [← h2 (hsub h3)]
    exact h1
  · rw [← ha.rho x (hsub hx)]
    exact hrho x hx

/-- The lift applies to the trial currents of one run (Section 11). -/
theorem liftDomainOf (hs : SubLocSide p kit n σ Pm st ω dat) {ν : ℕ} (hν : ν < nSub d)
    (z : Fin d → ℤ) (i : Label d) (hi : i ∈ annIndex p st (substepScale p n (ν + 1)) z) :
    ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation ∧
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun y => PDE.vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)) ∧
      ∫ x in clearA i.center i.radius \ obstacleSet (oldBalls p st.labels),
        PDE.vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x) = 0 :=
  F.liftDomain dat n σ Pm st ω ν z hs.adm hs.real hs.lam hs.sigma hs.mask hs.rep hs.pos hs.skew
    hs.data.2.2.1 (hs.data.2.1 ν hν.le) ((hs.data.2.2.2.2.1 ν hν).1 z).1
    ((hs.data.2.2.2.2.1 ν hν).1 z).2 i hi

end SubLocScales

end IsotropicDrift.Construction

end

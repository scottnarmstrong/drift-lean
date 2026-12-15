/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.LinearStep
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The substeps on sets, and `f_ν` by induction (Section 11)

`substep_local`: substep `ν` adds the reach `8.1 s_{ν+1}` — if the inputs and `f_ν` agree on the
`8.1 s_{ν+1}`-neighbourhood of `W`, then all the fields of the substep agree on `W`, and so does
`f_{ν+1}`. `fNu_local`: `f_ν` on `W` is determined by the inputs on the
`8.1 Σ_{μ<ν} s_{μ+1}`-neighbourhood of `W`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The reach `8.1 Σ_{μ<ν} s_{μ+1}` of `f_ν` (Section 11). -/
@[expose] noncomputable def subLocReach (p : ConstructionParams d) (n ν : ℕ) : ℝ :=
  8.1 * ∑ μ ∈ Finset.range ν, substepScale p n (μ + 1)

theorem subLoc_substepScale_pos (p : ConstructionParams d) (n ν : ℕ) :
    0 < substepScale p n ν := by
  unfold substepScale ScaleParameters.r
  positivity

theorem subLocReach_zero (p : ConstructionParams d) (n : ℕ) : subLocReach p n 0 = 0 := by
  unfold subLocReach
  rw [Finset.sum_range_zero, mul_zero]

theorem subLocReach_succ (p : ConstructionParams d) (n ν : ℕ) :
    subLocReach p n (ν + 1) = subLocReach p n ν + 8.1 * substepScale p n (ν + 1) := by
  unfold subLocReach
  rw [Finset.sum_range_succ]
  ring

theorem subLocReach_nonneg (p : ConstructionParams d) (n ν : ℕ) : 0 ≤ subLocReach p n ν := by
  unfold subLocReach
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun μ _ => (subLoc_substepScale_pos p n (μ + 1)).le)

theorem subLocReach_mono (p : ConstructionParams d) (n : ℕ) : Monotone (subLocReach p n) :=
  monotone_nat_of_le_succ fun ν => by
    rw [subLocReach_succ]
    have := subLoc_substepScale_pos p n (ν + 1)
    linarith only [this]

theorem subLoc_subset_thicken (R : ℝ) (W : Set (Vec d)) : W ⊆ thicken R W :=
  subset_union_left

theorem subLoc_thicken_mono {R R' : ℝ} (h : R ≤ R') {W W' : Set (Vec d)} (hW : W ⊆ W') :
    thicken R W ⊆ thicken R' W' := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact Or.inl (hW hx)
  · exact Or.inr ⟨y, hW hy, hxy.trans_le h⟩

theorem subLoc_thicken_thicken {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (W : Set (Vec d)) :
    thicken a (thicken b W) ⊆ thicken (a + b) W := by
  rintro x (hx | ⟨y, hy, hxy⟩)
  · exact subLoc_thicken_mono (by linarith only [ha]) Subset.rfl hx
  · rcases hy with hy | ⟨w, hw, hyw⟩
    · exact Or.inr ⟨y, hy, hxy.trans_le (by linarith only [hb])⟩
    · have := dist_triangle x y w
      exact Or.inr ⟨w, hw, by linarith only [this, hxy, hyw]⟩

/-- The Euclidean ball of radius `R` about a point of `W` lies in `W^{(R)}`. -/
theorem subLoc_mem_thicken_of_euclid {R : ℝ} {W : Set (Vec d)} {x w : Vec d} (hw : w ∈ W)
    (h : vecEuclideanNorm (x - w) < R) : x ∈ thicken R W :=
  Or.inr ⟨w, hw, (UpdateRecords.dist_le_euclidean x w).trans_lt h⟩

theorem subLoc_isOpen_thicken (R : ℝ) {U : Set (Vec d)} (hU : IsOpen U) :
    IsOpen (thicken R U) := by
  have h : {x : Vec d | ∃ y ∈ U, dist x y < R} = ⋃ y ∈ U, Metric.ball y R := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  unfold thicken
  rw [h]
  exact hU.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

/-- A property which holds a.e. on the ball of a fixed radius about each point of `W` holds
a.e. on `W`. -/
theorem subLoc_ae_of_balls {W : Set (Vec d)} {ρ : ℝ} (hρ : 0 < ρ) {P : Vec d → Prop}
    (h : ∀ w ∈ W, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ eBall w ρ → P x) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → P x := by
  obtain ⟨T, hTW, hT, hU⟩ := TopologicalSpace.isOpen_biUnion_countable W
    (fun w => eBall w ρ) fun w _ => eBall_isOpen w ρ
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ w ∈ T, x ∈ eBall w ρ → P x :=
    (ae_ball_iff hT).mpr fun w hw => h w (hTW hw)
  filter_upwards [hall] with x hx hxW
  have hmem : x ∈ ⋃ w ∈ W, eBall w ρ :=
    mem_iUnion₂.mpr ⟨x, hxW, subLoc_mem_eBall_self x hρ⟩
  rw [← hU] at hmem
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hmem
  exact hx w hw hxw

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d}

include F

omit F in
/-- The pointwise form of the hypotheses of a substep, from agreement on the
`8.1 s_{ν+1}`-neighbourhood of `W`. -/
theorem step_of_thicken (_ : SubLocScales κ p kit) (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') {ν : ℕ} (hν : ν < nSub d) {W : Set (Vec d)}
    (ha : SubLocData p n Pm Pm' st st' ω ω' (thicken (8.1 * substepScale p n (ν + 1)) W))
    (hf : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ thicken (8.1 * substepScale p n (ν + 1)) W → dat.f ν x = dat'.f ν x)
    {w : Vec d} (hw : w ∈ W) :
    SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat'
      (thicken (8.1 * substepScale p n (ν + 1)) W) ν w :=
  ⟨hs, hs', ha, hν, fun _ hy => subLoc_mem_thicken_of_euclid hw hy, hf⟩

/-- **Substep `ν` adds the reach `8.1 s_{ν+1}`** (Section 11). If the inputs and `f_ν` agree on
the `8.1 s_{ν+1}`-neighbourhood of `W`, then on `W` the weights `η_z`, `𝐉_ν`, `∇·𝐉_ν`, `ψ_ν`,
`𝕛_ν`, `𝐠_ν` and `f_{ν+1}` agree, and at the selected holes whose balls `B_{1.65 r_D}(x_D)`
meet `W` (in particular at the selected holes meeting `W`) the corrections `w_{ν,D}`,
`𝓔_{ν,D}` agree (`P_{ν,D}` if also the balls of `𝒲_1`, `𝒲_2` near the hole agree). -/
theorem substep_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') {ν : ℕ} (hν : ν < nSub d) {W : Set (Vec d)}
    (ha : SubLocData p n Pm Pm' st st' ω ω' (thicken (8.1 * substepScale p n (ν + 1)) W))
    (hf : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ thicken (8.1 * substepScale p n (ν + 1)) W → dat.f ν x = dat'.f ν x) :
    (∀ x ∈ W, ∀ z : Fin d → ℤ,
      etaPart st (substepScale p n (ν + 1)) z x =
        etaPart st' (substepScale p n (ν + 1)) z x) ∧
    (∀ x ∈ W, jjNu p kit dat n σ Pm st ω ν x = jjNu p kit dat' n σ Pm' st' ω' ν x) ∧
    (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W →
      jNu p kit dat n σ Pm st ω ν x = jNu p kit dat' n σ Pm' st' ω' ν x ∧
      dat.divJ ν x = dat'.divJ ν x ∧
      psiNu p dat n σ Pm st ω ν x = psiNu p dat' n σ Pm' st' ω' ν x ∧
      gNu p kit dat n σ Pm st ω ν x = gNu p kit dat' n σ Pm' st' ω' ν x ∧
      dat.f (ν + 1) x = dat'.f (ν + 1) x) ∧
    (∀ D ∈ selectedHoles p n Pm st ω,
      (eBall D.rootCenter (1.65 * D.rootRadius) ∩ W).Nonempty →
      D ∈ selectedHoles p n Pm' st' ω' ∧
      (dat.lin ν D).w =ᵐ[volume] (dat'.lin ν D).w ∧
      (dat.lin ν D).E =ᵐ[volume] (dat'.lin ν D).E ∧
      ((∀ j : Fin 8, (j.val = 1 ∨ j.val = 2) →
        labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st.labels j) =
          labelsMeeting (eBall D.rootCenter (1.65 * D.rootRadius))
            (dilatedBalls p n st'.labels j)) →
        (dat.lin ν D).P =ᵐ[volume] (dat'.lin ν D).P)) := by
  have hS := (F.substep_scale hs.adm ν).1
  have step {w : Vec d} (hw : w ∈ W) := F.step_of_thicken hs hs' hν ha hf hw
  have self (w : Vec d) {c : ℝ} (hc : 0 < c) :
      vecEuclideanNorm (w - w) < c * substepScale p n (ν + 1) := by
    rw [subLoc_norm_self]
    exact mul_pos hc hS
  have hρ : 0 < 0.005 * substepScale p n (ν + 1) := mul_pos (by norm_num) hS
  have hsub (w : Vec d) {x : Vec d} (hx : x ∈ eBall w (0.005 * substepScale p n (ν + 1)))
      (c : ℝ) (hc : 0.005 ≤ c) : x ∈ eBall w (c * substepScale p n (ν + 1)) := by
    have h1 : vecEuclideanNorm (x - w) < 0.005 * substepScale p n (ν + 1) := hx
    exact h1.trans_le (mul_le_mul_of_nonneg_right hc hS.le)
  refine ⟨fun x hx z => F.etaPart_eq_near (step hx) (self x (by norm_num)) z,
    fun x hx => F.jjNu_eq (step hx) (self x (by norm_num)),
    subLoc_ae_of_balls hρ fun w hw => ?_, fun D hD hDW => ?_⟩
  · filter_upwards [F.jNu_ae (step hw), F.divJ_ae (step hw), F.psiNu_ae (step hw),
      F.gNu_ae (step hw), F.fNext_ae (step hw)] with x h1 h2 h3 h4 h5 hx
    exact ⟨h1 (hsub w hx 1.05 (by norm_num)), h2 (hsub w hx 1.05 (by norm_num)),
      h3 (hsub w hx 0.02 (by norm_num)), h4 (hsub w hx 0.02 (by norm_num)), h5 hx⟩
  · obtain ⟨y, hyD, hyW⟩ := hDW
    refine F.linCorr_ae (step hyW) hD ?_
    have h1 : vecEuclideanNorm (y - D.rootCenter) < 1.65 * D.rootRadius := hyD
    have h2 := F.hole_radius_le hs.adm hD.1
    have h3 := (F.substep_scale hs.adm ν).2
    rw [vecEuclideanNorm_sub_comm]
    linarith only [h1, h2, h3, F.r_pos n]

/-- **`f_ν` is determined within `8.1 Σ_{μ<ν} s_{μ+1}`** (Section 11), without `Δb_n` or the
enlargements. -/
theorem fNu_local (hs : SubLocSide p kit n σ Pm st ω dat)
    (hs' : SubLocSide p kit n σ Pm' st' ω' dat') :
    ∀ ν ≤ nSub d, ∀ W : Set (Vec d),
      SubLocData p n Pm Pm' st st' ω ω' (thicken (subLocReach p n ν) W) →
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ W → dat.f ν x = dat'.f ν x := by
  intro ν
  induction ν with
  | zero =>
    intro _ W ha
    filter_upwards [hs.data.1, hs'.data.1, ha.resid] with x h0 h1 h2 hx
    have hxV : x ∈ thicken (subLocReach p n 0) W := subLoc_subset_thicken _ _ hx
    have hmem : x ∈ (Pm ∪ holeUnion p st)ᶜ ↔ x ∈ (Pm' ∪ holeUnion p st')ᶜ :=
      not_congr (or_congr (ha.mask x hxV) (ha.holeU x hxV))
    rw [h0, h1]
    unfold vecIndicator
    by_cases hm : x ∈ (Pm ∪ holeUnion p st)ᶜ
    · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm), h2 hxV]
    · rw [ite_eq_right hm, ite_eq_right (fun h' => hm (hmem.mpr h'))]
  | succ ν ih =>
    intro hν W ha
    have hν' : ν < nSub d := Nat.lt_of_succ_le hν
    have hS := (F.substep_scale hs.adm ν).1
    have h81 : 0 ≤ 8.1 * substepScale p n (ν + 1) := mul_nonneg (by norm_num) hS.le
    have hR := subLocReach_nonneg p n ν
    have haV : SubLocData p n Pm Pm' st st' ω ω'
        (thicken (8.1 * substepScale p n (ν + 1)) W) :=
      ha.mono (subLoc_thicken_mono (by
        rw [subLocReach_succ]
        linarith only [hR]) Subset.rfl)
    have hfV := ih hν'.le (thicken (8.1 * substepScale p n (ν + 1)) W)
      (ha.mono ((subLoc_thicken_thicken hR h81 W).trans
        (by rw [subLocReach_succ])))
    exact (F.substep_local hs hs' hν' haV hfV).2.2.1.mono fun x hx hxW => (hx hxW).2.2.2.2

end SubLocScales

end IsotropicDrift.Construction

end

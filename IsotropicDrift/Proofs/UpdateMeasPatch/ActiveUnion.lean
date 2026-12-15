/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Proofs.UpdateMeasPatch.Activator
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The prescribed active union of `l.patch` and the canonical one

In `l.patch` the sweep is taken with the prescribed family of the components of `U'` which lie in
the hole `D` (Section 11), while the Borel clause of `p.sweep` which depends on the data
alone concerns the canonical union of the active components (Section 8).  Here `Us`, `Vs` are the
balls of the increasing pair of `p.sweep` (`(V, U')` in `l.patch`) and `holeUnionA Vs D` is the
union of the components of `⋃Vs` contained in `D`.  Under the geometry
* `⋃Us ⊆ ⋃Vs`, every component of `⋃Vs` lies in `D` or misses it, `closure D ⊆ B`,
* every ball of `Vs` contains a ball of `Us`,

every admissible current for the prescribed union vanishes on `⋃Us ∖ D`
(`ae_eq_zero_of_sweepInput`), every setting current vanishing there is admissible
(`sweepInput_of_setting`), and if moreover it is nonzero on every component in `D`, the canonical
union equals the prescribed one (`activeUnion_eq_holeUnionA`).  The activator of
`Activator.lean`, built on the balls of `Us` with centre in `D`, is such a current
(`activator_facts`).
-/

public section

open MeasureTheory Set IsotropicDrift.Construction PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {Us Vs : Set (Label d)} {D : Set (Vec d)} {x₀ : Vec d} {ρ : ℝ}
  {W : Vec d → Vec d}

/-- The union of the components of `⋃Vs` contained in `D`. -/
@[expose] def holeUnionA (Vs : Set (Label d)) (D : Set (Vec d)) : Set (Vec d) :=
  ⋃ x ∈ {x ∈ ballsSet Vs | connectedComponentIn (ballsSet Vs) x ⊆ D},
    connectedComponentIn (ballsSet Vs) x

theorem actEBall_isOpen (c : Vec d) (r : ℝ) : IsOpen (eBall c r) :=
  isOpen_lt (show Continuous fun x : Vec d => vecEuclideanNorm (x - c) by
    unfold vecEuclideanNorm vecNormSq vecDot
    fun_prop) continuous_const

theorem actBallsSet_isOpen (Bs : Set (Label d)) : IsOpen (ballsSet Bs) :=
  isOpen_biUnion fun β _ => actEBall_isOpen β.center β.radius

theorem actEBall_isPreconnected (c : Vec d) (r : ℝ) : IsPreconnected (eBall c r) := by
  rcases le_or_gt r 0 with hr | hr
  · have h : eBall c r = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd ((vecEuclideanNorm_nonneg _).trans_lt hx) hr.not_gt
    rw [h]
    exact isPreconnected_empty
  · have h : eBall c r = euclideanBall c r := by
      ext z
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm
    rw [h]
    exact (isOpenBoundedConvexDomain_euclideanBall c hr).convex.isPreconnected

/-- A ball of the family through a point lies in the component of the point. -/
theorem actBall_subset_component {Bs : Set (Label d)} {β : Label d} (hβ : β ∈ Bs) {z : Vec d}
    (hz : z ∈ eBall β.center β.radius) :
    eBall β.center β.radius ⊆ connectedComponentIn (ballsSet Bs) z :=
  (actEBall_isPreconnected _ _).subset_connectedComponentIn hz
    (subset_biUnion_of_mem (u := fun β : Label d => eBall β.center β.radius) hβ)

theorem holeUnionA_subset : holeUnionA Vs D ⊆ D :=
  iUnion₂_subset fun _ hx => hx.2

theorem component_subset_holeUnionA {x : Vec d} (hx : x ∈ ballsSet Vs)
    (hD : connectedComponentIn (ballsSet Vs) x ⊆ D) :
    connectedComponentIn (ballsSet Vs) x ⊆ holeUnionA Vs D :=
  subset_biUnion_of_mem (u := fun x => connectedComponentIn (ballsSet Vs) x)
    (show x ∈ {x ∈ ballsSet Vs | connectedComponentIn (ballsSet Vs) x ⊆ D} from ⟨hx, hD⟩)

/-- A current of the setting which vanishes on `⋃Us ∖ D` is admissible for the prescribed
union. -/
theorem sweepInput_of_setting
    (hsplit : ∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D ∨
      Disjoint (connectedComponentIn (ballsSet Vs) x) D)
    (hDB : closure D ⊆ eBall x₀ ρ) (hW : SweepSetting Vs x₀ ρ SweepDomain.outward W)
    (h0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ballsSet Us → x ∉ D → W x = 0) :
    SweepInput Us Vs x₀ ρ SweepDomain.outward (holeUnionA Vs D) W := by
  refine ⟨hW, ⟨{C | ∃ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D ∧
    C = connectedComponentIn (ballsSet Vs) x}, ?_, ?_, ?_⟩,
    fun _ => (closure_mono holeUnionA_subset).trans hDB⟩
  · rintro C ⟨x, hx, hxD, rfl⟩
    exact ⟨x, ⟨hx, subset_closure (hDB (subset_closure (hxD (mem_connectedComponentIn hx))))⟩,
      rfl⟩
  · rintro x ⟨hx, -⟩ ⟨y, -, hsub, hpos⟩
    rcases hsplit x hx with h | h
    · exact ⟨x, hx, h, rfl⟩
    · refine absurd hpos (not_lt.2 (le_of_eq ?_))
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h0)
      intro himp
      exact hz.2 (himp (connectedComponentIn_subset _ _ hz.1)
        fun hzD => disjoint_left.1 h (hsub hz.1) hzD)
  · ext z
    constructor
    · intro hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
      exact ⟨_, ⟨x, hx.1, hx.2, rfl⟩, hzx⟩
    · rintro ⟨C, ⟨x, hx, hxD, rfl⟩, hz⟩
      exact component_subset_holeUnionA hx hxD hz

/-- An admissible current for the prescribed union vanishes on `⋃Us ∖ D`. -/
theorem ae_eq_zero_of_sweepInput (hUV : ballsSet Us ⊆ ballsSet Vs)
    (h : SweepInput Us Vs x₀ ρ SweepDomain.outward (holeUnionA Vs D) W) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ballsSet Us → x ∉ D → W x = 0 := by
  obtain ⟨hset, ⟨F, -, hact, hVA⟩, -⟩ := h
  have hoff : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall x₀ ρ → W x = 0 := hset.2.2.2
  set s : Set (Vec d) := {x | x ∈ ballsSet Us ∧ x ∈ eBall x₀ ρ ∧ x ∉ D ∧ W x ≠ 0} with hs
  have hnull : volume s = 0 := by
    refine measure_null_of_locally_null s fun x hx => ?_
    obtain ⟨hxU, hxB, hxD, -⟩ := hx
    refine ⟨s ∩ connectedComponentIn (ballsSet Us) x,
      inter_mem_nhdsWithin s ((actBallsSet_isOpen Us).connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hxU)), ?_⟩
    have hsub : connectedComponentIn (ballsSet Us) x ⊆ connectedComponentIn (ballsSet Vs) x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxU) ((connectedComponentIn_subset _ _).trans hUV)
    have hnot : ¬ IsActiveComponent Us Vs W x := by
      intro ha
      have hF := hact x ⟨hUV hxU, subset_closure hxB⟩ ha
      have h1 : x ∈ holeUnionA Vs D := by
        rw [hVA]
        exact mem_sUnion_of_mem (mem_connectedComponentIn (hUV hxU)) hF
      exact hxD (holeUnionA_subset h1)
    have hz : volume {z | z ∈ connectedComponentIn (ballsSet Us) x ∧ W z ≠ 0} = 0 := by
      by_contra hc
      refine hnot ?_
      unfold IsActiveComponent
      exact ⟨x, hxU, hsub, pos_iff_ne_zero.2 hc⟩
    have hincl : s ∩ connectedComponentIn (ballsSet Us) x ⊆
        {z | z ∈ connectedComponentIn (ballsSet Us) x ∧ W z ≠ 0} := by
      intro z hz'
      exact And.intro hz'.2 hz'.1.2.2.2
    exact measure_mono_null hincl hz
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ s := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae, hoff] with x hx hx0 hxU hxD
  by_cases hxB : x ∈ eBall x₀ ρ
  · by_contra hne
    exact hx ⟨hxU, hxB, hxD, hne⟩
  · exact hx0 hxB

/-- If a current vanishes on `⋃Us ∖ D` and is nonzero on a set of positive measure of `⋃Us` in
every component of `⋃Vs` contained in `D`, the canonical active union is the prescribed one. -/
theorem activeUnion_eq_holeUnionA (hd : 0 < d)
    (hsplit : ∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D ∨
      Disjoint (connectedComponentIn (ballsSet Vs) x) D)
    (hDB : closure D ⊆ eBall x₀ ρ) (hWm : AEMeasurable W volume)
    (h0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ballsSet Us → x ∉ D → W x = 0)
    (hne : ∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D →
      ¬ ∀ᵐ z ∂(volume : Measure (Vec d)),
        z ∈ ballsSet Us ∩ connectedComponentIn (ballsSet Vs) x → W z = 0) :
    activeUnion Us Vs x₀ ρ SweepDomain.outward W = holeUnionA Vs D := by
  set R := sweepRelevantBalls x₀ ρ SweepDomain.outward Vs with hR
  have hRV : ballsSet R ⊆ ballsSet Vs :=
    biUnion_subset_biUnion_left fun β hβ => hβ.1
  have hcomp : ∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D →
      x ∈ ballsSet R ∧
        connectedComponentIn (ballsSet R) x = connectedComponentIn (ballsSet Vs) x := by
    intro x hx hxD
    have hsub : connectedComponentIn (ballsSet Vs) x ⊆ ballsSet R := by
      intro z hz
      obtain ⟨β, hβ, hzβ⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hz)
      exact mem_biUnion (x := β)
        (show β ∈ R from ⟨hβ, z, hzβ, hDB (subset_closure (hxD hz))⟩) hzβ
    have hxR : x ∈ ballsSet R := hsub (mem_connectedComponentIn hx)
    exact ⟨hxR, Subset.antisymm (connectedComponentIn_mono x hRV)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hsub)⟩
  have hfm : AEMeasurable (fun y => ENNReal.ofReal (vecEuclideanNorm (W y)) ^ (2 * d))
      volume := by
    have h : Measurable fun v : Vec d => vecEuclideanNorm v :=
      (show Continuous fun v : Vec d => vecEuclideanNorm v by
        unfold vecEuclideanNorm vecNormSq vecDot
        fun_prop).measurable
    exact ((h.comp_aemeasurable hWm).ennreal_ofReal).pow_const _
  have hsupp : ∀ y, ENNReal.ofReal (vecEuclideanNorm (W y)) ^ (2 * d) ≠ 0 ↔ W y ≠ 0 := by
    intro y
    rw [Ne, pow_eq_zero_iff (by omega), ENNReal.ofReal_eq_zero, not_iff_not]
    constructor
    · intro h
      exact vecEuclideanNorm_eq_zero_iff.1 (le_antisymm h (vecEuclideanNorm_nonneg _))
    · intro h
      exact (vecEuclideanNorm_eq_zero_iff.2 h).le
  have hmeas : ∀ x, MeasurableSet (ballsSet Us ∩ connectedComponentIn (ballsSet R) x) :=
    fun x => ((actBallsSet_isOpen Us).inter
      (actBallsSet_isOpen R).connectedComponentIn).measurableSet
  unfold activeUnion
  ext z
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨x, ⟨⟨hxR, -⟩, hpos⟩, hz⟩
    have hx : x ∈ ballsSet Vs := hRV hxR
    rcases hsplit x hx with h | h
    · rw [(hcomp x hx h).2] at hz
      exact component_subset_holeUnionA hx h hz
    · refine absurd hpos (not_lt.2 (le_of_eq ?_))
      refine (lintegral_eq_zero_iff' hfm.restrict).2 ?_
      filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem (hmeas x)] with y hy hyS
      have hyD : y ∉ D := fun hyD => disjoint_left.1 h
        (connectedComponentIn_mono x hRV hyS.2) hyD
      by_contra hc
      exact (hsupp y).1 hc (hy hyS.1 hyD)
  · intro hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    obtain ⟨hxR, hce⟩ := hcomp x hx.1 hx.2
    refine ⟨x, ⟨⟨hxR, subset_closure (hDB (subset_closure
      (hx.2 (mem_connectedComponentIn hx.1))))⟩, ?_⟩, by rwa [hce]⟩
    refine pos_iff_ne_zero.2 fun hzero => hne x hx.1 hx.2 ?_
    have h := (lintegral_eq_zero_iff' hfm.restrict).1 hzero
    have h' := (ae_restrict_iff' (hmeas x)).1 h
    filter_upwards [h'] with y hy hyS
    rw [← hce] at hyS
    by_contra hc
    exact (hsupp y).2 hc (hy hyS)

/-- The balls of `Us` of positive radius with centre in `D`. -/
@[expose] def activatorBalls (Us : Set (Label d)) (D : Set (Vec d)) : Set (Label d) :=
  {γ ∈ Us | γ.center ∈ D ∧ 0 < γ.radius}

/-- The activator current built on the balls of `Us` with centre in `D`. -/
@[expose] noncomputable def activator (i0 i1 : Fin d) (Us : Set (Label d)) (D : Set (Vec d))
    (x : Vec d) : Vec d :=
  ∑ᶠ γ ∈ activatorBalls Us D, actCurl i0 i1 (actBump γ.center γ.radius) x

theorem activator_eq_actCurl (i0 i1 : Fin d) (hfin : (activatorBalls Us D).Finite) :
    activator i0 i1 Us D = actCurl i0 i1 (actPotential hfin.toFinset) := by
  funext x
  rw [actCurl_actPotential, activator, finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- **The activator**: a current of the setting which vanishes off `D` and is nonzero on every
component of `⋃Vs` in `D`, also after adding to it a multiple of a given current, for a suitable
natural multiple. -/
theorem activator_facts {i0 i1 : Fin d} (hi : i0 ≠ i1) (hρ : 0 < ρ)
    (hUV : ballsSet Us ⊆ ballsSet Vs)
    (hsplit : ∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D ∨
      Disjoint (connectedComponentIn (ballsSet Vs) x) D)
    (hDB : closure D ⊆ eBall x₀ ρ)
    (hnest : ∀ β ∈ Vs, ∃ γ ∈ Us, 0 < γ.radius ∧
      eBall γ.center γ.radius ⊆ eBall β.center β.radius)
    (hfin : (activatorBalls Us D).Finite) :
    SweepSetting Vs x₀ ρ SweepDomain.outward (activator i0 i1 Us D) ∧
      Continuous (activator i0 i1 Us D) ∧ HasCompactSupport (activator i0 i1 Us D) ∧
      (∀ x, x ∉ D → activator i0 i1 Us D x = 0) ∧
      (∀ γ ∈ activatorBalls Us D, ∃ N : Set (Vec d),
        N ⊆ ballsSet Us ∩ connectedComponentIn (ballsSet Vs) γ.center ∧ 0 < volume N ∧
          ∀ z ∈ N, activator i0 i1 Us D z ≠ 0) ∧
      (∀ x ∈ ballsSet Vs, connectedComponentIn (ballsSet Vs) x ⊆ D →
        ∃ γ ∈ activatorBalls Us D, connectedComponentIn (ballsSet Vs) γ.center =
          connectedComponentIn (ballsSet Vs) x) := by
  set Z := activator i0 i1 Us D with hZ
  have hZeq : Z = actCurl i0 i1 (actPotential hfin.toFinset) := activator_eq_actCurl i0 i1 hfin
  have hpos : ∀ γ ∈ hfin.toFinset, 0 < γ.radius := fun γ hγ => (hfin.mem_toFinset.1 hγ).2.2
  have hball : ∀ γ ∈ activatorBalls Us D, eBall γ.center γ.radius ⊆ D := by
    intro γ hγ
    have hc : γ.center ∈ eBall γ.center γ.radius := by
      change vecEuclideanNorm (γ.center - γ.center) < γ.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hγ.2.2
    have hcV : γ.center ∈ ballsSet Vs := hUV (mem_biUnion hγ.1 hc)
    have h1 : eBall γ.center γ.radius ⊆ connectedComponentIn (ballsSet Vs) γ.center :=
      (actEBall_isPreconnected _ _).subset_connectedComponentIn hc
        ((subset_biUnion_of_mem (u := fun β : Label d => eBall β.center β.radius)
          hγ.1).trans hUV)
    rcases hsplit _ hcV with h | h
    · exact h1.trans h
    · exact absurd hγ.2.1 (disjoint_left.1 h (mem_connectedComponentIn hcV))
  have hzero : ∀ x, x ∉ D → Z x = 0 := by
    intro x hx
    rw [hZeq, actCurl_actPotential]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    exact actCurl_actBump_eq_zero (hpos γ hγ) i0 i1
      fun h => hx (hball γ (hfin.mem_toFinset.1 hγ) h)
  have hcont : Continuous Z := hZeq ▸ continuous_actCurl (actPotential_contDiff _) i0 i1
  have hcs : HasCompactSupport Z :=
    hZeq ▸ hasCompactSupport_actCurl (actPotential_hasCompactSupport hpos) i0 i1
  have hset : SweepSetting Vs x₀ ρ SweepDomain.outward Z := by
    refine ⟨hρ, fun i => ?_, ?_, ?_⟩
    · have h : MemLp (fun x => Z x i) (2 * d : ℕ) volume :=
        ((continuous_apply i).comp hcont).memLp_of_hasCompactSupport
          (hcs.comp_left (g := fun v : Vec d => v i) rfl)
      exact h.restrict _
    · exact hZeq ▸ isDivFreeOn_actCurl (actPotential_contDiff _)
        (actPotential_hasCompactSupport hpos) i0 i1
    · exact Filter.Eventually.of_forall fun x hx =>
        hzero x fun h => hx (hDB (subset_closure h))
  have hN : ∀ γ ∈ activatorBalls Us D, ∃ N : Set (Vec d),
      N ⊆ ballsSet Us ∩ connectedComponentIn (ballsSet Vs) γ.center ∧ 0 < volume N ∧
        ∀ z ∈ N, Z z ≠ 0 := by
    intro γ hγ
    obtain ⟨y, hy, hyne⟩ := exists_actCurl_ne_zero hpos hi (hfin.mem_toFinset.2 hγ)
    have hsubU : ballsSet (hfin.toFinset : Set (Label d)) ⊆ ballsSet Us :=
      biUnion_subset_biUnion_left fun β hβ =>
        (hfin.mem_toFinset.1 (Finset.mem_coe.1 hβ)).1
    have hyU : y ∈ ballsSet Us := hsubU (connectedComponentIn_subset _ _ hy)
    have hyV : y ∈ connectedComponentIn (ballsSet Vs) γ.center :=
      connectedComponentIn_mono _ (hsubU.trans hUV) hy
    refine ⟨ballsSet Us ∩ connectedComponentIn (ballsSet Vs) γ.center ∩ {z | Z z ≠ 0},
      inter_subset_left, ?_, fun z hz => hz.2⟩
    refine IsOpen.measure_pos volume (((actBallsSet_isOpen Us).inter
      (actBallsSet_isOpen Vs).connectedComponentIn).inter
        (isOpen_compl_singleton.preimage hcont)) ⟨y, ⟨hyU, hyV⟩, ?_⟩
    change Z y ≠ 0
    rw [hZeq]
    exact hyne
  refine ⟨hset, hcont, hcs, hzero, hN, fun x hx hxD => ?_⟩
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.1 hx
  obtain ⟨γ, hγ, hγr, hγβ⟩ := hnest β hβ
  have hc : γ.center ∈ eBall γ.center γ.radius := by
    change vecEuclideanNorm (γ.center - γ.center) < γ.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hγr
  have h1 : γ.center ∈ connectedComponentIn (ballsSet Vs) x :=
    actBall_subset_component hβ hxβ (hγβ hc)
  exact ⟨γ, ⟨hγ, hxD h1, hγr⟩, (connectedComponentIn_eq h1).symm⟩

/-- For finitely many sets on each of which `Z` is nonzero on a set of positive measure, some
natural multiple `m` makes `J + m Z` not a.e. zero on all of them. -/
theorem exists_nat_not_ae_eq_zero {κ : Type*} {T : Set κ} (hT : T.Finite) {A : κ → Set (Vec d)}
    {J Z : Vec d → Vec d}
    (h : ∀ k ∈ T, ∃ N : Set (Vec d), N ⊆ A k ∧ 0 < volume N ∧ ∀ z ∈ N, Z z ≠ 0) :
    ∃ m : ℕ, ∀ k ∈ T, ¬ ∀ᵐ z ∂(volume : Measure (Vec d)),
      z ∈ A k → J z + (m : ℝ) • Z z = 0 := by
  set bad : κ → Set ℕ := fun k => {m | ∀ᵐ z ∂(volume : Measure (Vec d)),
    z ∈ A k → J z + (m : ℝ) • Z z = 0} with hbad
  have hsub : ∀ k ∈ T, (bad k).Subsingleton := by
    intro k hk m hm m' hm'
    by_contra hne
    obtain ⟨N, hNA, hNpos, hNZ⟩ := h k hk
    refine hNpos.ne' ?_
    have hae : ∀ᵐ z ∂(volume : Measure (Vec d)), z ∉ N := by
      filter_upwards [hm, hm'] with z h1 h2 hz
      have h3 : ((m : ℝ) - (m' : ℝ)) • Z z = 0 := by
        have h4 : J z + (m : ℝ) • Z z - (J z + (m' : ℝ) • Z z) = 0 := by
          rw [h1 (hNA hz), h2 (hNA hz), sub_zero]
        rw [add_sub_add_left_eq_sub, ← sub_smul] at h4
        exact h4
      rcases smul_eq_zero.1 h3 with h5 | h5
      · exact hne (Nat.cast_injective (sub_eq_zero.1 h5))
      · exact hNZ z hz h5
    exact measure_eq_zero_iff_ae_notMem.2 hae
  have hfin : (⋃ k ∈ T, bad k).Finite := hT.biUnion fun k hk => (hsub k hk).finite
  obtain ⟨m, hm⟩ := hfin.exists_notMem
  exact ⟨m, fun k hk hc => hm (mem_biUnion hk hc)⟩

end IsotropicDrift.Proofs.UpdateMeasPatch

end

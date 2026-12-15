/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.KitFill
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.AnnularUnity
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.RadiusGap
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The annuli of the old obstacle in the comparison step

The facts on the root balls `i`, the weights `λ_i`, `Π` and the sets `A_i ∩ V_ext` used by the
initial competitor (Section 11).  `CmpRootGeometry` collects them; it is proved here for every
admissible hierarchy at all large base scales whose labels satisfy `r̂_β ≤ H/10⁶`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-- Geometric facts on the root balls of the old obstacle at cell side `H`. -/
structure CmpRootGeometry (p : ConstructionParams d) (st : State d) (H : ℝ) : Prop where
  radius : ∀ i ∈ oldRoots p st, 0 < i.radius ∧ i.radius ≤ H / 10 ^ 5
  ramp_supp : ∀ i ∈ oldRoots p st,
    tsupport (annularRamp p st i) ⊆ eBall i.center (1.39 * i.radius)
  disj : ∀ i ∈ oldRoots p st, ∀ j ∈ oldRoots p st, i ≠ j → i.generation = j.generation →
    Disjoint (clearAplus i.center i.radius) (clearAplus j.center j.radius)
  pi_continuous : Continuous (piAnn p st)
  pi_mem : ∀ y, piAnn p st y ∈ Icc (0 : ℝ) 1
  unity : ∀ y, piAnn p st y + ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y = 1
  finite : ∀ U : Set (Vec d), Bornology.IsBounded U →
    {i ∈ oldRoots p st | (eBall i.center (1.62 * i.radius) ∩ U).Nonempty}.Finite
  volume_pos : ∀ i ∈ oldRoots p st,
    0 < volume (clearA i.center i.radius ∩ Vext p st.labels)

private theorem cmp_one_le_cRad (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

private theorem cmp_admissible_mono {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H H' : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (h : H' ⊆ H) : IsAdmissibleHierarchy S n H' :=
  ⟨⟨fun β hβ => hH.1.1 β (h hβ), fun T hT => (hH.1.2 T hT).subset
      (fun _ hβ => ⟨h hβ.1, hβ.2⟩)⟩,
    fun β hβ γ hγ => hH.2.1 β (h hβ) γ (h hγ),
    fun β hβ => hH.2.2.1 β (h hβ),
    fun k y => (encard_mono (show {β ∈ H' | β.generation = k ∧ β.center ∈ cube y (S.r k)} ⊆
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} from
      fun _ hβ => ⟨h hβ.1, hβ.2⟩)).trans (hH.2.2.2 k y)⟩

/-- **The root geometry** holds beyond a threshold of the base scale. -/
theorem cmpRootGeometry_of_threshold (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy S n st.labels → ∀ H : ℝ,
      (∀ β ∈ st.labels, cRad d * β.radius ≤ H / 10 ^ 6) →
      CmpRootGeometry ⟨K, E, α, S, η, Λ⟩ st H := by
  have hgap : ForHierarchyScales d fun K α S => gHole S ≤ 1 / 1000 ∧
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S N H →
        ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ gHole S * (cRad d * γ.radius) := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    obtain ⟨N₁, h₁⟩ := enlargement_gHole_threshold (d := d) (K := K) hα
      (show (0 : ℝ) < 1 / 1000 by norm_num)
    obtain ⟨N₂, h₂⟩ := eventually_atTop.mp
      (Foundations.ConstitutiveCore.eventually_expanded_radius_gap K α hα)
    refine ⟨max N₁ N₂, fun S hS => ⟨h₁ S ((le_max_left _ _).trans hS), ?_⟩⟩
    exact (h₂ S.mBase ((le_max_right _ _).trans hS) S rfl).2.2
  apply ForHierarchyScales.mono (ForHierarchyScales.and hgap
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (oldRoots_clearAplus_disjoint hd)
    (ForHierarchyScales.and (piAnn_continuous_and_bounds hd)
    (ForHierarchyScales.and (piAnn_add_lamAnn_finsum_eq_one hd)
    (ForHierarchyScales.and (oldRoots_subset_dilated_nominal hd)
    (ForHierarchyScales.and (oldObstacle_near_root_cases hd)
    (ForHierarchyScales.and (oldObstacle_closure_ae_subset hd)
      (hierarchy_half_volume hd)))))))))
  rintro K α S ⟨⟨hg, hgp⟩, hsupp, hdisj, hpi, hunity, hroots, hnear, hcl, hhalf⟩
    E η Λ n st hH H hrad
  set p : ConstructionParams d := ⟨K, E, α, S, η, Λ⟩ with hp
  have hC := cmp_one_le_cRad d
  have hpi' := hpi n st hH p
  have hroot (i : Label d) (hi : i ∈ oldRoots p st) :
      ∃ β ∈ st.labels, i = ⟨β.center, 2.50 * β.radius, β.generation⟩ := by
    obtain ⟨β, hβ, he⟩ := hroots n st hH p hi
    exact ⟨β, hβ, he.symm⟩
  refine ⟨fun i hi => ?_, hsupp n st hH p, hdisj n st hH p, hpi'.1, hpi'.2.1,
    hunity n st hH p, fun U hU => ?_, fun i hi => ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := hroot i hi
    have hβ0 := (hH.1.1 β hβ).1
    have h := (le_mul_of_one_le_left hβ0.le hC).trans (hrad β hβ)
    have hH0 : 0 ≤ H := by linarith only [h, hβ0]
    change 0 < 2.50 * β.radius ∧ 2.50 * β.radius ≤ H / 10 ^ 5
    exact ⟨by linarith only [hβ0], by linarith only [h, hH0]⟩
  · have hfin := Foundations.ConstitutiveCore.finite_labels_meeting_ten (p := p) (N := n) hH hU
    refine (hfin.image fun β : Label d =>
      (⟨β.center, 2.50 * β.radius, β.generation⟩ : Label d)).subset ?_
    rintro i ⟨hi, y, hy, hyU⟩
    obtain ⟨β, hβ, rfl⟩ := hroot i hi
    have hβ0 := (hH.1.1 β hβ).1
    refine ⟨β, ⟨hβ, y, ?_, hyU⟩, rfl⟩
    refine lt_of_lt_of_le (show vecEuclideanNorm (y - β.center) <
      1.62 * (2.50 * β.radius) from hy) ?_
    have h := le_mul_of_one_le_left hβ0.le hC
    linarith only [h, hβ0]
  · obtain ⟨β, hβ, hiβ⟩ := hroot i hi
    have hβ0 := (hH.1.1 β hβ).1
    have hb : i.radius = 2.50 * β.radius := by rw [hiβ]
    have hc : i.center = β.center := by rw [hiβ]
    have hgen : i.generation = β.generation := by rw [hiβ]
    have hbpos : 0 < i.radius := by
      rw [hb]
      linarith only [hβ0]
    have hd0 : 0 < d := by omega
    let y : Vec d := i.center + (1.35 * i.radius) • basisVec ⟨0, hd0⟩
    set s : ℝ := i.radius / 100 with hs
    have hspos : 0 < s := div_pos hbpos (by norm_num)
    have hy : vecEuclideanNorm (y - i.center) = 1.35 * i.radius := by
      rw [show y - i.center = (1.35 * i.radius) • basisVec ⟨0, hd0⟩ from
        add_sub_cancel_left _ _, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec,
        abs_of_pos (mul_pos (by norm_num) hbpos), mul_one]
    set H' : Set (Label d) := {γ ∈ st.labels | γ.generation < i.generation} with hH'
    have hadm' : IsAdmissibleHierarchy S n H' := cmp_admissible_mono hH fun _ h => h.1
    have hθ : (4.05 : ℝ) ≤ 6 * cRad d * cAttach d := by
      have h1 : 1 ≤ cRad d * cAttach d := one_le_mul_of_one_le_of_one_le hC (one_le_cAttach d)
      linarith only [h1]
    have hsmall : ∀ γ ∈ H', (eBall γ.center (4.05 * γ.radius) ∩ eBall y s).Nonempty →
        4.05 * γ.radius ≤ s / 4 := by
      intro γ hγ _
      have h := hgp n st.labels hH γ hγ.1 β hβ (hgen ▸ hγ.2)
      have hγ0 := (hH.1.1 γ hγ.1).1
      have h' : cRad d * γ.radius ≤ cRad d * (β.radius / 1000) := by
        refine h.trans ?_
        have h2 := mul_le_mul_of_nonneg_right hg
          (mul_nonneg (zero_le_one.trans hC) hβ0.le)
        linarith only [h2]
      have h'' := le_of_mul_le_mul_left h' (zero_lt_one.trans_le hC)
      rw [hs, hb]
      linarith only [h'', hβ0]
    have hvol := hhalf n H' hadm' y s hspos 4.05 (by norm_num) hθ hsmall
    have hball : 0 < volume (eBall y s) := by
      have h : IsOpen (eBall y s) := Foundations.ConstitutiveCore.isOpen_eBall y s
      refine h.measure_pos volume ⟨y, ?_⟩
      change vecEuclideanNorm (y - y) < s
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hspos
    have hA : 0 < volume (eBall y s \ ballUnion 4.05 H') :=
      (ENNReal.div_pos hball.ne' (by norm_num)).trans_le hvol
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hcl n st hH p] with x hx hxA
    change x ∈ eBall y s \ ballUnion 4.05 H' at hxA
    obtain ⟨hxs, hxU⟩ := hxA
    have hxs' : vecEuclideanNorm (x - y) < s := hxs
    have h1 := vecEuclideanNorm_add_le (x - y) (y - i.center)
    rw [sub_add_sub_cancel] at h1
    have h2 := vecEuclideanNorm_add_le (y - x) (x - i.center)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm y x] at h2
    have hlo : 1.10 * i.radius < vecEuclideanNorm (x - i.center) := by
      linarith only [h2, hy, hxs', hs, hbpos]
    have hlo' : 1.15 * i.radius < vecEuclideanNorm (x - i.center) := by
      linarith only [h2, hy, hxs', hs, hbpos]
    have hhi : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := by
      linarith only [h1, hy, hxs', hs, hbpos]
    refine ⟨⟨hlo, hhi⟩, fun hxcl => ?_⟩
    have h162 : x ∈ eBall i.center (1.62 * i.radius) := by
      change vecEuclideanNorm (x - i.center) < 1.62 * i.radius
      linarith only [hhi, hbpos]
    rcases hnear n st hH p i hi x (hx hxcl) h162 with h | ⟨j, hj, hjg, hxj⟩
    · exact absurd (show vecEuclideanNorm (x - i.center) < 1.15 * i.radius from h)
        (not_lt.mpr hlo'.le)
    · obtain ⟨γ, hγ, hjγ⟩ := hroot j hj
      refine hxU (mem_iUnion₂.mpr ⟨γ, ⟨hγ, ?_⟩, ?_⟩)
      · have : j.generation = γ.generation := by rw [hjγ]
        omega
      · rw [hjγ] at hxj
        change vecEuclideanNorm (x - γ.center) < 4.05 * γ.radius
        change vecEuclideanNorm (x - γ.center) < 1.62 * (2.50 * γ.radius) at hxj
        linarith only [hxj]

/-- `λ_i ∈ [0,1]`. -/
theorem cmp_lamAnn_mem_Icc (p : ConstructionParams d) (st : State d) (i : Label d)
    (y : Vec d) :
    lamAnn p st i y ∈ Icc (0 : ℝ) 1 := by
  have hr (j : Label d) := (annularRamp_continuous_and_mem_Icc p st j).2 y
  have h1 : (∏ᶠ (j ∈ oldRoots p st) (_ : i.generation < j.generation),
      (1 - annularRamp p st j y)) ∈ Icc (0 : ℝ) 1 := by
    have hmul : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a * b ∈ Icc (0 : ℝ) 1 :=
      fun a b ha hb => ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩
    have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine finprod_induction (p := fun a : ℝ => a ∈ Icc (0 : ℝ) 1) hone hmul fun j => ?_
    refine finprod_induction (p := fun a : ℝ => a ∈ Icc (0 : ℝ) 1) hone hmul fun _ => ?_
    refine finprod_induction (p := fun a : ℝ => a ∈ Icc (0 : ℝ) 1) hone hmul fun _ => ?_
    exact ⟨sub_nonneg.mpr (hr j).2, sub_le_self _ (hr j).1⟩
  exact ⟨mul_nonneg (hr i).1 h1.1,
    (mul_le_mul (hr i).2 h1.2 h1.1 zero_le_one).trans_eq (one_mul 1)⟩

section Facts

variable {p : ConstructionParams d} {st : State d} {H : ℝ} (G : CmpRootGeometry p st H)
include G

/-- `λ_i` is `5/b_i`-Lipschitz. -/
theorem CmpRootGeometry.lam_lip {i : Label d} (hi : i ∈ oldRoots p st) :
    EucLip (5 / i.radius) (lamAnn p st i) :=
  (lamAnn_eucLip_of_ramp_support p st hi (G.radius i hi).1 (G.ramp_supp i hi)).1

/-- `supp λ_i ⊆ B_{1.39 b_i}(p_i)`. -/
theorem CmpRootGeometry.lam_supp {i : Label d} (hi : i ∈ oldRoots p st) :
    tsupport (lamAnn p st i) ⊆ eBall i.center (1.39 * i.radius) :=
  (lamAnn_eucLip_of_ramp_support p st hi (G.radius i hi).1 (G.ramp_supp i hi)).2.1

/-- `λ_i(y) ≠ 0` only on `B_{1.39 b_i}(p_i)`. -/
theorem CmpRootGeometry.mem_ball_of_lam_ne {i : Label d} (hi : i ∈ oldRoots p st)
    {y : Vec d} (hy : lamAnn p st i y ≠ 0) :
    vecEuclideanNorm (y - i.center) < 1.39 * i.radius :=
  G.lam_supp hi (subset_tsupport _ hy)

/-- The data `∇λ_i`: it agrees a.e. with the classical gradient, `|∇λ_i| ≤ 5/b_i`, and it
vanishes off `A_i`. -/
theorem CmpRootGeometry.dlam_facts {i : Label d} (hi : i ∈ oldRoots p st)
    {D : Vec d → Vec d} (hD : VecMemLp ⊤ univ D)
    (hgrad : HasWeakGradientOn univ (lamAnn p st i) D) :
    ∀ᵐ y ∂volume, D y = classicalGradient (lamAnn p st i) y ∧
      vecEuclideanNorm (D y) ≤ 5 / i.radius ∧
      (D y ≠ 0 → y ∈ clearA i.center i.radius) := by
  have hr := (G.radius i hi).1
  filter_upwards [weak_gradient_ae_eq_fderiv_of_eucLip (div_nonneg (by norm_num) hr.le)
    (G.lam_lip hi) hD hgrad, lamAnn_weak_gradient_le_of_ramp_support p st hi hr
      (G.ramp_supp i hi) hD hgrad] with y h1 h2
  exact ⟨h1, h2.1, fun hne => by
    by_contra h
    exact hne (h2.2 (Or.inl h))⟩

/-- At almost every point at most one of the gradients `∇λ_i` is nonzero. -/
theorem CmpRootGeometry.dlam_unique {D : Label d → Vec d → Vec d} {I : Finset (Label d)}
    (hI : ∀ i ∈ I, i ∈ oldRoots p st)
    (hD : ∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (D i) ∧
      HasWeakGradientOn univ (lamAnn p st i) (D i)) :
    ∀ᵐ y ∂volume, ∀ i ∈ I, ∀ j ∈ I, D i y ≠ 0 → D j y ≠ 0 → i = j := by
  have hall : ∀ᵐ y ∂volume, ∀ i ∈ I,
      (D i y ≠ 0 → y ∈ clearA i.center i.radius) ∧
      ((∃ j ∈ oldRoots p st, j.generation < i.generation ∧
        y ∈ eBall j.center (1.62 * j.radius)) → D i y = 0) := by
    refine (eventually_all_finset I).mpr fun i hi => ?_
    have hi' := hI i hi
    filter_upwards [lamAnn_weak_gradient_le_of_ramp_support p st hi' (G.radius i hi').1
      (G.ramp_supp i hi') (hD i hi').1 (hD i hi').2] with y h
    exact ⟨fun hne => by
      by_contra h'
      exact hne (h.2 (Or.inl h')), fun h' => h.2 (Or.inr (Or.inr h'))⟩
  filter_upwards [hall] with y hy i hi j hj hDi hDj
  have hlt : ∀ a ∈ I, ∀ b ∈ I, D a y ≠ 0 → D b y ≠ 0 → ¬ a.generation < b.generation := by
    intro a ha b hb hDa hDb hab
    have hA := (hy a ha).1 hDa
    refine hDb ((hy b hb).2 ⟨a, hI a ha, hab, ?_⟩)
    exact (show vecEuclideanNorm (y - a.center) < 1.60 * a.radius from hA.2).trans
      (mul_lt_mul_of_pos_right (by norm_num) (G.radius a (hI a ha)).1)
  by_contra hne
  have hgen : i.generation = j.generation :=
    le_antisymm (not_lt.mp (hlt j hj i hi hDj hDi)) (not_lt.mp (hlt i hi j hj hDi hDj))
  have hplus : ∀ a ∈ I, D a y ≠ 0 → y ∈ clearAplus a.center a.radius := by
    intro a ha hDa
    have hA := (hy a ha).1 hDa
    have hr := (G.radius a (hI a ha)).1
    have h1 : 1.10 * a.radius < vecEuclideanNorm (y - a.center) := hA.1
    have h2 : vecEuclideanNorm (y - a.center) < 1.60 * a.radius := hA.2
    exact ⟨show 1.08 * a.radius < vecEuclideanNorm (y - a.center) by
        linarith only [h1, hr],
      show vecEuclideanNorm (y - a.center) < 1.62 * a.radius by linarith only [h2, hr]⟩
  exact disjoint_left.mp (G.disj i (hI i hi) j (hI j hj) hne hgen) (hplus i hi hDi)
    (hplus j hj hDj)

end Facts

end IsotropicDrift.UpdateCompetitor

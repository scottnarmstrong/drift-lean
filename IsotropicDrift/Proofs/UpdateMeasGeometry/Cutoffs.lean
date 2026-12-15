/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Holes
public import IsotropicDrift.Proofs.UpdateMeasGeometry.QuotientDist

/-!
# The cutoffs of a random hierarchy are jointly measurable (Section 11)

The annular ramps `φ_i`, the functions `λ_i` and `Π` of d.update(ii), the cutoffs `ζ_D` of
`l.patch` and the products `Π`, `ω_{D'}` over the neighbouring holes are measurable jointly in the
parameter, the (random) index and the point.  The only inputs are the listings of the root balls of
the old obstacle and of the retained balls of the hole obstacle.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {d : ℕ}

/-! ### The cutoffs of the old obstacle -/

/-- **The annular ramp `φ_i`** for a random index `i` and a random point. -/
theorem measurable_annularRamp {p : ConstructionParams d} {st : Ω → State d}
    (hR : HasMeasListing fun ω => oldRoots p (st ω)) {φ : X → Ω} {i : X → Label d}
    {y : X → Vec d} (hφ : Measurable φ) (hi : Measurable i) (hy : Measurable y) :
    Measurable fun a => annularRamp p (st (φ a)) (i a) (y a) := by
  have hF : HasMeasListing fun s : Ω × Label d =>
      {j ∈ oldRoots p (st s.1) | j.generation < s.2.generation} :=
    (hR.comp (φ := Prod.fst (β := Label d)) measurable_fst).filter
      (P := fun s j => j.generation < s.2.generation)
      (measurableSet_lt (measurable_labelGeneration.comp measurable_snd)
        (measurable_labelGeneration.comp measurable_fst.snd))
  have hg : Measurable fun j : Label d => ((j.center, 1.62 * j.radius) : Vec d × ℝ) :=
    measurable_labelCenter.prodMk (measurable_labelRadius.const_mul 1.62)
  have hd := measurable_quotientDistBalls (hF.image hg) (φ := fun a => (φ a, i a))
    (x := y) (y := fun a => (i a).center) (hφ.prodMk hi) hy (measurable_labelCenter.comp hi)
  have hset : ∀ a, {q : Vec d × ℝ | ∃ j ∈ oldRoots p (st (φ a)),
        j.generation < (i a).generation ∧ q = (j.center, 1.62 * j.radius)} =
      (fun j : Label d => ((j.center, 1.62 * j.radius) : Vec d × ℝ)) ''
        {j ∈ oldRoots p (st (φ a)) | j.generation < (i a).generation} := by
    intro a
    ext q
    exact ⟨fun ⟨j, hj, hlt, h⟩ => ⟨j, ⟨hj, hlt⟩, h.symm⟩,
      fun ⟨j, ⟨hj, hlt⟩, h⟩ => ⟨j, hj, hlt, h.symm⟩⟩
  unfold annularRamp
  simp only [hset]
  have hri : Measurable fun a => (i a).radius := measurable_labelRadius.comp hi
  exact measurable_updateRamp (hri.const_mul 1.15) (hri.const_mul 1.37) hd

/-- **The cutoff `λ_i`** for a random index `i` and a random point. -/
theorem measurable_lamAnn {p : ConstructionParams d} {st : Ω → State d}
    (hR : HasMeasListing fun ω => oldRoots p (st ω)) {φ : X → Ω} {i : X → Label d}
    {y : X → Vec d} (hφ : Measurable φ) (hi : Measurable i) (hy : Measurable y) :
    Measurable fun a => lamAnn p (st (φ a)) (i a) (y a) := by
  classical
  have heq : (fun a => lamAnn p (st (φ a)) (i a) (y a)) = fun a =>
      annularRamp p (st (φ a)) (i a) (y a) * ∏ᶠ j ∈ oldRoots p (st (φ a)),
        if (i a).generation < j.generation then 1 - annularRamp p (st (φ a)) j (y a) else 1 := by
    funext a
    unfold lamAnn
    exact congrArg _ (finprod_congr fun j => finprod_congr fun _ => finprod_eq_if)
  rw [heq]
  refine (measurable_annularRamp hR hφ hi hy).mul
    (hR.measurable_finprod (M := ℝ) hφ (g := fun a j =>
      if (i a).generation < j.generation then 1 - annularRamp p (st (φ a)) j (y a) else 1) ?_)
  refine Measurable.ite (measurableSet_lt
    (measurable_labelGeneration.comp (hi.comp measurable_fst))
    (measurable_labelGeneration.comp measurable_snd)) ?_ measurable_const
  exact measurable_const.sub (measurable_annularRamp (X := X × Label d) hR
    (hφ.comp measurable_fst) measurable_snd (hy.comp measurable_fst))

/-- **The product `Π`** of the old obstacle at a random point. -/
theorem measurable_piAnn {p : ConstructionParams d} {st : Ω → State d}
    (hR : HasMeasListing fun ω => oldRoots p (st ω)) {φ : X → Ω} {y : X → Vec d}
    (hφ : Measurable φ) (hy : Measurable y) :
    Measurable fun a => piAnn p (st (φ a)) (y a) := by
  unfold piAnn
  refine hR.measurable_finprod (M := ℝ) hφ
    (g := fun a j => 1 - annularRamp p (st (φ a)) j (y a)) ?_
  exact measurable_const.sub (measurable_annularRamp (X := X × Label d) hR
    (hφ.comp measurable_fst) measurable_snd (hy.comp measurable_fst))

/-! ### The cutoffs of the holes -/

/-- **The cutoff `ζ_{D'}` of l.patch** for a random hole `D'` (given by its root data) and a random
point. -/
theorem measurable_holeCutoff {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    {c : X → Vec d} {r : X → ℝ} {y : X → Vec d} (hφ : Measurable φ) (hc : Measurable c)
    (hr : Measurable r) (hy : Measurable y) :
    Measurable fun a => holeCutoff p (H (φ a))
      (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a)) (y a) := by
  have hgen : Measurable fun s : (Ω × ℕ) × (Vec d × ℝ) => holeGen p (H s.1.1)
      (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H s.1.1)))) s.2.1 s.2.2) :=
    measurable_holeGen (X := (Ω × ℕ) × (Vec d × ℝ)) (p := p) hB measurable_fst.fst
      measurable_snd.fst measurable_snd.snd
  have hF : HasMeasListing fun s : Ω × ℕ =>
      {q ∈ rootData (obstacleBalls 2.50 (holeList (H s.1))) | holeGen p (H s.1)
        (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H s.1)))) q.1 q.2) < s.2} :=
    ((hasMeasListing_rootData hB).comp (φ := Prod.fst (β := ℕ)) measurable_fst).filter
      (P := fun s q => holeGen p (H s.1)
        (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H s.1)))) q.1 q.2) < s.2)
      (measurableSet_lt hgen measurable_fst.snd)
  have hg : Measurable fun q : Vec d × ℝ => ((q.1, 1.65 * q.2) : Vec d × ℝ) :=
    measurable_fst.prodMk (measurable_snd.const_mul 1.65)
  have hk := measurable_holeGen (p := p) hB hφ hc hr
  have hd := measurable_quotientDistBalls (hF.image hg)
    (φ := fun a => (φ a, holeGen p (H (φ a))
      (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a))))
    (x := y) (y := c) (hφ.prodMk hk) hy hc
  have hset : ∀ a (D' : Hole d), {q : Vec d × ℝ | ∃ D'' ∈ holes p (H (φ a)),
        holeGen p (H (φ a)) D'' < holeGen p (H (φ a)) D' ∧
          q = (D''.rootCenter, 1.65 * D''.rootRadius)} =
      (fun q : Vec d × ℝ => ((q.1, 1.65 * q.2) : Vec d × ℝ)) ''
        {q ∈ rootData (obstacleBalls 2.50 (holeList (H (φ a)))) | holeGen p (H (φ a))
          (holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) q.1 q.2) <
            holeGen p (H (φ a)) D'} := by
    intro a D'
    ext s
    rw [holes_eq_image (p := p) (hpos (φ a))]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hlt, h⟩
      exact ⟨q, ⟨hq, hlt⟩, h.symm⟩
    · rintro ⟨q, ⟨hq, hlt⟩, h⟩
      exact ⟨_, ⟨q, hq, rfl⟩, hlt, h.symm⟩
  unfold holeCutoff
  simp only [hset]
  exact measurable_updateRamp measurable_const measurable_const (hd.div hr)

private theorem finprod_mem_sep_eq_ite {α M : Type*} [CommMonoid M] (A : Set α) (P : α → Prop)
    [DecidablePred P] (f : α → M) :
    ∏ᶠ x ∈ {x ∈ A | P x}, f x = ∏ᶠ x ∈ A, if P x then f x else 1 := by
  classical
  rw [finprod_mem_def, finprod_mem_def]
  refine finprod_congr fun x => ?_
  by_cases hA : x ∈ A <;> by_cases hP : P x <;> simp [hA, hP]

/-- A product over the holes satisfying a condition, for instance over the neighbouring holes of
l.patch: the condition and the term only have to be measurable along root data. -/
theorem measurable_finprod_holes_sep {M : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] [MeasurableSingletonClass M] {p : ConstructionParams d}
    {H : Ω → Set (Label d)} (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    (hφ : Measurable φ) {P : X → Hole d → Prop} {g : X → Hole d → M}
    (hP : MeasurableSet {s : X × (Vec d × ℝ) | P s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)})
    (hg : Measurable fun s : X × (Vec d × ℝ) => g s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)) :
    Measurable fun a => ∏ᶠ D ∈ {D ∈ holes p (H (φ a)) | P a D}, g a D := by
  classical
  simp only [finprod_mem_sep_eq_ite]
  exact measurable_finprod_holes hB hpos hφ (g := fun a D => if P a D then g a D else 1)
    (Measurable.ite hP hg measurable_const)

private theorem finsum_mem_sep_eq_ite {α M : Type*} [AddCommMonoid M] (A : Set α)
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    ∑ᶠ x ∈ {x ∈ A | P x}, f x = ∑ᶠ x ∈ A, if P x then f x else 0 := by
  classical
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun x => ?_
  by_cases hA : x ∈ A <;> by_cases hP : P x <;> simp [hA, hP]

/-- The additive form of `measurable_finprod_holes_sep`. -/
theorem measurable_finsum_holes_sep {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] [MeasurableSingletonClass M] {p : ConstructionParams d}
    {H : Ω → Set (Label d)} (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    (hφ : Measurable φ) {P : X → Hole d → Prop} {g : X → Hole d → M}
    (hP : MeasurableSet {s : X × (Vec d × ℝ) | P s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)})
    (hg : Measurable fun s : X × (Vec d × ℝ) => g s.1 (holeOfRoot
      (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2)) :
    Measurable fun a => ∑ᶠ D ∈ {D ∈ holes p (H (φ a)) | P a D}, g a D := by
  classical
  simp only [finsum_mem_sep_eq_ite]
  exact measurable_finsum_holes hB hpos hφ (g := fun a D => if P a D then g a D else 0)
    (Measurable.ite hP hg measurable_const)

/-- The condition "`D' ≠ D` and `D'` meets `B_{1.4}`" of l.patch is measurable along root data. -/
theorem measurableSet_patchNeighbour {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω))) {φ : X → Ω}
    {c : X → Vec d} {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {s : X × (Vec d × ℝ) |
      holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2 ≠
          holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) (c s.1) (r s.1) ∧
        ((holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ s.1))))) s.2.1 s.2.2).carrier ∩
          eBall (c s.1) (1.4 * r s.1)).Nonempty} := by
  refine MeasurableSet.inter ?_ ?_
  · simp only [holeOfRoot_eq_iff]
    exact ((measurableSet_eq_fun measurable_snd.fst (hc.comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_snd.snd (hr.comp measurable_fst))).compl
  · have hcar := hasBallListing_holeOfRoot (X := X × (Vec d × ℝ)) hB (fun s => s.2.2)
      (hφ.comp measurable_fst) measurable_snd.fst
    exact hcar.measurableSet_inter_eBall_nonempty measurable_id (hc.comp measurable_fst)
      ((hr.comp measurable_fst).const_mul 1.4)

/-- **The product `Π` of l.patch** over the neighbouring holes of a random hole `D`. -/
theorem measurable_patchPi {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    {c : X → Vec d} {r : X → ℝ} {y : X → Vec d} (hφ : Measurable φ) (hc : Measurable c)
    (hr : Measurable r) (hy : Measurable y) :
    Measurable fun a =>
      let D := holeOfRoot (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a)
      ∏ᶠ D' ∈ {D' ∈ holes p (H (φ a)) | D' ≠ D ∧
          (D'.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty},
        (1 - holeCutoff p (H (φ a)) D' (y a)) := by
  refine measurable_finprod_holes_sep (M := ℝ) hB hpos hφ
    (P := fun a D' => D' ≠ holeOfRoot
        (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a) ∧
      (D'.carrier ∩ eBall (c a) (1.4 * r a)).Nonempty)
    (g := fun a D' => 1 - holeCutoff p (H (φ a)) D' (y a))
    (measurableSet_patchNeighbour hB hφ hc hr) ?_
  exact measurable_const.sub (measurable_holeCutoff (X := X × (Vec d × ℝ)) hB hpos
    (hφ.comp measurable_fst) measurable_snd.fst measurable_snd.snd (hy.comp measurable_fst))

/-- **The function `ω_{D'}` of l.patch**: `D` is the hole of the correction, `D'` the member of
the partition; both are random holes given by their root data. -/
theorem measurable_patchOmega {p : ConstructionParams d} {H : Ω → Set (Label d)}
    (hB : HasMeasListing fun ω => obstacleBalls 2.50 (holeList (H ω)))
    (hpos : ∀ ω, ∀ B ∈ obstacleBalls 2.50 (holeList (H ω)), 0 < B.radius) {φ : X → Ω}
    {c c' : X → Vec d} {r r' : X → ℝ} {y : X → Vec d} (hφ : Measurable φ) (hc : Measurable c)
    (hr : Measurable r) (hc' : Measurable c') (hr' : Measurable r') (hy : Measurable y) :
    Measurable fun a =>
      let W := ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))
      let D := holeOfRoot W (c a) (r a)
      let D' := holeOfRoot W (c' a) (r' a)
      holeCutoff p (H (φ a)) D' (y a) *
        ∏ᶠ (D'' ∈ {D'' ∈ holes p (H (φ a)) | D'' ≠ D ∧
            (D''.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty})
          (_ : holeGen p (H (φ a)) D' < holeGen p (H (φ a)) D''),
          (1 - holeCutoff p (H (φ a)) D'' (y a)) := by
  refine (measurable_holeCutoff hB hpos hφ hc' hr' hy).mul ?_
  refine measurable_finprod_holes_sep (M := ℝ) (p := p) hB hpos hφ
    (P := fun a D'' => D'' ≠ holeOfRoot
        (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c a) (r a) ∧
      (D''.carrier ∩ eBall (c a) (1.4 * r a)).Nonempty)
    (g := fun a D'' => ∏ᶠ _ : holeGen p (H (φ a)) (holeOfRoot
          (ballsUnion (obstacleBalls 2.50 (holeList (H (φ a))))) (c' a) (r' a)) <
        holeGen p (H (φ a)) D'', (1 - holeCutoff p (H (φ a)) D'' (y a)))
    (measurableSet_patchNeighbour hB hφ hc hr) ?_
  simp only [finprod_eq_if]
  refine Measurable.ite (measurableSet_lt
    (measurable_holeGen (X := X × (Vec d × ℝ)) (p := p) hB (hφ.comp measurable_fst)
      (hc'.comp measurable_fst) (hr'.comp measurable_fst))
    (measurable_holeGen (X := X × (Vec d × ℝ)) (p := p) hB (hφ.comp measurable_fst)
      measurable_snd.fst measurable_snd.snd)) ?_ measurable_const
  exact measurable_const.sub (measurable_holeCutoff (X := X × (Vec d × ℝ)) hB hpos
    (hφ.comp measurable_fst) measurable_snd.fst measurable_snd.snd (hy.comp measurable_fst))

end IsotropicDrift.Proofs.UpdateMeasGeometry

end

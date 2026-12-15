/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.ConfigurationRoutes
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

/-!
# Measurability of truncated quotient distance

A strict sublevel set is witnessed by a finite route. For fixed
directions in the unit ball, the price of its paid links is continuous
in the route's ball parameters.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal Classical

namespace IsotropicDrift.Construction

variable {d : ℕ}

private abbrev Direction (d : ℕ) := {u : Vec d // u ∈ closedEBall 0 1}

private def ballPoint (B : Vec d × ℝ) (u : Direction d) : Vec d :=
  B.1 + B.2 • u.val

private theorem ballPoint_mem (B : Vec d × ℝ) (hB : 0 ≤ B.2) (u : Direction d) :
    ballPoint B u ∈ closedEBall B.1 B.2 := by
  change vecEuclideanNorm (B.1 + B.2 • u.val - B.1) ≤ B.2
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg hB]
  have hu : vecEuclideanNorm (u.val - 0) ≤ 1 := u.property
  rw [sub_zero] at hu
  exact mul_le_of_le_one_right hB hu

private theorem exists_ballPoint (B : Vec d × ℝ) (hB : 0 ≤ B.2)
    {x : Vec d} (hx : x ∈ closedEBall B.1 B.2) : ∃ u : Direction d, ballPoint B u = x := by
  change vecEuclideanNorm (x - B.1) ≤ B.2 at hx
  rcases hB.eq_or_lt with hzero | hpos
  · have he : x = B.1 := sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
      (le_antisymm (hx.trans hzero.symm.le) (vecEuclideanNorm_nonneg _)))
    refine ⟨⟨0, ?_⟩, ?_⟩
    · change vecEuclideanNorm ((0 : Vec d) - 0) ≤ 1
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact zero_le_one
    · simp only [ballPoint, smul_zero, add_zero, he]
  · refine ⟨⟨B.2⁻¹ • (x - B.1), ?_⟩, ?_⟩
    · change vecEuclideanNorm (B.2⁻¹ • (x - B.1) - 0) ≤ 1
      rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos,
        mul_one]
      exact hx
    · simp only [ballPoint, smul_inv_smul₀ hpos.ne', add_sub_cancel]

private theorem continuous_ballPoint (u : Direction d) :
    Continuous (fun B : Vec d × ℝ => ballPoint B u) :=
  continuous_fst.add (continuous_snd.smul continuous_const)

private noncomputable def chainCost : (n : ℕ) → Vec d → Vec d →
    (Fin n → Vec d × ℝ) → (Fin n → Direction d × Direction d) → ℝ
  | 0, x, y, _, _ => vecEuclideanNorm (x - y)
  | n + 1, x, y, B, u =>
      vecEuclideanNorm (x - ballPoint (B 0) (u 0).1) +
        chainCost n (ballPoint (B 0) (u 0).2) y (fun i => B i.succ) (fun i => u i.succ)

private theorem continuous_chainCost {T : Type*} [TopologicalSpace T] (n : ℕ)
    (u : Fin n → Direction d × Direction d)
    {x y : T → Vec d} {B : T → Fin n → Vec d × ℝ}
    (hx : Continuous x) (hy : Continuous y) (hB : ∀ i, Continuous fun v => B v i) :
    Continuous fun v => chainCost n (x v) (y v) (B v) u := by
  induction n generalizing x y with
  | zero => exact continuous_vecEuclideanNorm.comp (hx.sub hy)
  | succ n ih =>
    simp only [chainCost]
    exact (continuous_vecEuclideanNorm.comp (hx.sub
      ((continuous_ballPoint (u 0).1).comp (hB 0)))).add
      (ih _ ((continuous_ballPoint (u 0).2).comp (hB 0)) hy (fun i => hB i.succ))

private theorem euclidean_triangle (a b c : Vec d) :
    vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
  conv_lhs => rw [← sub_add_sub_cancel a b c]
  exact vecEuclideanNorm_add_le _ _

private theorem chainCost_le_add (n : ℕ) (x z y : Vec d)
    (B : Fin n → Vec d × ℝ) (u : Fin n → Direction d × Direction d) :
    chainCost n x y B u ≤ vecEuclideanNorm (x - z) + chainCost n z y B u := by
  cases n with
  | zero => exact euclidean_triangle x z y
  | succ n =>
    simp only [chainCost, ← add_assoc]
    exact add_le_add (euclidean_triangle _ _ _) le_rfl

private theorem exists_chainCost_le_paidLength (F : Set (Vec d × ℝ))
    (hF : ∀ B ∈ F, 0 ≤ B.2) {x y : Vec d} {P : List (Vec d)}
    (hP : IsPolygonPath x y P) :
    ∃ (n : ℕ) (B : Fin n → Vec d × ℝ) (u : Fin n → Direction d × Direction d),
      (∀ i, B i ∈ F) ∧ chainCost n x y B u ≤ paidLength F P := by
  induction P generalizing x with
  | nil => cases hP.1
  | cons a P ih =>
    have ha : a = x := Option.some.inj hP.1
    subst a
    cases P with
    | nil =>
      have hxy : x = y := Option.some.inj hP.2
      subst y
      refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      change vecEuclideanNorm (x - x) ≤ 0
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    | cons z P =>
      have htail : IsPolygonPath z y (z :: P) :=
        ⟨rfl, by simpa only [List.getLast?_cons_cons] using hP.2⟩
      obtain ⟨n, B, u, hB, hc⟩ := ih htail
      rw [paidLength_cons_cons]
      split
      · rename_i he
        obtain ⟨E, hE, hx, hz⟩ := he
        obtain ⟨e, rfl⟩ := exists_ballPoint E (hF E hE) hx
        obtain ⟨f, rfl⟩ := exists_ballPoint E (hF E hE) hz
        refine ⟨n + 1, Fin.cons E B, Fin.cons (e, f) u, ?_, ?_⟩
        · exact Fin.cases (by simpa only [Fin.cons_zero] using hE)
            (fun i => by simpa only [Fin.cons_succ] using hB i)
        · simp only [chainCost, Fin.cons_zero, Fin.cons_succ, sub_self,
            vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
          exact hc
      · refine ⟨n, B, u, hB, (chainCost_le_add n x z y B u).trans ?_⟩
        rw [vecEuclideanNorm_sub_comm z x]
        exact add_le_add le_rfl hc

private theorem quotientDistBalls_le_link (F : Set (Vec d × ℝ)) (x z y : Vec d) :
    quotientDistBalls F x y ≤ vecEuclideanNorm (x - z) + quotientDistBalls F z y := by
  refine (quotientDistBalls_le_prefix F x z y).trans (add_le_add ?_ le_rfl)
  rw [vecEuclideanNorm_sub_comm x z]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem quotientDistBalls_le_chainCost (F : Set (Vec d × ℝ)) (hF : ∀ B ∈ F, 0 ≤ B.2)
    (n : ℕ) (x y : Vec d) (B : Fin n → Vec d × ℝ) (u : Fin n → Direction d × Direction d)
    (hB : ∀ i, B i ∈ F) : quotientDistBalls F x y ≤ chainCost n x y B u := by
  induction n generalizing x with
  | zero =>
    have hdiag : quotientDistBalls F y y ≤ 0 :=
      quotientDistBalls_le_paidLength F (P := [y]) (⟨rfl, rfl⟩ : IsPolygonPath y y [y])
    exact (quotientDistBalls_le_link F x y y).trans (add_le_add le_rfl hdiag)
      |>.trans_eq (add_zero _)
  | succ n ih =>
    let a := ballPoint (B 0) (u 0).1
    let b := ballPoint (B 0) (u 0).2
    have hfree := quotientDistBalls_le_prefix F a b y
    rw [ite_eq_left ⟨B 0, hB 0, ballPoint_mem _ (hF _ (hB 0)) _,
      ballPoint_mem _ (hF _ (hB 0)) _⟩, zero_add] at hfree
    exact (quotientDistBalls_le_link F x a y).trans
      (add_le_add le_rfl (hfree.trans (ih b _ _ (fun i => hB i.succ))))

private theorem quotientDistSet_lt_iff_chain (F : Set (Vec d × ℝ))
    (hF : ∀ B ∈ F, 0 ≤ B.2) (G : Vec d × ℝ) (hG : 0 ≤ G.2) (x : Vec d) (t : ℝ≥0∞) :
    quotientDistSet F (closedEBall G.1 G.2) x < t ↔
      ∃ (n : ℕ) (B : Fin n → Vec d × ℝ) (u : Fin n → Direction d × Direction d) (v : Direction d),
        (∀ i, B i ∈ F) ∧ ENNReal.ofReal (chainCost n x (ballPoint G v) B u) < t := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp h
    obtain ⟨hyG, hy⟩ := iInf_lt_iff.mp hy
    obtain ⟨v, rfl⟩ := exists_ballPoint G hG hyG
    obtain ⟨P, hP, hcost⟩ :
        ∃ P, IsPolygonPath x (ballPoint G v) P ∧ ENNReal.ofReal (paidLength F P) < t := by
      by_cases ht : t = ∞
      · refine ⟨[x, ballPoint G v], ⟨rfl, rfl⟩, ?_⟩
        rw [ht]
        exact ENNReal.ofReal_lt_top
      · have hlt := (ENNReal.ofReal_lt_iff_lt_toReal (quotientDistBalls_nonneg F _ _) ht).mp hy
        by_contra! hn
        have hb : t.toReal ≤ quotientDistBalls F x (ballPoint G v) :=
          le_quotientDistBalls F (fun P hP => not_lt.mp (fun hp => (hn P hP).not_gt
            ((ENNReal.ofReal_lt_iff_lt_toReal (paidLength_nonneg F P) ht).mpr hp)))
        exact hlt.not_ge hb
    obtain ⟨n, B, u, hB, hc⟩ := exists_chainCost_le_paidLength F hF hP
    exact ⟨n, B, u, v, hB, (ENNReal.ofReal_le_ofReal hc).trans_lt hcost⟩
  · rintro ⟨n, B, u, v, hB, hc⟩
    exact (iInf₂_le (ballPoint G v) (ballPoint_mem G hG v)).trans_lt
      ((ENNReal.ofReal_le_ofReal (quotientDistBalls_le_chainCost F hF n _ _ B u hB)).trans_lt hc)

private theorem measurable_quotientDistSet_closedEBall {Ω : Type*} [MeasurableSpace Ω]
    {p : Ω → Vec d × Vec d × ℝ} (hp : Measurable p)
    {F : Ω → Set (Vec d × ℝ)} (hF : @Measurable Ω _ _ (configSigma _) F)
    (hFpos : ∀ ω B, B ∈ F ω → 0 ≤ B.2) (hGpos : ∀ ω, 0 ≤ (p ω).2.2) :
    Measurable (fun ω => quotientDistSet (F ω) (closedEBall (p ω).2.1 (p ω).2.2) (p ω).1) := by
  apply measurable_of_Iio
  intro t
  let O (n : ℕ) : Set ((Vec d × Vec d × ℝ) × (Fin n → Vec d × ℝ)) :=
    {q | ∃ (u : Fin n → Direction d × Direction d) (v : Direction d),
      ENNReal.ofReal (chainCost n q.1.1 (ballPoint q.1.2 v) q.2 u) < t}
  have hO (n : ℕ) : IsOpen (O n) := by
    have hUnion : O n = ⋃ u : Fin n → Direction d × Direction d, ⋃ v : Direction d,
        {q : (Vec d × Vec d × ℝ) × (Fin n → Vec d × ℝ) |
          ENNReal.ofReal (chainCost n q.1.1 (ballPoint q.1.2 v) q.2 u) < t} := by
      ext q
      simp only [O, mem_iUnion, Set.mem_ofPred_eq]
    rw [hUnion]
    refine isOpen_iUnion fun u => isOpen_iUnion fun v => isOpen_lt ?_ continuous_const
    apply ENNReal.continuous_ofReal.comp
    exact continuous_chainCost n u continuous_fst.fst ((continuous_ballPoint v).comp
      continuous_fst.snd) (fun i => (continuous_apply i).comp continuous_snd)
  have he : (fun ω => quotientDistSet (F ω) (closedEBall (p ω).2.1 (p ω).2.2) (p ω).1) ⁻¹'
        Iio t =
      ⋃ n : ℕ, {ω | ∃ B : Fin n → Vec d × ℝ, (∀ i, B i ∈ F ω) ∧ (p ω, B) ∈ O n} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, mem_iUnion, Set.mem_ofPred_eq]
    rw [quotientDistSet_lt_iff_chain _ (hFpos ω) (p ω).2 (hGpos ω)]
    constructor
    · rintro ⟨n, B, u, v, hB, hc⟩
      exact ⟨n, B, hB, u, v, hc⟩
    · rintro ⟨n, B, hB, u, v, hc⟩
      exact ⟨n, B, u, v, hB, hc⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_exists_configuration_tuple hp hF n (hO n)

/-- **`l.quotient`(c)**, Borel measurability (Section 7), for closed balls `G` of radius `≥ 0`. -/
theorem quotientDist_truncation_measurable (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (A σ' : ℝ), 1 ≤ A →
      A ≤ 2 * cRad d * cAttach d → 0 < σ' →
      @Measurable {q // IsQuotientData S n A σ' q} ℝ≥0∞
        (MeasurableSpace.comap (fun q => (q.1.1, q.1.2.1, q.1.2.2.1)) inferInstance ⊔
          MeasurableSpace.comap (fun q => q.1.2.2.2) (configSigma (PDE.Vec d × ℝ)))
        inferInstance
        (fun q => min (quotientDistSet q.1.2.2.2 (closedEBall q.1.2.1 q.1.2.2.1) q.1.1)
          (ENNReal.ofReal σ')) := by
  apply forHierarchyScales_of_threshold (d : ℝ)
  intro K hSep α hα hαd
  have _ := hd
  refine ⟨0, ?_⟩
  intro S _ n A s _ _ _
  let Ω := {q // IsQuotientData S n A s q}
  let p : Ω → Vec d × Vec d × ℝ := fun q => (q.val.1, q.val.2.1, q.val.2.2.1)
  let F : Ω → Set (Vec d × ℝ) := fun q => q.val.2.2.2
  let m : MeasurableSpace Ω :=
    MeasurableSpace.comap p inferInstance ⊔ MeasurableSpace.comap F (configSigma _)
  have hp : @Measurable Ω _ m _ p := Measurable.of_comap_le le_sup_left
  have hF : @Measurable Ω _ m (configSigma _) F := Measurable.of_comap_le le_sup_right
  have hpos (q : Ω) (B : Vec d × ℝ) (hB : B ∈ F q) : 0 ≤ B.2 := by
    obtain ⟨H, L, hH, hL, hq⟩ := q.property.2.1
    change B ∈ q.val.2.2.2 at hB
    rw [hq] at hB
    obtain ⟨c, hc, rfl⟩ := hB
    exact ((hH.1.1 _ (hL.2 _ hc).1).1.trans_le (hL.2 _ hc).2.1).le
  exact (measurable_quotientDistSet_closedEBall hp hF hpos (fun q => q.property.1)).min
    measurable_const

end IsotropicDrift.Construction

end

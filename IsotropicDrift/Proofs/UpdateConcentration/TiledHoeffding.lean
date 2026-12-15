/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateConcentration.ColoredHoeffding
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cube tiling of `ℝ^d` and its `3^d` color classes

Step (iv) of Section 11: tile `ℝ^d` by cubes of side `D`, color the tiles by their lattice
index modulo three; the regions `Q' + 0.4 D □₀` of one color are `1.6 D` apart, so by (A3) the
tile sums of quantities of range `0.4 D` are independent in each color class.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- The index of the half-open tile `o + D (Q + [-1/2, 1/2)^d)` containing `x`. -/
@[expose] noncomputable def tileIndex (o : PDE.Vec d) (D : ℝ) (x : PDE.Vec d) : Fin d → ℤ :=
  fun i => ⌊(x i - o i) / D + 1 / 2⌋

/-- The center `o + D Q` of the tile `Q`. -/
@[expose] noncomputable def tileCenter (o : PDE.Vec d) (D : ℝ) (Q : Fin d → ℤ) : PDE.Vec d :=
  o + D • latticePoint Q

/-- The color of a tile: its lattice index modulo three. -/
@[expose] def tileColor (Q : Fin d → ℤ) : Fin d → Fin 3 :=
  fun i => ((Q i : ℤ) : ZMod 3)

/-- A point lies in the closed tile of its index. -/
theorem abs_sub_tileCenter_le {D : ℝ} (hD : 0 < D) (o x : PDE.Vec d) (i : Fin d) :
    |x i - tileCenter o D (tileIndex o D x) i| ≤ D / 2 := by
  have h₁ := Int.floor_le ((x i - o i) / D + 1 / 2)
  have h₂ := Int.lt_floor_add_one ((x i - o i) / D + 1 / 2)
  have he : x i - tileCenter o D (tileIndex o D x) i =
      D * ((x i - o i) / D - (⌊(x i - o i) / D + 1 / 2⌋ : ℝ)) := by
    simp only [tileCenter, tileIndex, latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hD.ne']
    ring
  rw [he, abs_mul, abs_of_pos hD, show D / 2 = D * (1 / 2) by ring]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hD.le
  · linarith only [h₁]
  · linarith only [h₂]

/-- The window `x + 0.4 D □₀` of a point lies in the window `Q' + 0.4 D □₀` of its tile. -/
theorem cube_subset_tileWindow {D : ℝ} (hD : 0 < D) (o x : PDE.Vec d) :
    cube x (0.4 * D) ⊆ cube (tileCenter o D (tileIndex o D x)) (1.4 * D) := by
  intro y hy i hi
  have h := hy i hi
  have hx := abs_le.mp (abs_sub_tileCenter_le hD o x i)
  exact ⟨by linarith only [h.1, hx.1], by linarith only [h.2, hx.2]⟩

/-- The windows of two distinct tiles of one color are `1.6 D` apart in the sup distance
(Section 11). -/
theorem tileWindows_separated {D : ℝ} (hD : 0 ≤ D) (o : PDE.Vec d) {Q Q' : Fin d → ℤ}
    (hne : Q ≠ Q') (hcol : tileColor Q = tileColor Q') {y y' : PDE.Vec d}
    (hy : y ∈ cube (tileCenter o D Q) (1.4 * D))
    (hy' : y' ∈ cube (tileCenter o D Q') (1.4 * D)) :
    1.6 * D ≤ dist y y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hmod : Q i % 3 = Q' i % 3 :=
    (ZMod.intCast_eq_intCast_iff' (Q i) (Q' i) 3).mp (congrFun hcol i)
  have h : Q i + 3 ≤ Q' i ∨ Q' i + 3 ≤ Q i := by omega
  have h₁ := hy i (Set.mem_univ i)
  have h₂ := hy' i (Set.mem_univ i)
  simp only [tileCenter, latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Set.mem_Ioo] at h₁ h₂
  refine le_trans ?_ (dist_le_pi_dist y y' i)
  rw [Real.dist_eq]
  rcases h with h | h
  · have hh : (Q i : ℝ) + 3 ≤ Q' i := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hh hD
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hm, h₁.2, h₂.1]
  · have hh : (Q' i : ℝ) + 3 ≤ Q i := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hh hD
    refine le_trans ?_ (le_abs_self _)
    linarith only [hm, h₁.1, h₂.2]

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}

/-- Variables measurable on the windows of distinct tiles of one color are independent
(Section 11, Assumption (A3)). -/
theorem iIndepFun_tile_class (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ) {D : ℝ}
    (hm : (3 : ℝ) ^ m < 1.6 * D) (o : PDE.Vec d) (c : Fin d → Fin 3)
    (S : Finset (Fin d → ℤ)) (hS : ∀ Q ∈ S, tileColor Q = c)
    (X : (Fin d → ℤ) → Ω → ℝ)
    (hX : ∀ Q ∈ S,
      Measurable[fieldSigma a bs m (cube (tileCenter o D Q) (1.4 * D))] (X Q)) :
    iIndepFun (fun Q : S => X Q) P := by
  have hD : 0 ≤ D := by
    have h : (0 : ℝ) < 3 ^ m := by positivity
    linarith only [h, hm]
  refine Foundations.iIndepFun_fieldSigma hscale m hm
    (fun Q : S => cube (tileCenter o D Q) (1.4 * D))
    (fun _ => Foundations.PoincareForms.isOpen_cube _ _) ?_ (fun Q => hX Q Q.2)
  intro Q Q' hne y hy y' hy'
  exact tileWindows_separated hD o (fun h => hne (Subtype.ext h))
    ((hS _ Q.2).trans (hS _ Q'.2).symm) hy hy'

/-- **Concentration for quantities of finite range** (Section 11, `e.upd.hoeff`): the cell
vectors `Y k` depend on the environment `ω_m` in `x k + 0.4 D □₀` only, `3^m < 1.6 D`, and have
the law of their negatives; the tile sums are bounded by `A Q * B`. -/
theorem tiled_hoeffding (hscale : ScaleDecomposition P lam η α a bs) (m : ℕ) {D : ℝ}
    (hm : (3 : ℝ) ^ m < 1.6 * D) (o : PDE.Vec d) (cells : Finset κ) (x : κ → PDE.Vec d)
    (w : κ → PDE.Vec d) (Y : κ → Ω → PDE.Vec d) (A : (Fin d → ℤ) → ℝ) (B : ℝ)
    (hY : ∀ k ∈ cells, Measurable[fieldSigma a bs m (cube (x k) (0.4 * D))] (Y k))
    (hint : ∀ k ∈ cells, Integrable (Y k) P)
    (hsymm : ∀ k ∈ cells, IdentDistrib (Y k) (fun ω => -Y k ω) P P)
    (hb : ∀ Q ∈ cells.image (fun k => tileIndex o D (x k)), ∀ᵐ ω ∂P,
      |tileSum cells (fun k => tileIndex o D (x k)) w Y Q ω| ≤ A Q * B)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < |∑ k ∈ cells, PDE.vecDot (w k) (Y k ω)|} ≤
      ENNReal.ofReal (2 * 3 ^ d * Real.exp
        (-(hoeffdingConst d * u ^ 2) /
          (B ^ 2 * ∑ Q ∈ cells.image (fun k => tileIndex o D (x k)), A Q ^ 2))) := by
  have hD : 0 < D := by
    have h : (0 : ℝ) < 3 ^ m := by positivity
    linarith only [h, hm]
  refine colored_hoeffding_of_symm cells (fun k => tileIndex o D (x k)) tileColor w Y A B
    hint hsymm (fun c => ?_) hb hu
  refine iIndepFun_tile_class hscale m hm o c _ (fun Q hQ => (mem_filter.mp hQ).2) _
    (fun Q _ => ?_)
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  obtain ⟨hk, hkQ⟩ := mem_filter.mp hk
  have hsub : cube (x k) (0.4 * D) ⊆ cube (tileCenter o D Q) (1.4 * D) :=
    hkQ ▸ cube_subset_tileWindow hD o (x k)
  exact (measurable_vecDot_left (w k)).comp
    ((hY k hk).mono (Foundations.fieldSigma_mono_set a bs m hsub) le_rfl)

omit [MeasurableSpace Ω] in
/-- The tiles of cells within sup distance `R` of a point number at most `(2R/D + 2)^d`
(Section 11, "the weights live on `C (S/D)^d` tiles"). -/
theorem card_image_tileIndex_le {D R : ℝ} (hD : 0 < D) (hR : 0 ≤ R) (o c : PDE.Vec d)
    (cells : Finset κ) (x : κ → PDE.Vec d) (hx : ∀ k ∈ cells, ∀ i, |x k i - c i| ≤ R) :
    ((cells.image (fun k => tileIndex o D (x k))).card : ℝ) ≤ (2 * R / D + 2) ^ d := by
  classical
  let lo : Fin d → ℤ := fun i => ⌊(c i - R - o i) / D + 1 / 2⌋
  let hi : Fin d → ℤ := fun i => ⌊(c i + R - o i) / D + 1 / 2⌋
  have hsub : cells.image (fun k => tileIndex o D (x k)) ⊆
      Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)) := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hQ
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩
    all_goals
      have h := abs_le.mp (hx k hk i)
      refine Int.floor_mono (add_le_add (div_le_div_of_nonneg_right ?_ hD.le) le_rfl)
      linarith only [h.1, h.2]
  have hcard (i : Fin d) : ((Finset.Icc (lo i) (hi i)).card : ℝ) ≤ 2 * R / D + 2 := by
    have hle : lo i ≤ hi i + 1 := by
      have : lo i ≤ hi i := Int.floor_mono
        (add_le_add (div_le_div_of_nonneg_right (by linarith only [hR]) hD.le) le_rfl)
      omega
    have h : (((Finset.Icc (lo i) (hi i)).card : ℤ) : ℝ) = (hi i : ℝ) + 1 - lo i := by
      rw [Int.card_Icc_of_le _ _ hle]
      push_cast
      ring
    have h₁ : (hi i : ℝ) ≤ (c i + R - o i) / D + 1 / 2 := Int.floor_le _
    have h₂ : (c i - R - o i) / D + 1 / 2 < (lo i : ℝ) + 1 := Int.lt_floor_add_one _
    have h₃ : (c i + R - o i) / D - (c i - R - o i) / D = 2 * R / D := by ring
    rw [Int.cast_natCast] at h
    rw [h]
    linarith only [h₁, h₂, h₃]
  have h := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hcard i).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

end IsotropicDrift.UpdateConcentration

end

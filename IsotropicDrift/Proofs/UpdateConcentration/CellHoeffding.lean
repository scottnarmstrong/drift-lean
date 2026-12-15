/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.KitBumps
public import IsotropicDrift.Proofs.UpdateConcentration.TiledHoeffding
public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateConcentration.CellMass

/-!
# The mass bound and the concentration estimate for the cell masses (Section 11)

`cell_mass_sum` is `e.upd.mass` for vectors `Y_W` satisfying `IsCellMass`, and
`cell_hoeffding` is `e.upd.hoeff` for them. The energy bound `e.upd.energy` (Section 11), the
symmetry (i) and the range statement (iii) are hypotheses.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

open IsotropicDrift.Construction

variable {d : ℕ}

/-- **`e.upd.mass`** (Section 11) for the cell masses: the cells in `cells` have centers in the
closed cube of side `ℓ` about `c`, and `Y k` is the cell mass of the cell `k`. The hypothesis
before `Y` is the energy bound `e.upd.energy` on the clean cells. -/
theorem cell_mass_sum (hd : 0 < d) {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π)
    {CE : ℝ} (hCE : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (kit : Kit d), kit.partition = π →
      ∀ (n ν : ℕ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)
        (f : PDE.Vec d → PDE.Vec d),
        (∀ᵐ x, x ∉ Vext p st.labels → f x = 0) →
        2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν →
      ∀ (z : Fin d → ℤ) (cells : Finset (Fin d → ℤ)) (c : PDE.Vec d) (ℓ : ℝ), 0 ≤ ℓ →
        (∀ k ∈ cells, ∀ i, |cellCenter p n z k i - c i| ≤ ℓ / 2) →
        (∀ k ∈ cells,
          Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
          ∀ (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
            IsCellSolution p kit n st ω (cellCenter p n z k) j u Du →
            eLpNorm (fun x => PDE.vecEuclideanNorm
                (vecIndicator (Vext p st.labels) Du x)) 2
              (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
            ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ Y : (Fin d → ℤ) → PDE.Vec d,
        (∀ k ∈ cells, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k)) →
        ∑ k ∈ cells, ∑ j, |Y k j| ≤
          C * (ℓ + substepScale p n ν) ^ d * substepD p n ν / substepScale p n ν := by
  classical
  obtain ⟨C, hC, H⟩ := cell_mass_sum_integral hd hπ hCE
  refine ⟨C, hC, ?_⟩
  intro p kit hkit n ν Pm st ω f hfV hscale z cells c ℓ hℓ hc henergy Y hY
  let test := fun k : Fin d → ℤ =>
    Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm ∧
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ)
          (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν)
  let G := cells.filter test
  have hoff : ∑ k ∈ G, ∑ j, |Y k j| = ∑ k ∈ cells, ∑ j, |Y k j| := by
    refine sum_filter_of_ne fun k hk h => ?_
    by_contra hk'
    have h0 : Y k = 0 := (hY k hk).1 hk'
    exact h (by simp only [h0, Pi.zero_apply, abs_zero, sum_const_zero])
  have hex : ∀ (k : Fin d → ℤ) (j : Fin d),
      ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d), k ∈ G →
        IsCellSolution p kit n st ω (cellCenter p n z k) j u Du ∧
        Y k j = ∫ x, kit.partition
            ((p.rShifted (n + 1))⁻¹ • (x - cellCenter p n z k)) *
          PDE.vecDot (Du x) (f x) := by
    intro k j
    by_cases hk : k ∈ G
    · obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
      obtain ⟨u, Du, h⟩ := (hY k hk₁).2 hk₂ j
      exact ⟨u, Du, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose u Du huD using hex
  have h := H p kit hkit n ν st ω f hfV hscale z G c ℓ hℓ
    (fun k hk => hc k (mem_filter.mp hk).1)
    (fun k hk => (mem_filter.mp hk).2.2) u Du (fun k hk j => (huD k j hk).1)
    (fun k hk j => henergy k (mem_filter.mp hk).1 (mem_filter.mp hk).2.1 j _ _
      (huD k j hk).1)
  rw [← hoff]
  refine le_trans (sum_le_sum fun k hk => sum_le_sum fun j _ => ?_) h
  rw [(huD k j hk).2]
  exact abs_integral_le_integral_abs

/-- `|a · y| ≤ A Σ_j |y_j|` when `‖a‖ ≤ A`. -/
private theorem abs_vecDot_le_mul_sum {A : ℝ} {a y : PDE.Vec d} (ha : ‖a‖ ≤ A) :
    |PDE.vecDot a y| ≤ A * ∑ j, |y j| := by
  unfold PDE.vecDot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm a j)).trans ha) (abs_nonneg _)

/-- **`e.upd.hoeff`** (Section 11) for the cell masses. `ω ↦ Y ω k` are the cell masses of the
random data; `D ≥ s_ν` with `3^{m_n} < 1.6 D` is the range side; `A Q` bounds the weights of
the cells of the tile `Q`. Hypotheses taken from other steps: the energy bound
`e.upd.energy`, (iii) range and (i) symmetry. The constant `c` depends only on `d`, the
partition profile and the energy constant. -/
theorem cell_hoeffding (hd : 0 < d) {π : PDE.Vec d → ℝ} (hπ : PartitionSpec π)
    {CE : ℝ} (hCE : 0 ≤ CE) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ConstructionParams d) (kit : Kit d), kit.partition = π →
      ∀ (n ν : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
        (lam η α : ℝ), ScaleDecomposition P lam η α a bs →
      ∀ (Pm : Ω → Set (PDE.Vec d)) (st : Ω → State d) (env : Ω → Realization d)
        (f : Ω → PDE.Vec d → PDE.Vec d),
        (∀ ω, ∀ᵐ x, x ∉ Vext p (st ω).labels → f ω x = 0) →
        2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν →
      ∀ D : ℝ, substepScale p n ν ≤ D → (3 : ℝ) ^ p.S.m n < 1.6 * D →
      ∀ (z : Fin d → ℤ) (cells : Finset (Fin d → ℤ)),
        (∀ ω, ∀ k ∈ cells,
          Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Pm ω) →
          ∀ (j : Fin d) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
            IsCellSolution p kit n (st ω) (env ω) (cellCenter p n z k) j u Du →
            eLpNorm (fun x => PDE.vecEuclideanNorm
                (vecIndicator (Vext p (st ω).labels) Du x)) 2
              (volume.restrict (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) ≤
            ENNReal.ofReal (CE * Real.sqrt (p.rShifted (n + 1) ^ d))) →
      ∀ Y : Ω → (Fin d → ℤ) → PDE.Vec d,
        (∀ ω, ∀ k ∈ cells, IsCellMass p kit n ν (Pm ω) (st ω) (env ω) (f ω)
          (cellCenter p n z k) (Y ω k)) →
        (∀ k ∈ cells, Measurable[fieldSigma a bs (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * D))] (fun ω => Y ω k)) →
        (∀ k ∈ cells, IdentDistrib (fun ω => Y ω k) (fun ω => -Y ω k) P P) →
      ∀ (o : PDE.Vec d) (w : (Fin d → ℤ) → PDE.Vec d) (A : (Fin d → ℤ) → ℝ),
        (∀ k ∈ cells, ‖w k‖ ≤ A (tileIndex o D (cellCenter p n z k))) →
      ∀ t : ℝ, 0 ≤ t →
        P {ω | t < |∑ k ∈ cells, PDE.vecDot (w k) (Y ω k)|} ≤
          ENNReal.ofReal (2 * 3 ^ d * Real.exp (-(c * t ^ 2) /
            ((D ^ d * substepD p n ν / substepScale p n ν) ^ 2 *
              ∑ Q ∈ cells.image (fun k => tileIndex o D (cellCenter p n z k)),
                A Q ^ 2))) := by
  classical
  obtain ⟨C, hC, H⟩ := cell_mass_sum hd hπ hCE
  let C' : ℝ := C * 2 ^ d + 1
  have hC' : 0 < C' := by positivity
  refine ⟨hoeffdingConst d / C' ^ 2, div_pos (hoeffdingConst_pos d) (pow_pos hC' 2), ?_⟩
  intro p kit hkit n ν Ω _ P _ a bs lam η α hA3 Pm st env f hfV hscale D hsD hgap z cells
    henergy Y hY hrange hsymm o w A hw t ht
  let s := substepScale p n ν
  let x := fun k => cellCenter p n z k
  let V := D ^ d * substepD p n ν / s
  have hs : 0 < s := substepScale_pos p n ν
  have hD : 0 < D := hs.trans_le hsD
  have hdν := substepD_pos p n ν
  have hV : 0 < V := div_pos (mul_pos (pow_pos hD d) hdν) hs
  have hmass (ω : Ω) (S : Finset (Fin d → ℤ)) (hS : S ⊆ cells) (c : PDE.Vec d) (ℓ : ℝ)
      (hℓ : 0 ≤ ℓ) (hc : ∀ k ∈ S, ∀ i, |x k i - c i| ≤ ℓ / 2) :
      ∑ k ∈ S, ∑ j, |Y ω k j| ≤ C * (ℓ + s) ^ d * substepD p n ν / s :=
    H p kit hkit n ν (Pm ω) (st ω) (env ω) (f ω) (hfV ω) hscale z S c ℓ hℓ hc
      (fun k hk => henergy ω k (hS hk)) (Y ω) (fun k hk => hY ω k (hS hk))
  have hint : ∀ k ∈ cells, Integrable (fun ω => Y ω k) P := by
    intro k hk
    refine Integrable.of_bound (hsymm k hk).aemeasurable_fst.aestronglyMeasurable
      (C * (0 + s) ^ d * substepD p n ν / s) (ae_of_all _ fun ω => ?_)
    have h := hmass ω {k} (singleton_subset_iff.mpr hk) (x k) 0 le_rfl (fun l hl i => by
      rw [mem_singleton.mp hl, sub_self, abs_zero, zero_div])
    rw [sum_singleton] at h
    refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j => ?_
    · exact (sum_nonneg fun _ _ => abs_nonneg _).trans h
    · rw [Real.norm_eq_abs]
      exact (single_le_sum (f := fun j => |Y ω k j|) (fun _ _ => abs_nonneg _)
        (mem_univ j)).trans h
  have hbound : ∀ Q ∈ cells.image (fun k => tileIndex o D (x k)), ∀ᵐ ω ∂P,
      |tileSum cells (fun k => tileIndex o D (x k)) w (fun k ω => Y ω k) Q ω| ≤
        A Q * (C' * V) := by
    intro Q hQ
    refine ae_of_all _ fun ω => ?_
    obtain ⟨k₀, hk₀, hQ₀⟩ := mem_image.mp hQ
    have hA : 0 ≤ A Q := hQ₀ ▸ (norm_nonneg _).trans (hw k₀ hk₀)
    let S := cells.filter (fun k => tileIndex o D (x k) = Q)
    have hS : ∑ k ∈ S, ∑ j, |Y ω k j| ≤ C' * V := by
      refine (hmass ω S (filter_subset _ _) (tileCenter o D Q) D hD.le
        (fun k hk i => ?_)).trans ?_
      · have h := abs_sub_tileCenter_le hD o (x k) i
        rwa [(mem_filter.mp hk).2] at h
      · have h₂ : (D + s) ^ d ≤ 2 ^ d * D ^ d := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (add_nonneg hD.le hs.le)
            (by linarith only [hsD]) d
        calc C * (D + s) ^ d * substepD p n ν / s
            ≤ C * (2 ^ d * D ^ d) * substepD p n ν / s :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h₂ hC) hdν.le) hs.le
          _ = (C * 2 ^ d) * V := by
              dsimp only [V]
              ring
          _ ≤ C' * V := mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right zero_le_one) hV.le
    unfold tileSum
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun k => A Q * ∑ j, |Y ω k j|) fun k hk => ?_).trans ?_
    · obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
      exact abs_vecDot_le_mul_sum (hk₂ ▸ hw k hk₁)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hS hA
  have h := tiled_hoeffding (P := P) hA3 (p.S.m n) hgap o cells x w (fun k ω => Y ω k) A
    (C' * V) hrange hint hsymm hbound ht
  refine h.trans_eq ?_
  have he : -(hoeffdingConst d * t ^ 2) /
        ((C' * V) ^ 2 * ∑ Q ∈ cells.image (fun k => tileIndex o D (x k)), A Q ^ 2) =
      -(hoeffdingConst d / C' ^ 2 * t ^ 2) /
        (V ^ 2 * ∑ Q ∈ cells.image (fun k => tileIndex o D (x k)), A Q ^ 2) := by
    rw [mul_pow, mul_assoc,
      show hoeffdingConst d / C' ^ 2 * t ^ 2 = hoeffdingConst d * t ^ 2 / C' ^ 2 by ring,
      ← neg_div, div_div]
  rw [he]

end IsotropicDrift.UpdateConcentration

end

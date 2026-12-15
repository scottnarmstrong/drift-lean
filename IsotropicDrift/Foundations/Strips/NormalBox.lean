/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.CoordinatePeel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fubini through a coordinate face of a box

The face-normal integrals in p.local.affine#value-duality (Section 18 of an earlier version)
use the original tangential box and the shortened normal interval.
-/

public section

namespace IsotropicDrift.Foundations.Strips

open Set MeasureTheory PDE

variable {n : ℕ}

/-- The open axis box with normal interval (a,b) in coordinate i
and the specified open tangential intervals. -/
@[expose] def normalBox (i : Fin (n + 1)) (lo hi : Vec n) (a b : ℝ) : Set (Vec (n + 1)) :=
  {x | x i ∈ Ioo a b ∧ ∀ j : Fin n, x (i.succAbove j) ∈ Ioo (lo j) (hi j)}

/-- Shrinking the normal interval shrinks the box. -/
theorem normalBox_mono {i : Fin (n + 1)} {lo hi : Vec n} {a b c e : ℝ}
    (hac : a ≤ c) (heb : e ≤ b) : normalBox i lo hi c e ⊆ normalBox i lo hi a b :=
  fun _ h => ⟨Ioo_subset_Ioo hac heb h.1, h.2⟩

/-- The measure on the box, with the chosen normal coordinate peeled. -/
theorem setIntegral_normalBox_peel (i : Fin (n + 1)) (lo hi : Vec n) (a b : ℝ)
    {g : Vec (n + 1) → ℝ} (hg : IntegrableOn g (normalBox i lo hi a b)) :
    ∫ x in normalBox i lo hi a b, g x =
      ∫ z in (univ : Set (Fin n)).pi (fun j => Ioo (lo j) (hi j)),
        ∫ t in Ioo a b, g (i.insertNth t z) := by
  -- This is coordinate peeling with unequal intervals, following
  -- PDE.setIntegral_cube_peel for the closed unit cube.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let T := (univ : Set (Fin n)).pi (fun j => Ioo (lo j) (hi j))
  have hmp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Vec n))) (volume : Measure (Vec (n + 1))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hset : e.symm ⁻¹' normalBox i lo hi a b = Ioo a b ×ˢ T := by
    ext ⟨t, z⟩
    simp [normalBox, T, e, mem_pi]
  have hint : Integrable (fun p => g (e.symm p))
      ((volume.restrict (Ioo a b)).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← hset]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hg
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding g, hset,
    ← Measure.prod_restrict, integral_prod_symm _ hint]
  rfl

/-- Square-integrability of the pullback in the restricted product
measure. It gives integrable outer sections when using Fubini. -/
theorem integrable_normalBox_pullback (i : Fin (n + 1)) (lo hi : Vec n) (a b : ℝ)
    {g : Vec (n + 1) → ℝ} (hg : IntegrableOn g (normalBox i lo hi a b)) :
    Integrable (fun p : ℝ × Vec n => g (i.insertNth p.1 p.2))
      ((volume.restrict (Ioo a b)).prod
        (volume.restrict ((univ : Set (Fin n)).pi (fun j => Ioo (lo j) (hi j))))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let T := (univ : Set (Fin n)).pi (fun j => Ioo (lo j) (hi j))
  have hmp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Vec n))) (volume : Measure (Vec (n + 1))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hset : e.symm ⁻¹' normalBox i lo hi a b = Ioo a b ×ˢ T := by
    ext ⟨t, z⟩
    simp [normalBox, T, e, mem_pi]
  change Integrable (fun p => g (e.symm p)) ((volume.restrict (Ioo a b)).prod (volume.restrict T))
  rw [Measure.prod_restrict, ← hset]
  exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hg

end IsotropicDrift.Foundations.Strips

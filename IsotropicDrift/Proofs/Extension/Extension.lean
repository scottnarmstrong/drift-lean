/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Extension.FixedDensity
import IsotropicDrift.Proofs.Extension.FixedDepth
import IsotropicDrift.Proofs.Extension.Scales
import IsotropicDrift.Proofs.Extension.Specification
import IsotropicDrift.Proofs.Extension.Topology
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Extension across a fixed obstacle

The normalized cutoff average realizes the extension field of the kit.
The clearing Poincaré inequality is the only external theorem used as a
hypothesis in the assembly of Proposition `p.extension`.
-/

public section

open MeasureTheory hiding extend
open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.ExtensionCore

variable {d : ℕ}

/-- **Proposition `p.extension`** (Section 8), conditional on the
statement of `p.clearing`(ii) (Section 8). -/
theorem p_extension_of_clearing_poincare (hd : 3 ≤ d)
    (hclearing :
      ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
        IsFixedObstacleBalls p n Bs → ∀ (x₀ : PDE.Vec d) (R : ℝ), 0 < R →
        ∀ u : PDE.W1pFunction (eBall x₀ (cZero d * R) \ obstacleSet Bs) (3 / 2),
          ⨅ c : ℝ, eLpNorm (fun x => u x - c) (3 / 2) (volume.restrict (eBall x₀ R \ obstacleSet Bs)) ≤
            ENNReal.ofReal (κ.C * R) *
              vecLpNorm (3 / 2) (eBall x₀ (cZero d * R) \ obstacleSet Bs) u.grad) :
    ∃ κ : KitConstants d, ∃ ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ,
      ∀ p, ExtSpec κ p ext := by
  obtain ⟨κ₀, hclear⟩ := hclearing
  obtain ⟨Mdepth, vDepth, hMdepth, hvDepth, hdepth⟩ := exists_fixed_obstacle_depth hd
  obtain ⟨θ, Mden, R, G, vDen, hθ, _, hR, hG, hvDen, hdensity⟩ := exists_fixed_obstacle_density hd
  obtain ⟨C, _, hExt⟩ := extend_spec_of_core_inputs hd hθ (zero_le_one.trans κ₀.one_le_C)
  let M := max Mdepth Mden
  let L : ℝ := 2 * cRad d * cAttach d
  let gLocal : ℝ := (1000000 * ((d : ℝ) + 1))⁻¹
  let gScale : ℝ := L * (3 : ℝ) ^ (-M)
  have hc : 0 < cRad d * cAttach d :=
    mul_pos (cRad_pos d) (zero_lt_one.trans_le (one_le_cAttach d))
  have hL : 0 < L := by
    change 0 < 2 * cRad d * cAttach d
    rw [mul_assoc]
    exact mul_pos (by norm_num) hc
  have hgLocal : 0 < gLocal := by dsimp [gLocal]; positivity
  have hgScale : 0 < gScale := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
  let κ : KitConstants d :=
    { κ₀ with
      C := max κ₀.C C
      one_le_C := κ₀.one_le_C.trans (le_max_left _ _)
      RStar := max κ₀.RStar (max 49 R)
      RStar_pos := κ₀.RStar_pos.trans_le (le_max_left _ _)
      gStar := min κ₀.gStar (min G (min gLocal gScale))
      gStar_pos := lt_min κ₀.gStar_pos (lt_min hG (lt_min hgLocal hgScale))
      vStar := min κ₀.vStar (min vDepth vDen)
      vStar_pos := lt_min κ₀.vStar_pos (lt_min hvDepth hvDen) }
  refine ⟨κ, extend, ?_⟩
  intro p
  have old_standing (hp : κ.Standing p) : κ₀.Standing p := by
    obtain ⟨hd', hc', hsep, hg', hsum, hv', hm'⟩ := hp
    exact ⟨hd', hc', (le_max_left _ _).trans hsep, hg'.trans (min_le_left _ _),
      hsum, hv'.trans (min_le_left _ _), hm'⟩
  have geometry (hp : κ.Standing p) :
      100 * (cRad d * cAttach d) ≤ p.K.rSep ∧
      (R + 1) * (cRad d * cAttach d) ≤ p.K.rSep ∧
      M ≤ p.K.tau p.α * p.S.mBase ∧
      0 < gHole p.S ∧ gHole p.S ≤ G ∧ 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 := by
    obtain ⟨_, _, hsep, hgap, _, _⟩ := hp
    have hR' : max 49 R ≤ p.K.rSep / L - 1 :=
      (le_max_right κ₀.RStar (max 49 R)).trans hsep
    have h50 : 50 ≤ p.K.rSep / L := by linarith only [(le_max_left 49 R).trans hR']
    have hR₁ : R + 1 ≤ p.K.rSep / L := by linarith only [(le_max_right 49 R).trans hR']
    have hSep100 : 100 * (cRad d * cAttach d) ≤ p.K.rSep := by
      calc
        _ = 50 * L := by dsimp [L]; ring
        _ ≤ _ := (le_div_iff₀ hL).mp h50
    have hSepR : (R + 1) * (cRad d * cAttach d) ≤ p.K.rSep := by
      have hR₀ : 0 ≤ R + 1 := by linarith only [hR]
      have hL' : cRad d * cAttach d ≤ L := by
        dsimp only [L]
        rw [mul_assoc]
        linarith only [hc]
      exact (mul_le_mul_of_nonneg_left hL' hR₀).trans ((le_div_iff₀ hL).mp hR₁)
    have hgap' := hgap.trans (min_le_right κ₀.gStar (min G (min gLocal gScale)))
    have hG' := hgap'.trans (min_le_left G (min gLocal gScale))
    have hg' := hgap'.trans (min_le_right G (min gLocal gScale))
    have hgScale' := hg'.trans (min_le_right gLocal gScale)
    have hgLocal' := hg'.trans (min_le_left gLocal gScale)
    have hPgap : 0 < gHole p.S := mul_pos hL (gammaStar_pos p.S)
    have hA : 0 < 1000000 * ((d : ℝ) + 1) := by positivity
    refine ⟨hSep100, hSepR, tau_mul_base_ge_of_extension_ratio p.S hgScale', hPgap, hG', ?_⟩
    exact (mul_le_mul_of_nonneg_left hgLocal' hA.le).trans_eq (mul_inv_cancel₀ hA.ne')
  have topology (hp : κ.Standing p) (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs) :=
    let ⟨hsep, _, hM, hg, _, hgs⟩ := geometry hp
    fixed_obstacle_locallyFinite hd hBs hsep ((hMdepth.trans (le_max_left _ _)).trans hM) hg hgs
  have depth (hp : κ.Standing p) (n : ℕ) (Bs : Set (Label d)) (hBs : IsFixedObstacleBalls p n Bs) :=
    let ⟨hsep, _, hM, hg, _, hgs⟩ := geometry hp
    hdepth hBs hsep ((le_max_left Mdepth Mden).trans hM) hg hgs hp.2.2.2.2.1
      (hp.2.2.2.2.2.1.trans ((min_le_right κ₀.vStar (min vDepth vDen)).trans
        (min_le_left vDepth vDen)))
  apply hExt κ (le_max_right κ₀.C C) p
  · intro hp n Bs hBs
    exact (depth hp n Bs hBs).1
  · intro hp n Bs hBs
    obtain ⟨hsep, hsepR, hM, hg, hgG, hgs⟩ := geometry hp
    exact hdensity hBs hsep hsepR ((le_max_right Mdepth Mden).trans hM) hg hgG hgs
      hp.2.2.2.2.1 (hp.2.2.2.2.2.1.trans ((min_le_right κ₀.vStar (min vDepth vDen)).trans
        (min_le_right vDepth vDen)))
  · intro hp n Bs hBs
    exact (depth hp n Bs hBs).2
  · intro hp
    exact hclear p (old_standing hp)
  · intro hp n Bs hBs x hx
    exact fixed_obstacle_mem_closure_ball (topology hp n Bs hBs).1 (interior_subset hx)
  · intro hp n Bs hBs
    obtain ⟨hloc, hpos⟩ := topology hp n Bs hBs
    exact fixed_obstacle_volume_frontier hloc hpos

end IsotropicDrift.Construction

end

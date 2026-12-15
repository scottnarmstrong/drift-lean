/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.ExtensionCore.Geometry
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Harnack.EquationScale
import IsotropicDrift.Proofs.Harnack.LocalPoincare
import IsotropicDrift.Proofs.Harnack.PoincareChain
import IsotropicDrift.Proofs.Harnack.PoincareCover
import IsotropicDrift.Proofs.Harnack.Sandwich
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.Scaling.Affine

/-!
# Exterior Poincaré inequality for Harnack

Chaining is carried out in the original coordinates and the result is
transported to the analytic core at unit scale (Section 9).
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal Pointwise

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.HarnackCore (isOpen_eBall eBall_mono_radius eBall_eq_euclideanBall)
open IsotropicDrift.Foundations.Scaling

variable {d : ℕ}

private theorem subball_of_dist {x y : Vec d} {R : ℝ} (h : vecEuclideanNorm (x - y) < R / 2) :
    eBall x (R / 2) ⊆ eBall y R := by
  intro z hz
  have hh : z - y = (z - x) + (x - y) := (sub_add_sub_cancel _ _ _).symm
  have hz' : vecEuclideanNorm (z - x) < R / 2 := hz
  change vecEuclideanNorm (z - y) < R
  rw [hh]
  exact (vecEuclideanNorm_add_le _ _).trans_lt (by linarith only [h, hz'])

private theorem scaled_ball_volume (x : Vec d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    volume (eBall x (r * s)) = ENNReal.ofReal (s ^ d) * volume (eBall (0 : Vec d) r) := by
  rw [volume_eBall_scale 0 x hr (mul_pos hr hs), mul_comm r s, mul_div_cancel_right₀ _ hr.ne']

private theorem preimage_smul_smul {s : ℝ} (hs : 0 < s) (A : Set (Vec d)) :
    s • ((fun x : Vec d => s • x) ⁻¹' A) = A := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  change s • (s⁻¹ • x) ∈ A ↔ _
  rw [smul_inv_smul₀ hs.ne']

private theorem jacobian_half_sq {s : ℝ} (hs : 0 < s) :
    ((ENNReal.ofReal (s ^ d)) ^ (1 / 2 : ℝ)).toReal *
      ((ENNReal.ofReal (s ^ d)) ^ (1 / 2 : ℝ)).toReal = s ^ d := by
  rw [← ENNReal.toReal_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.toReal_ofReal (by positivity)]

private theorem affineDomain_zero (s : ℝ) (A : Set (Vec d)) :
    affineDomain (0 : Vec d) s A = s • A := by
  ext x
  change x ∈ translateSet (0 : Vec d) (s • A) ↔ _
  rw [mem_translateSet_iff_sub_mem, sub_zero]

private theorem unit_poincare_of_physical {s CP : ℝ} (hs : 0 < s) {O V : Set (Vec d)}
    (hp : ∀ w : H1Function (eBall (0 : Vec d) (1.25 * s)), ∃ m : ℝ,
      (∫ x in eBall (0 : Vec d) s ∩ O, |w.toFun x - m|) ≤
        CP * s * (ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ)).toReal *
          (euclideanFieldELpNormOn (eBall (0 : Vec d) (1.25 * s) ∩ V) 2 w.grad).toReal) :
    ∀ v : H1Function (eBall (0 : Vec d) 1.25), ∃ m : ℝ,
      (∫ x in eBall (0 : Vec d) 1 ∩ (fun x : Vec d => s • x) ⁻¹' O, |v.toFun x - m|) ≤
        CP * (euclideanFieldELpNormOn
          (eBall (0 : Vec d) 1.25 ∩ (fun x : Vec d => s • x) ⁻¹' V) 2 v.grad).toReal := by
  intro v
  let G := eBall (0 : Vec d) 1.25
  let F := G ∩ (fun x : Vec d => s • x) ⁻¹' V
  let A := eBall (0 : Vec d) 1 ∩ (fun x : Vec d => s • x) ⁻¹' O
  let D := eBall (0 : Vec d) s ∩ O
  have hG : affineDomain (0 : Vec d) s G = eBall 0 (1.25 * s) := by
    rw [affineDomain_zero, smul_eBall_zero d hs]
  have hsmul (r : ℝ) (W : Set (Vec d)) :
      affineDomain (0 : Vec d) s (eBall 0 r ∩ (fun x : Vec d => s • x) ⁻¹' W) =
        eBall 0 (r * s) ∩ W := by
    rw [affineDomain_zero, smul_set_inter₀ hs.ne', smul_eBall_zero d hs, preimage_smul_smul hs]
  have hF : affineDomain (0 : Vec d) s F = eBall 0 (1.25 * s) ∩ V := hsmul 1.25 V
  have hA : affineDomain (0 : Vec d) s A = D := by simpa only [one_mul] using hsmul 1 O
  let w := castH1 hG (affineH1 v 0 hs)
  have hw (x : Vec d) : w.toFun x = s * v.toFun (s⁻¹ • (x - 0)) := by
    rw [castH1_toFun, affineH1_toFun]
  have hDw : w.grad = fun x => v.grad (s⁻¹ • (x - 0)) := by
    funext x
    rw [castH1_grad, affineH1_grad]
  obtain ⟨m, hm⟩ := hp w
  let m₁ := m / s
  refine ⟨m₁, ?_⟩
  have hval (x : Vec d) : |w.toFun x - m| =
      s * |v.toFun (s⁻¹ • (x - 0)) - m₁| := by
    rw [hw, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    congr 1
    rw [mul_sub]
    congr 1
    exact (mul_div_cancel₀ _ hs.ne').symm
  have hleft : (∫ x in D, |w.toFun x - m|) =
      s * s ^ d * (∫ x in A, |v.toFun x - m₁|) := by
    have hh := setIntegral_comp_affine (U := A) (0 : Vec d) hs
      (fun x => |v.toFun (s⁻¹ • (x - 0)) - m₁|)
    simp only [add_zero, sub_zero, inv_smul_smul₀ hs.ne', hA] at hh
    simp_rw [hval]
    rw [integral_const_mul, mul_assoc]
    congr 1
    simpa only [sub_zero] using ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hs.ne')).mp hh).symm
  have hright : euclideanFieldELpNormOn (eBall (0 : Vec d) (1.25 * s) ∩ V) 2 w.grad =
      ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ) * euclideanFieldELpNormOn F 2 v.grad := by
    rw [hDw]
    have hg := (v.gradMemL2.memLp_vecEuclideanNorm.mono_measure
      (Measure.restrict_mono_set _ (inter_subset_left : F ⊆ G))).aestronglyMeasurable
    have he := eLpNormOn_comp_affineInv (0 : Vec d) hs 2 hg
    rw [hF] at he
    change euclideanFieldELpNormOn (eBall (0 : Vec d) (1.25 * s) ∩ V) 2
        (fun x => v.grad (s⁻¹ • (x - 0))) =
      ENNReal.ofReal (s ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal *
        euclideanFieldELpNormOn F 2 v.grad at he
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using he
  change (∫ x in D, |w.toFun x - m|) ≤ _ at hm
  rw [hleft, hright, ENNReal.toReal_mul] at hm
  have hmul := jacobian_half_sq (d := d) hs
  have h₁ : CP * s * (ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ)).toReal *
      ((ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ)).toReal *
        (euclideanFieldELpNormOn F 2 v.grad).toReal) =
      (s * s ^ d) * (CP * (euclideanFieldELpNormOn F 2 v.grad).toReal) := by
    calc
      _ = CP * s * ((ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ)).toReal *
          (ENNReal.ofReal (s ^ d) ^ (1 / 2 : ℝ)).toReal) *
          (euclideanFieldELpNormOn F 2 v.grad).toReal := by ring
      _ = _ := by rw [hmul]; ring
  rw [h₁] at hm
  exact (mul_le_mul_iff_right₀ (show 0 < s * s ^ d by positivity)).mp hm

/-- Step 1(d) with a dimensional constant uniform over the scales.
The hypothesis is the clearing estimate from Proposition p.clearing(ii). -/
theorem harnack_unit_poincare (hd : 3 ≤ d) (κ : KitConstants d)
    (hclear : ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x₀ : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (eBall x₀ (cZero d * R) \ obstacleSet Bs) (3 / 2),
        ⨅ c : ℝ, eLpNorm (fun x => u x - c) (3 / 2) (volume.restrict (eBall x₀ R \ obstacleSet Bs)) ≤
          ENNReal.ofReal (κ.C * R) *
            vecLpNorm (3 / 2) (eBall x₀ (cZero d * R) \ obstacleSet Bs) u.grad) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ s : ℝ, 0 < s →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty →
        β.radius ≤ s / 10 ^ 3) →
      let E := eBall (0 : Vec d) 2 ∩ (fun x : Vec d => s • x) ⁻¹' (closure (ballUnion 2.10 H))ᶜ
      let V := (fun x : Vec d => s • x) ⁻¹' (closure (ballUnion 1.60 H))ᶜ
      ∀ v : H1Function (eBall (0 : Vec d) 1.25), ∃ m : ℝ,
        (∫ x in eBall (0 : Vec d) 1 ∩ E, |v.toFun x - m|) ≤
          CP * (euclideanFieldELpNormOn (eBall (0 : Vec d) 1.25 ∩ V) 2 v.grad).toReal := by
  let ℓ := 1 / (5 * cZero d)
  let N := (1 + 2 * (1 + ℓ / 2) / (ℓ / 4)) ^ d
  let M := volume (eBall (0 : Vec d) 1.25)
  let L := (ENNReal.ofReal (1 / 2) * volume (eBall (0 : Vec d) (ℓ / 2))).toReal
  let CP := N * (1 + M.toReal * (N * (2 / L))) * (2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal)
  have hC := zero_le_one.trans κ.one_le_C
  have hc : 1 ≤ cZero d := by
    linarith only [Foundations.ExtensionCore.four_thirds_le_cZero hd]
  have hℓ : 0 < ℓ := one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hc))
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hL : 0 < L := by
    have hf := volume_eBall_ne_top (0 : Vec d) (ℓ / 2)
    have hp := volume_eBall_pos (0 : Vec d) (show 0 < ℓ / 2 by positivity)
    dsimp only [L]
    exact ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) hp)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
  refine ⟨CP, by dsimp only [CP]; positivity, ?_⟩
  apply (((harnack_poincare_cover hd).and (harnack_obstacle_sandwich hd)).and
    (harnack_kit_standing hd κ)).mono
  intro K α S ⟨⟨hcover, hsand⟩, hstand⟩ n H hH s hs hsize
  let O := (closure (ballUnion 2.10 H))ᶜ
  let V := (closure (ballUnion 1.60 H))ᶜ
  have he : eBall (0 : Vec d) 1 ∩
      (eBall 0 2 ∩ (fun x : Vec d => s • x) ⁻¹' O) =
      eBall 0 1 ∩ (fun x : Vec d => s • x) ⁻¹' O :=
    by
      rw [← inter_assoc, inter_eq_left.mpr (eBall_mono_radius (0 : Vec d) (by norm_num : (1 : ℝ) ≤ 2))]
  dsimp only
  rw [he]
  apply unit_poincare_of_physical hs
  intro v
  let R := s * ℓ
  let G := eBall (0 : Vec d) (1.25 * s)
  let A := eBall (0 : Vec d) s ∩ O
  let Bs := harnackObstacleBalls H s
  let B (z : Vec d) := eBall z R \ obstacleSet Bs
  let T := ENNReal.ofReal (s ^ d)
  have hR : 0 < R := mul_pos hs hℓ
  have hG : volume G ≠ ∞ := volume_eBall_ne_top _ _
  have hGU : G ⊆ eBall 0 (2 * s) := eBall_mono_radius _ (by linarith only [hs])
  obtain ⟨t, hcard, hsub, hAB, hvol, hpaths⟩ := hcover n H hH s hs hsize
  -- Section 8 standing conditions are valid for every choice of extra constants.
  let X : ExtraConstants d := ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl⟩
  let p : ConstructionParams d := ⟨K, X, α, S, 0, 0⟩
  obtain ⟨hBs, hEO, hOV⟩ := hsand X 0 0 n H hH s
  have hBX (z : Vec d) (hz : z ∈ t) : eBall z R ⊆ G :=
    (eBall_mono_radius _ (le_mul_of_one_le_left hR.le hc)).trans (hsub z hz)
  have hB (z : Vec d) (hz : z ∈ t) : MeasurableSet (B z) ∧ B z ⊆ G :=
    ⟨MeasurableSet.diff (isOpen_eBall z hR).measurableSet isClosed_closure.measurableSet,
      sdiff_subset.trans (hBX z hz)⟩
  have hsand' {x : Vec d} (hx : x ∈ G) (hO : x ∈ O) : x ∉ obstacleSet Bs :=
    (hEO ⟨hGU hx, hO⟩).2
  have hAB' : A ⊆ ⋃ z ∈ t, B z := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hAB hx)
    exact mem_iUnion₂.mpr ⟨z, hz, hxz, hsand' (hBX z hz hxz) hx.2⟩
  have hM : volume G = T * M := scaled_ball_volume _ (by norm_num) hs
  have hTreal : T.toReal = s ^ d := ENNReal.toReal_ofReal (pow_nonneg hs.le _)
  have hL' : 0 < T.toReal * L := by rw [hTreal]; positivity
  have hOverlap (i : Vec d) (hi : i ∈ t) (j : Vec d) (_hj : j ∈ t)
      (hij : vecEuclideanNorm (i - j) < R / 2) :
      T.toReal * L ≤ volume.real (B i ∩ B j) := by
    have hsub' : eBall i (R / 2) \ closure (ballUnion 2.10 H) ⊆ B i ∩ B j := by
      intro x hx
      have hxi := eBall_mono_radius i (show R / 2 ≤ R by linarith only [hR]) hx.1
      have hxO := hsand' (hBX i hi hxi) hx.2
      exact ⟨⟨hxi, hxO⟩, subball_of_dist hij hx.1, hxO⟩
    have hh := (hvol i hi).trans (measure_mono hsub')
    rw [show R / 2 = (ℓ / 2) * s by dsimp only [R]; ring,
      scaled_ball_volume i (show 0 < ℓ / 2 by positivity) hs, mul_left_comm] at hh
    have hfin : volume (B i ∩ B j) ≠ ∞ :=
      ne_top_of_le_ne_top hG (measure_mono (inter_subset_left.trans (hB i hi).2))
    simpa only [L, T, measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hh
  let F := G \ obstacleSet Bs
  let grad := (euclideanFieldELpNormOn F 2 v.grad).toReal
  let D := 2 * κ.C * R * ((volume G) ^ (1 / 2 : ℝ)).toReal * grad
  have hD : 0 ≤ D := by dsimp only [D, grad]; positivity
  let : IsFiniteMeasure (volume.restrict G) := isFiniteMeasure_restrict.mpr hG
  have hv := v.memL2.integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  obtain ⟨m, hm⟩ := harnack_chain_first_moments (μ := volume) t
    (fun i j => vecEuclideanNorm (i - j) < R / 2)
    (fun i j h => (vecEuclideanNorm_sub_comm j i).symm ▸ h) hpaths B hG hB hAB'
    v.toFun hv hL' hD hOverlap (fun i hi =>
      harnack_local_poincare hd hC (hclear p (hstand X 0 0) n Bs hBs) hG hR (hsub i hi) v)
  refine ⟨m, hm.trans ?_⟩
  have hTpos : 0 < T.toReal := by rw [hTreal]; positivity
  have hcancel : volume.real G * ((t.card : ℝ) * (2 * D / (T.toReal * L))) =
      M.toReal * ((t.card : ℝ) * (2 / L)) * D := by
    rw [measureReal_def, hM, ENNReal.toReal_mul]
    field_simp [hTpos.ne', hL.ne']
  rw [hcancel, ← one_add_mul]
  have hcard' : (t.card : ℝ) ≤ N := hcard
  have hscale : D = (2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal) *
      (s * (T ^ (1 / 2 : ℝ)).toReal * grad) := by
    dsimp only [D, R]
    rw [hM, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]
    ring
  have hgrad : grad ≤ (euclideanFieldELpNormOn (G ∩ V) 2 v.grad).toReal := by
    have hFV : F ⊆ G ∩ V := fun x hx => ⟨hx.1, (hOV ⟨hGU hx.1, hx.2⟩).2⟩
    have hfin := (v.gradMemL2.memLp_vecEuclideanNorm.mono_measure
      (Measure.restrict_mono_set _ (inter_subset_left : G ∩ V ⊆ G))).eLpNorm_ne_top
    exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hFV))
  rw [hscale]
  dsimp only [CP]
  calc
    _ ≤ N * (1 + M.toReal * (N * (2 / L))) *
        ((2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal) * (s * (T ^ (1 / 2 : ℝ)).toReal *
          (euclideanFieldELpNormOn (G ∩ V) 2 v.grad).toReal)) := by
      have hfactor : 1 + M.toReal * ((t.card : ℝ) * (2 / L)) ≤
          1 + M.toReal * (N * (2 / L)) :=
        add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard' (show 0 ≤ 2 / L by positivity)) ENNReal.toReal_nonneg)
      have houter := mul_le_mul hcard' hfactor (by positivity) hN
      have hinner := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgrad (show 0 ≤ s * (T ^ (1 / 2 : ℝ)).toReal by positivity))
        (show 0 ≤ 2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal by positivity)
      rw [show (t.card : ℝ) * ((1 + M.toReal * ((t.card : ℝ) * (2 / L))) *
        ((2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal) * (s * (T ^ (1 / 2 : ℝ)).toReal * grad))) =
        ((t.card : ℝ) * (1 + M.toReal * ((t.card : ℝ) * (2 / L)))) *
        ((2 * κ.C * ℓ * (M ^ (1 / 2 : ℝ)).toReal) * (s * (T ^ (1 / 2 : ℝ)).toReal * grad)) by ring]
      exact mul_le_mul houter hinner (by positivity) (by positivity)
    _ = _ := by ring

end IsotropicDrift.Construction

end

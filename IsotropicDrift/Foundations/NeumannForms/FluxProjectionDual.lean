/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.FluxProjection
import PDEFoundation.Measure.HilbertVectorLpDuality
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Analysis.HilbertLpPairingNorm

/-!
# The flux projection below `L²`, by duality

Section 8 (`p.fill`, annulus operators): the weak Neumann projection is bounded on `L^q` for
`1 < q < 2` with the norm of the projection on the conjugate exponent `q' ≥ 2`. Given a bound for
`q'`, the weak Neumann problem for a test field `G ∈ L^{q'}` gives
`∫ ∇w · G = ∫ Y · ∇v`, so the functional `G ↦ ∫ ∇w · G` is bounded on `L^{q'}` by `C ‖Y‖_q`,
and the Riesz representation of `L^{q'}` identifies `∇w` with an element of `L^q`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.NeumannForms

open IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

/-- The native field of a Hilbert-valued function. -/
private noncomputable def toNative (G : Vec d → HilbertVec d) : Vec d → Vec d :=
  fun x => (G x).toVec

private theorem toHilbertVecField_toNative (G : Vec d → HilbertVec d) :
    toHilbertVecField (toNative G) = G := by
  funext x
  exact Vec.toHilbertVec_toVec _

private theorem gradMemLpOn_toNative {p : ℝ≥0∞} {G : Vec d → HilbertVec d}
    (hG : MemLp G p (volumeOn U)) : GradMemLpOn U p (toNative G) :=
  gradMemLpOn_iff_memLp_toHilbertVecField.mpr (by rwa [toHilbertVecField_toNative])

/-- Testing the problem of `w` with `v` and that of `v` with `w`. -/
private theorem integral_vecDot_swap {w v : H1Function U} {Y G : Vec d → Vec d}
    (hw : IsWeakSolution w 0 Y) (hv : IsWeakSolution v 0 G) :
    ∫ x in U, vecDot (w.grad x) (G x) = ∫ x in U, vecDot (Y x) (v.grad x) := by
  have h1 := hv.2.2 w
  have h2 := hw.2.2 v
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at h1 h2
  calc ∫ x in U, vecDot (w.grad x) (G x) = ∫ x in U, vecDot (G x) (w.grad x) := by
        simp_rw [vecDot_comm (w.grad _)]
    _ = ∫ x in U, vecDot (v.grad x) (w.grad x) := h1.symm
    _ = ∫ x in U, vecDot (w.grad x) (v.grad x) := by simp_rw [vecDot_comm (v.grad _)]
    _ = _ := h2

/-- Hölder's inequality for the dot product of two native fields. -/
private theorem abs_integral_vecDot_le {q : ℝ} (hq : 1 < q) {Y V : Vec d → Vec d}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / (q - 1)))]
    (hY : GradMemLpOn U (ENNReal.ofReal q) Y)
    (hV : GradMemLpOn U (ENNReal.ofReal (q / (q - 1))) V) :
    |∫ x in U, vecDot (Y x) (V x)| ≤ ‖hY.toHilbertVectorLp‖ * ‖hV.toHilbertVectorLp‖ := by
  let : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1))) :=
    (Real.HolderConjugate.conjExponent hq).ennrealOfReal
  have h1 := ContinuousLinearMap.le_opNorm
    ((innerSL ℝ).lpPairing (volumeOn U) (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1)))
      hY.toHilbertVectorLp) hV.toHilbertVectorLp
  rw [norm_hilbertLpPairing_eq hq, ContinuousLinearMap.lpPairing_eq_integral] at h1
  have h2 : ∫ x in U, vecDot (Y x) (V x) =
      ∫ x, ⟪hY.toHilbertVectorLp x, hV.toHilbertVectorLp x⟫ ∂(volumeOn U) := by
    refine integral_congr_ae ?_
    filter_upwards [hY.coeFn_toHilbertVectorLp, hV.coeFn_toHilbertVectorLp] with x hx hy
    rw [hx, hy]
    exact (inner_toHilbertVec_eq_vecDot (Y x) (V x)).symm
  rw [h2]
  rw [Real.norm_eq_abs] at h1
  exact h1

/-- The functional `G ↦ ∫ ∇w · G` on `L^{q'}`, bounded by `C ‖Y‖_q`: the key estimate. -/
private theorem abs_integral_inner_le {q C : ℝ} (hq : 1 < q) (hq2 : q ≤ 2)
    [IsFiniteMeasure (volumeOn U)]
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (q / (q - 1)))]
    (hex : ∀ G : Vec d → Vec d, GradMemLpOn U 2 G → ∃ v : H1Function U, IsWeakSolution v 0 G)
    (h : FluxBound U (q / (q - 1)) C) {w : H1Function U} {Y : Vec d → Vec d}
    (hw : IsWeakSolution w 0 Y) (hY : GradMemLpOn U (ENNReal.ofReal q) Y)
    (G : Lp (HilbertVec d) (ENNReal.ofReal (q / (q - 1))) (volumeOn U)) :
    |∫ x, ⟪toHilbertVecField w.grad x, G x⟫ ∂(volumeOn U)| ≤ C * ‖hY.toHilbertVectorLp‖ * ‖G‖ := by
  have hr2 : 2 ≤ q / (q - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hG2 : GradMemLpOn U 2 (toNative G) := by
    refine gradMemLpOn_toNative ?_
    refine (Lp.memLp G).mono_exponent ?_
    simpa using ENNReal.ofReal_le_ofReal hr2
  have hGr : GradMemLpOn U (ENNReal.ofReal (q / (q - 1))) (toNative G) :=
    gradMemLpOn_toNative (Lp.memLp G)
  obtain ⟨v, hv⟩ := hex _ hG2
  obtain ⟨hGv, hvb⟩ := h v hv hGr
  have hGnorm : hGr.toHilbertVectorLp = G := by
    refine Lp.ext ?_
    filter_upwards [hGr.coeFn_toHilbertVectorLp] with x hx
    rw [hx]; exact congrFun (toHilbertVecField_toNative G) x
  rw [hGnorm] at hvb
  have e1 : ∫ x, ⟪toHilbertVecField w.grad x, G x⟫ ∂(volumeOn U) =
      ∫ x in U, vecDot (w.grad x) (toNative G x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have := inner_toHilbertVec_eq_vecDot (w.grad x) (toNative G x)
    refine Eq.trans ?_ this
    simp only [toHilbertVecField_apply, toNative, Vec.toHilbertVec_toVec]
  rw [e1, integral_vecDot_swap hw hv]
  calc _ ≤ ‖hY.toHilbertVectorLp‖ * ‖hGv.toHilbertVectorLp‖ := abs_integral_vecDot_le hq hY hGv
    _ ≤ ‖hY.toHilbertVectorLp‖ * (C * ‖G‖) :=
        mul_le_mul_of_nonneg_left hvb (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)
    _ = _ := by ring

private theorem integrable_inner_of_two {a G : Vec d → HilbertVec d}
    [IsFiniteMeasure (volumeOn U)] (ha : MemLp a 2 (volumeOn U)) (hG : MemLp G 2 (volumeOn U)) :
    Integrable (fun x => ⟪a x, G x⟫) (volumeOn U) := by
  refine Integrable.mono' (ha.norm.integrable_mul hG.norm) ?_ ?_
  · exact ha.aestronglyMeasurable.inner hG.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simpa using norm_inner_le_norm (𝕜 := ℝ) (a x) (G x)

/-- Duality: a flux bound for `q' = q / (q - 1) ≥ 2` gives one for `q ∈ (1, 2]` with the same
constant, on any finite-measure domain on which the weak Neumann problem is solvable. -/
theorem FluxBound.of_dual (hU : volume U < ∞) {q C : ℝ} (hq : 1 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C)
    (hex : ∀ G : Vec d → Vec d, GradMemLpOn U 2 G → ∃ v : H1Function U, IsWeakSolution v 0 G)
    (h : FluxBound U (q / (q - 1)) C) : FluxBound U q C := by
  intro w Y hw hY
  have : IsFiniteMeasure (volumeOn U) := ⟨by simpa [volumeOn] using hU⟩
  have hr1 : 1 < q / (q - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hr2 : 2 ≤ q / (q - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (q / (q - 1))) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hr1.le⟩
  set M := C * ‖hY.toHilbertVectorLp‖ with hM
  have hM0 : 0 ≤ M := mul_nonneg hC (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)
  have ha : MemLp (toHilbertVecField w.grad) 2 (volumeOn U) :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mp w.gradMemL2
  have hG2 (G : Lp (HilbertVec d) (ENNReal.ofReal (q / (q - 1))) (volumeOn U)) :
      MemLp G 2 (volumeOn U) := by
    refine (Lp.memLp G).mono_exponent ?_
    simpa using ENNReal.ofReal_le_ofReal hr2
  have hint (G : Lp (HilbertVec d) (ENNReal.ofReal (q / (q - 1))) (volumeOn U)) :
      Integrable (fun x => ⟪toHilbertVecField w.grad x, G x⟫) (volumeOn U) :=
    integrable_inner_of_two ha (hG2 G)
  let ℓ : Lp (HilbertVec d) (ENNReal.ofReal (q / (q - 1))) (volumeOn U) →ₗ[ℝ] ℝ :=
    { toFun := fun G => ∫ x, ⟪toHilbertVecField w.grad x, G x⟫ ∂(volumeOn U)
      map_add' := fun G G' => by
        rw [← integral_add (hint G) (hint G')]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add G G'] with x hx
        rw [hx, Pi.add_apply, inner_add_right]
      map_smul' := fun c G => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c G] with x hx
        rw [hx, Pi.smul_apply, inner_smul_right] }
  let L := ℓ.mkContinuous M fun G => by
    simpa [ℓ, Real.norm_eq_abs, hM] using abs_integral_inner_le hq hq2 hex h hw hY G
  obtain ⟨g, hrep, hgn⟩ := PDE.Internal.exists_hilbertVectorLp_dual_density hq L
  have hgM : ‖g‖ ≤ M := hgn ▸ ℓ.mkContinuous_norm_le hM0 _
  -- the coordinates of `∇w` and `g` have the same integrals on every finite-measure set
  have hint_a (i : Fin d) : Integrable (fun x => toHilbertVecField w.grad x i) (volumeOn U) := by
    refine Integrable.mono' (ha.integrable (by norm_num)).norm ?_ ?_
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simpa using PiLp.norm_apply_le (toHilbertVecField w.grad x) i
  have hint_g (i : Fin d) : Integrable (fun x => g x i) (volumeOn U) := by
    refine Integrable.mono' ((Lp.memLp g).integrable (by simpa using hq.le)).norm ?_ ?_
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous.comp_aestronglyMeasurable
        (Lp.memLp g).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by simpa using PiLp.norm_apply_le (g x) i
  have hcoord (i : Fin d) :
      (fun x => toHilbertVecField w.grad x i) =ᵐ[volumeOn U] fun x => g x i := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => (hint_a i).integrableOn)
      (fun s _ _ => (hint_g i).integrableOn) fun s hs hμs => ?_
    have hμ' : (volumeOn U) s ≠ ∞ := hμs.ne
    set G := indicatorConstLp (ENNReal.ofReal (q / (q - 1))) hs hμ'
      ((WithLp.toLp 2 (Pi.single (M := fun _ : Fin d => ℝ) i (1 : ℝ)) : HilbertVec d)) with hG
    have key (f : Vec d → HilbertVec d) :
        ∫ x, ⟪f x, G x⟫ ∂(volumeOn U) = ∫ x in s, f x i ∂(volumeOn U) := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal (q / (q - 1))) (hs := hs)
        (hμs := hμ') (c := (WithLp.toLp 2 (Pi.single (M := fun _ : Fin d => ℝ) i (1 : ℝ)) : HilbertVec d))]
        with x hx
      rw [← hG] at hx
      rw [hx]
      by_cases hxs : x ∈ s
      · simp only [hxs, Set.indicator_of_mem, PiLp.inner_apply, Pi.single_apply]; simp
      · simp [hxs]
    have h1 : L G = ∫ x, ⟪toHilbertVecField w.grad x, G x⟫ ∂(volumeOn U) := rfl
    rw [hrep G, key, key] at h1
    exact h1.symm
  have hae : toHilbertVecField w.grad =ᵐ[volumeOn U] g := by
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    ext i
    exact hx i
  have hG : GradMemLpOn U (ENNReal.ofReal q) w.grad :=
    gradMemLpOn_iff_memLp_toHilbertVecField.mpr ((Lp.memLp g).ae_eq hae.symm)
  refine ⟨hG, ?_⟩
  have hGg : hG.toHilbertVectorLp = g := by
    refine Lp.ext ?_
    filter_upwards [hG.coeFn_toHilbertVectorLp, hae] with x h1 h2
    rw [h1, h2]
  rw [hGg]
  exact hgM

private theorem exists_solution_ball (z : Vec d) {R : ℝ} (hR : 0 < R) (G : Vec d → Vec d)
    (hG : GradMemLpOn (euclideanBall z R) 2 G) :
    ∃ v : H1Function (euclideanBall z R), IsWeakSolution v 0 G := by
  obtain ⟨u, -, hu, -⟩ := exists_weakSolution_on_euclideanBall z hR (f := 0) MemLp.zero
    (by simp [MeanZeroOn]) hG
  exact ⟨u, hu⟩

private theorem exists_solution_annulus (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (z : Vec d) {R : ℝ} (hR : 0 < R) (G : Vec d → Vec d)
    (hG : GradMemLpOn (roundAnnulus z (R * a) (R * b)) 2 G) :
    ∃ v : H1Function (roundAnnulus z (R * a) (R * b)), IsWeakSolution v 0 G := by
  obtain ⟨C, -, h⟩ := exists_weakSolution_on_scaled_roundAnnulus hd ha hab
  obtain ⟨u, -, hu, -⟩ := h z R hR (f := 0) MemLp.zero (by simp [MeanZeroOn]) hG
  exact ⟨u, hu⟩

open scoped Classical in
/-- The exponents of `fluxExponents` together with `(4d)' = 4d / (4d - 1)`. -/
noncomputable def fluxExponentsAll (d : ℕ) : Finset ℝ :=
  insert (4 * (d : ℝ) / (4 * (d : ℝ) - 1)) (fluxExponents d)

/-- **Neumann flux projection.** On every ball and on each of the four shells of ratios
`1.60/1.10, 2, 9/7, 3.58/3.30`, the weak Neumann projection `Y ↦ ∇w` is bounded on `L^p` for
`p ∈ {2, 4d, (4d)', 2d, 8d, 6d/(2d-3)}`, with one constant `C = C(d)`. -/
theorem exists_fluxBound_all (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ fluxExponentsAll d, ∀ (z : Vec d) {R : ℝ}, 0 < R →
      FluxBound (euclideanBall z R) p C ∧
        ∀ ab ∈ shellTemplates, FluxBound (roundAnnulus z (R * ab.1) (R * ab.2)) p C := by
  obtain ⟨C, hC, hb⟩ := exists_fluxBound hd
  refine ⟨C, hC, fun p hp z R hR => ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [fluxExponentsAll, Finset.mem_insert] at hp
  rcases hp with rfl | hp
  · -- the dual exponent `(4d)'`
    have h4 : (4 * (d : ℝ) / (4 * (d : ℝ) - 1)) / (4 * (d : ℝ) / (4 * (d : ℝ) - 1) - 1) = 4 * d := by
      have : 4 * (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hq1 : 1 < 4 * (d : ℝ) / (4 * (d : ℝ) - 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hq2 : 4 * (d : ℝ) / (4 * (d : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h4mem : (4 * (d : ℝ)) ∈ fluxExponentsAll d := by
      simp [fluxExponentsAll, fluxExponents]
    have h4' : (4 * (d : ℝ)) ∈ fluxExponents d := by simp [fluxExponents]
    obtain ⟨hball, hsh⟩ := hb (4 * d) h4' z hR
    refine ⟨FluxBound.of_dual (isOpenBoundedConvexDomain_euclideanBall z hR).volume_lt_top hq1 hq2 hC
      (fun G hG => exists_solution_ball z hR G hG) (by rwa [h4]), fun ab hab => ?_⟩
    have hlt : 0 < ab.1 ∧ ab.1 < ab.2 := by
      simp only [shellTemplates, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> norm_num
    refine FluxBound.of_dual ?_ hq1 hq2 hC
      (fun G hG => exists_solution_annulus hd hlt.1 hlt.2 z hR G hG) (by rw [h4]; exact hsh ab hab)
    exact lt_of_le_of_lt (measure_mono (roundAnnulus_subset_ball z _ (mul_pos hR (hlt.1.trans hlt.2))))
      (isOpenBoundedConvexDomain_euclideanBall z (mul_pos hR (hlt.1.trans hlt.2))).volume_lt_top
  · exact hb p hp z hR

end IsotropicDrift.Foundations.NeumannForms

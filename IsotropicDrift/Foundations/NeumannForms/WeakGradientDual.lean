/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.HarmonicSpace
public import IsotropicDrift.Foundations.Poincare.GradientRangeDual
public import PDEFoundation.Measure.ScalarLpDuality
public import PDEFoundation.Sobolev.W1p.Basic

/-!
# A weak gradient from a dual bound

If `u ∈ L^p(B)` and `|∫_B u ∂_k φ| ≤ M ‖φ‖_{L^{p'}(B)}` for every test function `φ ∈ C_c^∞(B)` and every
coordinate `k`, then `u` has a weak gradient in `L^p(B)` with `‖∂_k u‖_p ≤ M`. This is Hahn–Banach on
`C_c^∞(B) ⊆ L^{p'}(B)` followed by the representation of the dual of `L^{p'}`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

theorem memLp_of_mem_testSpace {x : Vec d} {r : ℝ} {φ : Vec d → ℝ} (hφ : φ ∈ testSpace x r)
    (q : ℝ≥0∞) (μ : Measure (Vec d)) [IsFiniteMeasure μ] : MemLp φ q μ :=
  hφ.1.smooth.continuous.memLp_of_hasCompactSupport hφ.1.compact

/-- One coordinate: a bounded functional `φ ↦ ∫ u ∂_k φ` is integration against an `L^p` function. -/
theorem exists_weakPartial_of_dual_bound {x₀ : Vec d} {r : ℝ} (hr : 0 < r) {p M : ℝ} (hp : 1 < p)
    (hM : 0 ≤ M) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volumeOn (euclideanBall x₀ r))) (k : Fin d)
    (hb : ∀ φ ∈ testSpace x₀ r, |∫ z in euclideanBall x₀ r, u z * pd k φ z| ≤
      M * (eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volumeOn (euclideanBall x₀ r))).toReal) :
    ∃ g : Vec d → ℝ, MemLp g (ENNReal.ofReal p) (volumeOn (euclideanBall x₀ r)) ∧
      eLpNorm g (ENNReal.ofReal p) (volumeOn (euclideanBall x₀ r)) ≤ ENNReal.ofReal M ∧
      ∀ φ ∈ testSpace x₀ r, ∫ z in euclideanBall x₀ r, u z * pd k φ z =
        -∫ z in euclideanBall x₀ r, g z * φ z := by
  set B := euclideanBall x₀ r with hB
  set μ := volumeOn B with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall x₀ hr).volume_lt_top.ne
  have hq : 1 < p / (p - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  let A : testSpace x₀ r →ₗ[ℝ] Lp ℝ (ENNReal.ofReal (p / (p - 1))) μ :=
    { toFun := fun φ => (memLp_of_mem_testSpace φ.2 _ μ).toLp φ
      map_add' := fun φ ψ => by
        simp only [Submodule.coe_add]
        rw [← MemLp.toLp_add]
      map_smul' := fun c φ => by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        rw [← MemLp.toLp_const_smul] }
  have hint (φ : testSpace x₀ r) : Integrable (fun z => u z * pd k φ z) μ := by
    have hpd : MemLp (pd k φ) (ENNReal.ofReal (p / (p - 1))) μ :=
      ((φ.2.1.pd k).smooth.continuous).memLp_of_hasCompactSupport (φ.2.1.pd k).compact
    exact (hpd.integrable_mul hu).congr (ae_of_all _ fun z => mul_comm _ _)
  let L : testSpace x₀ r →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ z in B, u z * pd k φ z
      map_add' := fun φ ψ => by
        simp only [Submodule.coe_add]
        rw [← integral_add (hint φ) (hint ψ)]
        congr 1
        funext z
        rw [pd_add φ.2.1.smooth ψ.2.1.smooth, Pi.add_apply, mul_add]
      map_smul' := fun c φ => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        congr 1
        funext z
        rw [pd_smul c φ.2.1.smooth, Pi.smul_apply, smul_eq_mul]
        ring }
  have hLA : ∀ φ : testSpace x₀ r, ‖L φ‖ ≤ M * ‖A φ‖ := by
    intro φ
    have := hb φ φ.2
    simpa only [L, A, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, Lp.norm_toLp] using this
  obtain ⟨F, hF, hFn⟩ := Poincare.exists_extension_of_norm_le_image A L hM hLA
  obtain ⟨g, hg, hgn⟩ := exists_scalarLp_dual_density (μ := μ) hp F
  refine ⟨fun z => -g z, (Lp.memLp g).neg, ?_, fun φ hφ => ?_⟩
  · have h1 : eLpNorm (fun z => -g z) (ENNReal.ofReal p) μ = eLpNorm g (ENNReal.ofReal p) μ :=
      eLpNorm_neg g _ _
    rw [h1, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
    exact ENNReal.ofReal_le_ofReal (by rw [← Lp.norm_def, hgn]; exact hFn)
  · have h1 := hF ⟨φ, hφ⟩
    rw [hg] at h1
    have h2 : (∫ z, g z * (A ⟨φ, hφ⟩) z ∂μ) = ∫ z, g z * φ z ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_of_mem_testSpace hφ (ENNReal.ofReal (p / (p - 1))) μ)]
        with z hz
      change g z * ((memLp_of_mem_testSpace hφ _ μ).toLp φ) z = _
      rw [hz]
    rw [h2] at h1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h1
    simp only [integral_neg, neg_mul, neg_neg]
    exact h1.symm

/-- **Weak gradient from a dual bound.** -/
theorem exists_w1p_of_dual_bound {x₀ : Vec d} {r : ℝ} (hr : 0 < r) {p M : ℝ} (hp : 1 < p)
    (hM : 0 ≤ M) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volumeOn (euclideanBall x₀ r)))
    (hb : ∀ φ ∈ testSpace x₀ r, ∀ k : Fin d,
      |∫ z in euclideanBall x₀ r, u z * pd k φ z| ≤
        M * (eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volumeOn (euclideanBall x₀ r))).toReal) :
    ∃ H : W1pFunction (euclideanBall x₀ r) (ENNReal.ofReal p), H.toFun = u ∧
      ∀ k : Fin d, eLpNorm (fun z => H.grad z k) (ENNReal.ofReal p)
        (volumeOn (euclideanBall x₀ r)) ≤ ENNReal.ofReal M := by
  choose g hg hgn hgw using fun k : Fin d =>
    exists_weakPartial_of_dual_bound hr hp hM hu k (fun φ hφ => hb φ hφ k)
  refine ⟨⟨u, fun z k => g k z, hu, fun k => hg k, fun k => ?_⟩, rfl, fun k => hgn k⟩
  rw [hasWeakPartialDerivOn_iff_forall_testFunction]
  intro φ
  exact hgw k φ.toFun ⟨⟨φ.contDiff, φ.hasCompactSupport⟩, φ.tsupport_subset⟩

end IsotropicDrift.Foundations.NeumannForms

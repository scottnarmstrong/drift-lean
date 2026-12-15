/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Sobolev.Ch4.Lipschitz
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import IsotropicDrift.Proofs.UpdateCells.Caccioppoli
import IsotropicDrift.Proofs.UpdateCells.Dirichlet

/-!
# The Caccioppoli step of the supremum bound

Testing `∇·(Aᵗ ∇u) = 0` with `ζ² u` (Section 11), where `ζ` is a Lipschitz cutoff of
compact support whose gradient vanishes wherever the coefficient is not near the identity.  The
solution is an `H¹` function, not an `H¹₀` one: the compact support of `ζ` makes `ζ² u` a test
function (`mulLipH10`).  This is the variant of `UpdateCells.energy_estimate` with datum `0`
and an `H¹` solution.
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The elementary quadratic form behind the Young inequality. -/
private theorem overlap_young (X W : ℝ) : 0 ≤ 3 / 8 * X ^ 2 - 5 / 2 * (X * W) + 9 * W ^ 2 := by
  nlinarith only [sq_nonneg (X - 10 / 3 * W), sq_nonneg W]

/-- The pointwise inequality of the energy estimate for the datum `0`. -/
private theorem overlap_pointwise {B : Mat d} {q Dz : Vec d} {ζ z : ℝ}
    (hpos : 0 ≤ vecDot q (matVecMul B q))
    (h : Dz = 0 ∨ ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (B - 1) δ) :
    ζ ^ 2 * vecDot q (matVecMul B q) / 2 ≤
      vecDot (matVecMul B q) (ζ • (ζ • q + z • Dz) + (ζ * z) • Dz) + 9 * (z ^ 2 * vecNormSq Dz) := by
  have hexp : vecDot (matVecMul B q) (ζ • (ζ • q + z • Dz) + (ζ * z) • Dz) =
      ζ ^ 2 * vecDot q (matVecMul B q) + 2 * (ζ * z) * vecDot (matVecMul B q) Dz := by
    have hsym : vecDot q (matVecMul B q) = vecDot (matVecMul B q) q := vecDot_comm _ _
    rw [hsym]
    unfold vecDot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [hexp]
  have hD := vecNormSq_nonneg Dz
  rcases h with rfl | ⟨δ, hδ, hB⟩
  · have h0 : vecDot (matVecMul B q) (0 : Vec d) = 0 := by
      simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have h1 : vecNormSq (0 : Vec d) = 0 := by
      simp only [vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [h0, h1]
    have := mul_nonneg (sq_nonneg ζ) hpos
    linarith only [this]
  · obtain ⟨hlow, hflux⟩ := UpdateCells.near_identity_bounds hδ hB q
    have hQ := vecEuclideanNorm_nonneg q
    have hE := vecEuclideanNorm_nonneg Dz
    have hqs : vecNormSq q = vecEuclideanNorm q ^ 2 := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt (vecNormSq_nonneg q)]
    have hDs : vecNormSq Dz = vecEuclideanNorm Dz ^ 2 := by
      unfold vecEuclideanNorm
      rw [Real.sq_sqrt hD]
    have hb : |vecDot (matVecMul B q) Dz| ≤
        5 / 4 * vecEuclideanNorm q * vecEuclideanNorm Dz :=
      (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hflux hE)
    have h2 : -(2 * (ζ * z) * vecDot (matVecMul B q) Dz) ≤
        5 / 2 * ((|ζ| * vecEuclideanNorm q) * (|z| * vecEuclideanNorm Dz)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left hb
        (by positivity : (0 : ℝ) ≤ 2 * (|ζ| * |z|))
      refine this.trans_eq ?_
      ring
    have h3 : 3 / 8 * (|ζ| * vecEuclideanNorm q) ^ 2 ≤
        ζ ^ 2 * vecDot q (matVecMul B q) / 2 := by
      have := mul_le_mul_of_nonneg_left hlow (sq_nonneg ζ)
      rw [hqs] at this
      rw [mul_pow, sq_abs]
      linarith only [this]
    have hy := overlap_young (|ζ| * vecEuclideanNorm q) (|z| * vecEuclideanNorm Dz)
    have e2 : (|z| * vecEuclideanNorm Dz) ^ 2 = z ^ 2 * vecNormSq Dz := by
      rw [mul_pow, sq_abs, hDs]
    rw [e2] at hy
    linarith only [h2, h3, hy]

/-- **Caccioppoli estimate for an `H¹` solution** (Section 11).  If `u ∈ H¹(U)` solves
`∇·(A ∇u) = 0` in `U`, `ζ` is Lipschitz with compact support in `U`, and at almost every point
either `∇ζ = 0` or `|A - 1| ≤ 1/4`, then `∫ ζ² ∇u·A∇u ≤ 18 ∫ u² |∇ζ|²`. -/
theorem overlap_caccioppoli {U : Set (Vec d)} (hU : IsOpen U) {A : Vec d → Mat d} {μ M : ℝ}
    (hA : IsBoundedCoercive A U μ M) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution U A (fun _ => 0) (fun _ => 0) u Du u Du)
    {ζ : Vec d → ℝ} {L Mz : ℝ} (hL : 0 ≤ L) (hζ : EucLip L ζ) (hζM : ∀ x, |ζ x| ≤ Mz)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hDζ : ∀ x, vecEuclideanNorm (classicalGradient ζ x) ≤ L)
    (hpt : ∀ᵐ x ∂volume.restrict U, (∀ q : Vec d, 0 ≤ vecDot q (matVecMul (A x) q)) ∧
      (classicalGradient ζ x = 0 ∨ ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (A x - 1) δ)) :
    IntegrableOn (fun x => ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x))) U ∧
      IntegrableOn (fun x => u x ^ 2 * vecNormSq (classicalGradient ζ x)) U ∧
      ∫ x in U, ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x)) ≤
        18 * ∫ x in U, u x ^ 2 * vecNormSq (classicalGradient ζ x) := by
  obtain ⟨-, v, -, -, hvf, hvg⟩ := UpdateCells.exists_h1_datum_of_isDirichletSolution h
  obtain ⟨-, -, -, -, hDum, -, -, heq⟩ := h
  let w : H10Function U := mulLipH10 hU v hζ hL hζM hζc hζU
  let ψ : H10Function U := mulLipOfH10 hU w hζ hL hζM
  have hψg (x : Vec d) : ψ.toH1Function.grad x =
      ζ x • (ζ x • v.grad x + v.toFun x • classicalGradient ζ x) +
        (ζ x * v.toFun x) • classicalGradient ζ x := rfl
  have hζm : AEStronglyMeasurable (fun x => ζ x ^ 2) (volume.restrict U) :=
    ((hζ.continuous hL).pow 2).aestronglyMeasurable
  have hζb : ∀ᵐ x ∂volume.restrict U, ‖ζ x ^ 2‖ ≤ Mz ^ 2 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hζM x) 2
  have hflux : MemVectorL2On U (fun x => matVecMul (A x) (Du x)) :=
    hA.memVectorL2On_matVecMul hDum
  have he : IntegrableOn (fun x => vecDot (Du x) (matVecMul (A x) (Du x))) U :=
    integrableOn_vecDot_of_memVectorL2On hDum hflux
  have hLHS : IntegrableOn (fun x => ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x))) U :=
    Integrable.bdd_mul he hζm hζb
  have hDm : AEStronglyMeasurable (fun x => vecNormSq (classicalGradient ζ x))
      (volume.restrict U) := by
    unfold vecNormSq vecDot
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have hm : AEStronglyMeasurable (fun x => classicalGradient ζ x i) (volume.restrict U) :=
      ((EucLip.aestronglyMeasurable_partialDeriv (η := ζ) i).mono_measure
        Measure.restrict_le_self)
    exact hm.mul hm
  have hDb : ∀ᵐ x ∂volume.restrict U, ‖vecNormSq (classicalGradient ζ x)‖ ≤ L ^ 2 :=
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
      have h1 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hDζ x) 2
      unfold vecEuclideanNorm at h1
      rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h1
  have hz2 : IntegrableOn (fun x => u x ^ 2) U := by
    have h1 : IntegrableOn (fun x => v.toFun x ^ 2) U := v.memL2.integrable_sq
    refine h1.congr ?_
    filter_upwards [] with x
    rw [hvf]
  have hzD : IntegrableOn (fun x => u x ^ 2 * vecNormSq (classicalGradient ζ x)) U := by
    have h1 := Integrable.bdd_mul hz2 hDm hDb
    exact h1.congr (Eventually.of_forall fun x => mul_comm _ _)
  refine ⟨hLHS, hzD, ?_⟩
  have htest := heq ψ
  have hzero : ∫ x in U, vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x) = 0 := by
    simpa only [zero_mul, integral_zero] using htest.2.2
  have htint : IntegrableOn
      (fun x => vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x)) U := htest.1
  have hae : ∀ᵐ x ∂volume.restrict U,
      ζ x ^ 2 * vecDot (Du x) (matVecMul (A x) (Du x)) / 2 ≤
        vecDot (matVecMul (A x) (Du x) + 0) (ψ.toH1Function.grad x) +
          9 * (u x ^ 2 * vecNormSq (classicalGradient ζ x)) := by
    filter_upwards [hpt] with x hx
    have h1 := overlap_pointwise (B := A x) (q := Du x) (Dz := classicalGradient ζ x)
      (ζ := ζ x) (z := u x) (hx.1 _) hx.2
    rw [add_zero, hψg, hvf, hvg]
    exact h1
  have hint := integral_mono_ae (hLHS.div_const 2) (htint.add (hzD.const_mul 9)) hae
  simp only [Pi.add_apply] at hint
  rw [integral_div, integral_add htint (hzD.const_mul 9), hzero, zero_add,
    integral_const_mul] at hint
  linarith only [hint]

private theorem overlap_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem overlap_eBall_mono {z : Vec d} {a b : ℝ} (h : a ≤ b) : eBall z a ⊆ eBall z b :=
  fun _ hx => lt_of_lt_of_le hx h

/-- A function vanishing near `x` has zero classical gradient there. -/
private theorem overlap_gradient_zero_of_notMem_tsupport {ζ : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport ζ) : classicalGradient ζ x = 0 := by
  have hev : ζ =ᶠ[nhds x] (0 : Vec d → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  funext i
  simp only [classicalGradient, hev.fderiv_eq, fderiv_zero, zero_apply,
    Pi.zero_apply]

/-- **The Caccioppoli step with the collapsing ramp** (Section 11): the coefficient
`B` (the transposed trial coefficient) is coercive on `V`, within `1/4` of the identity off `K₁`
(`K₁ = K^{(1.60)}`), and `ζ` is the ramp of the quotient distance to `y` collapsing the balls of
`Z = H(4) ⊇ K₁`: it is `1` on `B_{ε/4}(y)`, supported in `B_ε(y) ⊆ V`, `4/ε`-Lipschitz, with
vanishing gradient on `Z`.  Then
`∫_{B_{ε/4}(y) ∖ K₁} |∇u|² ≤ 384 ε^{-2} ∫_{B_ε(y) ∖ Z} u²`. -/
theorem overlap_ramp_energy {V : Set (Vec d)} (hV : IsOpen V) {B : Vec d → Mat d} {μ M : ℝ}
    (hμ : 0 < μ) (hB : IsBoundedCoercive B V μ M) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsDirichletSolution V B (fun _ => 0) (fun _ => 0) u Du u Du)
    {K₁ Z : Set (Vec d)} (hZ : MeasurableSet Z) (hK₁ : MeasurableSet K₁) (hKZ : K₁ ⊆ Z) {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hnear : ∀ᵐ x ∂volume.restrict V, x ∉ K₁ → OpNormLe (B x - 1) δ)
    {y : Vec d} {ε : ℝ} (hε : 0 < ε) (hball : eBall y ε ⊆ V) {ζ : Vec d → ℝ}
    (hLip : EucLip (4 / ε) ζ) (h01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hone : ∀ x ∈ eBall y (ε / 4), ζ x = 1) (hsupp : tsupport ζ ⊆ eBall y ε)
    (hgrad : ∀ x, vecEuclideanNorm (classicalGradient ζ x) ≤ 4 / ε)
    (hflat : ∀ x ∈ Z, classicalGradient ζ x = 0) :
    ∫ x in eBall y (ε / 4) \ K₁, vecNormSq (Du x) ≤
      384 * (ε ^ 2)⁻¹ * ∫ x in eBall y ε \ Z, u x ^ 2 := by
  have hε2 : 0 < (ε ^ 2)⁻¹ := by positivity
  have hball' : Bornology.IsBounded (eBall y ε) := Metric.isBounded_ball.subset
    (show eBall y ε ⊆ Metric.ball y ε from fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_vecEuclideanNorm (x - y)).trans_lt hx)
  have hζc : HasCompactSupport ζ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ζ) (hball'.subset hsupp)
  have hζM : ∀ x, |ζ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  have hLpos : (0 : ℝ) ≤ 4 / ε := by positivity
  have hzero_out : ∀ x, x ∉ eBall y ε → classicalGradient ζ x = 0 := fun x hx =>
    overlap_gradient_zero_of_notMem_tsupport (fun hx' => hx (hsupp hx'))
  have hpt : ∀ᵐ x ∂volume.restrict V, (∀ q : Vec d, 0 ≤ vecDot q (matVecMul (B x) q)) ∧
      (classicalGradient ζ x = 0 ∨ ∃ δ : ℝ, δ ≤ 1 / 4 ∧ OpNormLe (B x - 1) δ) := by
    filter_upwards [hnear, hB.coercive] with x hx hco
    refine ⟨fun q => (mul_nonneg hμ.le (vecNormSq_nonneg q)).trans (hco q), ?_⟩
    by_cases hxK : x ∈ K₁
    · exact Or.inl (hflat x (hKZ hxK))
    · exact Or.inr ⟨δ, hδ, hx hxK⟩
  obtain ⟨hLint, hRint, hmain⟩ := overlap_caccioppoli hV hB h hLpos hLip hζM hζc
    (hsupp.trans hball) hgrad hpt
  -- lower bound
  have hDint : IntegrableOn (fun x => vecNormSq (Du x)) V :=
    integrableOn_vecDot_of_memVectorL2On h.2.2.2.2.1 h.2.2.2.2.1
  have hsub : eBall y (ε / 4) \ K₁ ⊆ V := fun x hx =>
    hball (overlap_eBall_mono (by linarith only [hε]) hx.1)
  have hnearS : ∀ᵐ x ∂volume.restrict (eBall y (ε / 4) \ K₁), OpNormLe (B x - 1) δ := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hnear
    have hmeasS : MeasurableSet (eBall y (ε / 4) \ K₁) :=
      (overlap_isOpen_eBall y (ε / 4)).measurableSet.diff hK₁
    filter_upwards [h1, ae_restrict_mem hmeasS] with x hx hxm
    exact hx hxm.2
  have hlow : 3 / 4 * ∫ x in eBall y (ε / 4) \ K₁, vecNormSq (Du x) ≤
      ∫ x in V, ζ x ^ 2 * vecDot (Du x) (matVecMul (B x) (Du x)) := by
    rw [← integral_const_mul]
    have hmeasS : MeasurableSet (eBall y (ε / 4) \ K₁) :=
      (overlap_isOpen_eBall y (ε / 4)).measurableSet.diff hK₁
    calc ∫ x in eBall y (ε / 4) \ K₁, 3 / 4 * vecNormSq (Du x)
        ≤ ∫ x in eBall y (ε / 4) \ K₁, ζ x ^ 2 * vecDot (Du x) (matVecMul (B x) (Du x)) := by
          refine integral_mono_ae ((hDint.mono_set hsub).const_mul _)
            (hLint.mono_set hsub) ?_
          filter_upwards [hnearS, ae_restrict_mem hmeasS] with x hx hxm
          rw [hone x hxm.1, one_pow, one_mul]
          exact (UpdateCells.near_identity_bounds hδ hx (Du x)).1
      _ ≤ ∫ x in V, ζ x ^ 2 * vecDot (Du x) (matVecMul (B x) (Du x)) := by
          refine setIntegral_mono_set hLint ?_ (hsub.eventuallyLE)
          filter_upwards [hpt] with x hx
          exact mul_nonneg (sq_nonneg _) (hx.1 _)
  -- upper bound
  have hmeasE : MeasurableSet (eBall y ε \ Z) := (overlap_isOpen_eBall y ε).measurableSet.diff hZ
  have hu2 : IntegrableOn (fun x => u x ^ 2) V := by
    exact h.2.2.2.1.integrable_sq
  have hup : ∫ x in V, u x ^ 2 * vecNormSq (classicalGradient ζ x) ≤
      16 * (ε ^ 2)⁻¹ * ∫ x in eBall y ε \ Z, u x ^ 2 := by
    have hsubE : eBall y ε \ Z ⊆ V := fun x hx => hball hx.1
    have hind : IntegrableOn (fun x => (eBall y ε \ Z).indicator
        (fun x => 16 * (ε ^ 2)⁻¹ * u x ^ 2) x) V :=
      ((hu2.const_mul (16 * (ε ^ 2)⁻¹)).indicator hmeasE)
    calc ∫ x in V, u x ^ 2 * vecNormSq (classicalGradient ζ x)
        ≤ ∫ x in V, (eBall y ε \ Z).indicator (fun x => 16 * (ε ^ 2)⁻¹ * u x ^ 2) x := by
          refine integral_mono hRint hind fun x => ?_
          by_cases hx : x ∈ eBall y ε \ Z
          · rw [Set.indicator_of_mem hx]
            have h1 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hgrad x) 2
            unfold vecEuclideanNorm at h1
            rw [Real.sq_sqrt (vecNormSq_nonneg _)] at h1
            have h2 : vecNormSq (classicalGradient ζ x) ≤ 16 * (ε ^ 2)⁻¹ := by
              refine h1.trans_eq ?_
              field_simp
              norm_num
            calc u x ^ 2 * vecNormSq (classicalGradient ζ x)
                ≤ u x ^ 2 * (16 * (ε ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
              _ = 16 * (ε ^ 2)⁻¹ * u x ^ 2 := by ring
          · rw [Set.indicator_of_notMem hx]
            have hg0 : classicalGradient ζ x = 0 := by
              by_cases hxb : x ∈ eBall y ε
              · exact hflat x (by by_contra hz; exact hx ⟨hxb, hz⟩)
              · exact hzero_out x hxb
            have : vecNormSq (0 : Vec d) = 0 := by
              simp only [vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
            rw [hg0, this, mul_zero]
      _ = 16 * (ε ^ 2)⁻¹ * ∫ x in eBall y ε \ Z, u x ^ 2 := by
          rw [integral_indicator hmeasE, Measure.restrict_restrict hmeasE,
            Set.inter_eq_left.mpr hsubE, integral_const_mul]
  have hfin : 3 / 4 * ∫ x in eBall y (ε / 4) \ K₁, vecNormSq (Du x) ≤
      18 * (16 * (ε ^ 2)⁻¹ * ∫ x in eBall y ε \ Z, u x ^ 2) :=
    hlow.trans (hmain.trans (mul_le_mul_of_nonneg_left hup (by norm_num)))
  linarith only [hfin]

end IsotropicDrift.UpdateOverlap

end

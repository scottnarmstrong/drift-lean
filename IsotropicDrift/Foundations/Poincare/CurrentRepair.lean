/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.UniformPerforated
public import IsotropicDrift.Foundations.Poincare.CrescentNeumann
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Sobolev.H1.Product
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The cutoff correction for the annular Poincaré estimates

This is the single-stage product-rule identity of Section 4 of an earlier version. The weak pairing is against all ambient H¹ tests. The scalar
cutoff defect supplies the Neumann datum for the local correction.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {U W : Set (Vec d)}

/-- The full weak pairing between a current and its scalar negative divergence. -/
@[expose] def HasNegativeDivergenceOnH1 (U : Set (Vec d))
    (J : Vec d → Vec d) (g : Vec d → ℝ) : Prop :=
  ∀ u : H1Function U, (∫ x in U, vecDot (J x) (u.grad x)) = ∫ x in U, g x * u x

/-- The source lost when a current is multiplied by one minus the cutoff. -/
@[expose] noncomputable def cutoffSource (ζ g : Vec d → ℝ) (J : Vec d → Vec d)
    (x : Vec d) : ℝ :=
  ζ x * g x - vecDot (J x) (classicalGradient ζ x)

private theorem vecDot_smul_left (a : ℝ) (x y : Vec d) :
    vecDot (a • x) y = a * vecDot x y := by
  rw [vecDot, vecDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem vecDot_add_left (x y v : Vec d) :
    vecDot (x + y) v = vecDot x v + vecDot y v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Multiplying by the bounded cutoff and its bounded gradient preserves the
data exponent in the scalar defect. -/
theorem memLpOn_cutoffSource {p : ℝ≥0∞} {ζ g : Vec d → ℝ} {J : Vec d → Vec d}
    (hζ : MemLpOn U ∞ ζ)
    (hDζ : GradMemLpOn U ∞ (classicalGradient ζ))
    (hg : MemLpOn U p g) (hJ : GradMemLpOn U p J) :
    MemLpOn U p (cutoffSource ζ g J) := by
  have h1 : MemLpOn U p (fun x => ζ x * g x) := hζ.fun_mul hg
  have h2 : MemLpOn U p (fun x => vecDot (J x) (classicalGradient ζ x)) := by
    unfold vecDot
    exact memLp_finsetSum Finset.univ fun i _ => (hJ i).fun_mul (hDζ i)
  exact h1.sub h2

/-- The cutoff defect has mean zero on its support, as follows by testing the
incoming current with the cutoff itself. -/
theorem meanZeroOn_cutoffSource (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hW : IsOpen W) (hWU : W ⊆ U) {ζ g : Vec d → ℝ} {J : Vec d → Vec d}
    (hζ : ContDiff ℝ 1 ζ) (hg : MemL2On U g) (hJ : GradMemLpOn U 2 J)
    (hD : HasNegativeDivergenceOnH1 U J g)
    (hS : ∀ x ∈ U \ W, cutoffSource ζ g J x = 0) :
    MeanZeroOn W (cutoffSource ζ g J) := by
  let χ := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hU.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩ hζ
  have he : (∫ x in U, cutoffSource ζ g J x) = 0 := by
    have h := hD χ
    change (∫ x in U, vecDot (J x) (classicalGradient ζ x)) = ∫ x in U, g x * ζ x at h
    simp only [cutoffSource]
    have hI₁ : IntegrableOn (fun x => ζ x * g x) U :=
      integrableOn_mul_of_memL2On χ.memL2 hg
    have hI₂ : IntegrableOn (fun x => vecDot (J x) (classicalGradient ζ x)) U :=
      integrableOn_vecDot_of_memVectorL2On hJ χ.gradMemL2
    rw [integral_sub hI₁ hI₂, h]
    simp only [mul_comm (ζ _), sub_self]
  unfold MeanZeroOn
  have hEq : U ∩ W = W := inter_eq_self_of_subset_right hWU
  rw [← hEq, ← setIntegral_indicator hW.measurableSet]
  refine (setIntegral_congr_fun hU.measurableSet fun x hx => ?_).trans he
  by_cases hxW : x ∈ W
  · exact indicator_of_mem hxW _
  · rw [indicator_of_notMem hxW, hS x ⟨hx, hxW⟩]

/-- The scalar defect is supported in the double outside the new core and
older obstacles. The datum vanishes on both removed parts, the incoming
current vanishes on older obstacles, and the cutoff is flat on the core. -/
theorem cutoffSource_eq_zero_off_correction {D B O : Set (Vec d)}
    {ζ g : Vec d → ℝ} {J : Vec d → Vec d}
    (hDζ : ∀ x ∈ D, classicalGradient ζ x = 0)
    (hO : ∀ x ∈ O, J x = 0) (hg : ∀ x ∈ D ∪ O, g x = 0)
    (hBζ : ∀ x ∉ B, ζ x = 0 ∧ classicalGradient ζ x = 0)
    {x : Vec d} (hx : x ∉ B \ (D ∪ O)) : cutoffSource ζ g J x = 0 := by
  by_cases hb : x ∈ B
  · have h : x ∈ D ∪ O := by by_contra hh; exact hx ⟨hb, hh⟩
    rw [cutoffSource, hg x h, mul_zero, zero_sub]
    rcases h with h | h
    · rw [hDζ x h]
      simp [vecDot]
    · simp [hO x h, vecDot]
  · obtain ⟨h₁, h₂⟩ := hBζ x hb
    rw [cutoffSource, h₁, h₂]
    simp [vecDot]

private theorem dot_cutoffProduct (ζ : Vec d → ℝ) (J : Vec d → Vec d)
    (u : H1Function U) (x : Vec d) :
    vecDot (J x) (ζ x • u.grad x + u x • classicalGradient ζ x) =
      vecDot (ζ x • J x) (u.grad x) +
        vecDot (J x) (classicalGradient ζ x) * u x := by
  rw [← vecDot_comm, vecDot_add_left, vecDot_smul_left, vecDot_smul_left,
    vecDot_comm (u.grad x), vecDot_comm (classicalGradient ζ x),
    ← vecDot_smul_left, mul_comm (u x)]

/-- Adding a current with the cutoff defect as its negative divergence
restores the incoming negative divergence. -/
theorem cutoff_current_add
    {ζ g : Vec d → ℝ} {J w : Vec d → Vec d}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζTop : MemLpOn U ∞ ζ)
    (hDζTop : GradMemLpOn U ∞ (classicalGradient ζ))
    (hg : MemL2On U g) (hJ : GradMemLpOn U 2 J) (hw : GradMemLpOn U 2 w)
    (hD : HasNegativeDivergenceOnH1 U J g)
    (hwD : HasNegativeDivergenceOnH1 U w (cutoffSource ζ g J)) :
    HasNegativeDivergenceOnH1 U (fun x => (1 - ζ x) • J x + w x) g := by
  intro u
  let v := u.mulContDiffMemLpTop hζ hζTop hDζTop
  have hcutJ : GradMemLpOn U 2 (fun x => ζ x • J x) := fun i => hζTop.fun_mul (hJ i)
  have hcutg : MemL2On U (fun x => ζ x * g x) := hζTop.fun_mul hg
  have hDζJ : MemL2On U (fun x => vecDot (J x) (classicalGradient ζ x)) := by
    unfold vecDot
    exact memLp_finsetSum Finset.univ fun i _ => (hJ i).fun_mul (hDζTop i)
  have hJI := integrableOn_vecDot_of_memVectorL2On hJ u.gradMemL2
  have hJI' := integrableOn_vecDot_of_memVectorL2On hcutJ u.gradMemL2
  have hwI := integrableOn_vecDot_of_memVectorL2On hw u.gradMemL2
  have hdI := integrableOn_mul_of_memL2On hDζJ u.memL2
  have hgI := integrableOn_mul_of_memL2On hcutg u.memL2
  have hev : (∫ x in U, vecDot (J x) (v.grad x)) =
      (∫ x in U, vecDot (ζ x • J x) (u.grad x)) +
        ∫ x in U, vecDot (J x) (classicalGradient ζ x) * u x := by
    rw [show v.grad = _ from H1Function.mulContDiffMemLpTop_grad u hζ hζTop hDζTop]
    simp only [dot_cutoffProduct]
    exact integral_add hJI' hdI
  have hes : (∫ x in U, g x * v x) = ∫ x in U, (ζ x * g x) * u x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [show v.toFun = _ from H1Function.mulContDiffMemLpTop_toFun u hζ hζTop hDζTop]
    ring
  have hpair := hD v
  rw [hev, hes] at hpair
  have hwPair := hwD u
  have hdEq : (fun x => cutoffSource ζ g J x * u x) =
      (fun x => (ζ x * g x) * u x - vecDot (J x) (classicalGradient ζ x) * u x) := by
    funext x
    simp only [cutoffSource, sub_mul]
  rw [hdEq, integral_sub hgI hdI] at hwPair
  have hnew : (fun x => vecDot ((1 - ζ x) • J x + w x) (u.grad x)) = fun x =>
      (vecDot (J x) (u.grad x) - vecDot (ζ x • J x) (u.grad x)) +
        vecDot (w x) (u.grad x) := by
    funext x
    simp only [vecDot_add_left, vecDot_smul_left, sub_mul, one_mul]
  have hJI_sub : IntegrableOn
      (fun x => vecDot (J x) (u.grad x) - vecDot (ζ x • J x) (u.grad x)) U :=
    hJI.sub hJI'
  rw [hnew, integral_add hJI_sub hwI, integral_sub hJI hJI']
  linarith only [hpair, hwPair, hD u]


/-- Zero extension of a local full-trace flux through an enclosing open
set preserves its full pairing, with the datum extended by zero. -/
theorem hasNegativeDivergenceOnH1_indicator (hW : IsOpen W)
    (hWU : W ⊆ U) {g : Vec d → ℝ} {w : Vec d → Vec d}
    (hw : HasNegativeDivergenceOnH1 W w g) :
    HasNegativeDivergenceOnH1 U (W.indicator w) (W.indicator g) := by
  intro u
  have hL : (fun x => vecDot (W.indicator w x) (u.grad x)) =
      W.indicator (fun x => vecDot (w x) (u.grad x)) := by
    funext x
    by_cases hx : x ∈ W
    · simp only [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, vecDot]
  have hR : (fun x => W.indicator g x * u x) = W.indicator (fun x => g x * u x) := by
    funext x
    by_cases hx : x ∈ W
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_mul]
  rw [hL, hR, setIntegral_indicator hW.measurableSet, setIntegral_indicator hW.measurableSet,
    inter_eq_self_of_subset_right hWU]
  exact hw (u.restrict hW hWU)

/-- A local zero-normal flux can repair an enclosing weak identity when
the scalar defect is supported on the correction set. -/
theorem cutoff_current_add_flux (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {ζ g : Vec d → ℝ} {J w : Vec d → Vec d}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζTop : MemLpOn U ∞ ζ)
    (hDζTop : GradMemLpOn U ∞ (classicalGradient ζ))
    (hg : MemL2On U g) (hJ : GradMemLpOn U 2 J) (hw : GradMemLpOn W 2 w)
    (hD : HasNegativeDivergenceOnH1 U J g)
    (hS : ∀ y ∈ U \ W, cutoffSource ζ g J y = 0)
    (hwD : HasNegativeDivergenceOnH1 W w (cutoffSource ζ g J)) :
    HasNegativeDivergenceOnH1 U (fun y => (1 - ζ y) • J y + W.indicator w y) g := by
  have hwL : GradMemLpOn U 2 (W.indicator w) := by
    intro i
    have he : (fun y => W.indicator w y i) = W.indicator (fun y => w y i) := by
      funext y
      by_cases hy : y ∈ W
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, Pi.zero_apply]
    rw [he]
    exact memL2On_indicator_of_subset hW.measurableSet hWU (hw i)
  apply cutoff_current_add hζ hζTop hDζTop hg hJ hwL hD
  intro v
  apply (hasNegativeDivergenceOnH1_indicator hW hWU hwD v).trans
  refine setIntegral_congr_fun hU.measurableSet fun y hy => ?_
  by_cases hyW : y ∈ W
  · rw [indicator_of_mem hyW]
  · rw [indicator_of_notMem hyW, hS y ⟨hy, hyW⟩]

/-- The Neumann gradient supplies the local full-trace flux in the cutoff
update. -/
theorem cutoff_current_add_neumann (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {ζ g : Vec d → ℝ} {J : Vec d → Vec d}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζTop : MemLpOn U ∞ ζ)
    (hDζTop : GradMemLpOn U ∞ (classicalGradient ζ))
    (hg : MemL2On U g) (hJ : GradMemLpOn U 2 J)
    (hD : HasNegativeDivergenceOnH1 U J g)
    (hS : ∀ y ∈ U \ W, cutoffSource ζ g J y = 0)
    {u : H1Function W} (hu : Neumann.IsWeakSolution u (cutoffSource ζ g J) 0) :
    HasNegativeDivergenceOnH1 U (fun y => (1 - ζ y) • J y + W.indicator u.grad y) g := by
  apply cutoff_current_add_flux hU hW hWU hζ hζTop hDζTop hg hJ u.gradMemL2 hD hS
  intro v
  have h := hu.2.2 v
  simpa [vecDot] using h

/-- One cutoff repair on a separated perforated collar, with the radius-linear
energy cost of the local scalar defect. -/
theorem exists_uniform_cutoff_repair_on_perforated_roundAnnulus (hd : 2 ≤ d)
    {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x R (Q * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U →
      perforated (roundAnnulus x R (Q * R)) z r ⊆ U →
      ∀ (ζ g : Vec d → ℝ) (J : Vec d → Vec d),
      ContDiff ℝ (⊤ : ℕ∞) ζ → MemLpOn U ∞ ζ →
      GradMemLpOn U ∞ (classicalGradient ζ) →
      MemL2On U g → GradMemLpOn U 2 J → HasNegativeDivergenceOnH1 U J g →
      (∀ y ∈ U \ perforated (roundAnnulus x R (Q * R)) z r, cutoffSource ζ g J y = 0) →
      ∃ u : H1Function (perforated (roundAnnulus x R (Q * R)) z r),
        let W := perforated (roundAnnulus x R (Q * R)) z r
        let Jnew := fun y => (1 - ζ y) • J y + W.indicator u.grad y
        Neumann.IsWeakSolution u (cutoffSource ζ g J) 0 ∧
          HasNegativeDivergenceOnH1 U Jnew g ∧
          (∀ y ∉ W, ζ y = 1 → Jnew y = 0) ∧
          ∃ hf : MemL2On W (cutoffSource ζ g J),
            Real.sqrt (∫ y in W, vecNormSq (u.grad y)) ≤
              C * R * ‖hf.toLp (cutoffSource ζ g J)‖ := by
  obtain ⟨C, hC, hN⟩ := exists_uniform_neumann_on_perforated_roundAnnulus hd hQ hq
  refine ⟨C, hC, fun {ι} _ x R hR z r hr hsub hdj {U} hU hUb hWU
    ζ g J hζ hζTop hDζTop hg hJ hD hS => ?_⟩
  let W := perforated (roundAnnulus x R (Q * R)) z r
  let f := cutoffSource ζ g J
  have hWo : IsOpen W := isOpen_perforated (isOpen_roundAnnulus _ _ _) _ _
  have hf : MemL2On W f := memLpOn_mono hWU (memLpOn_cutoffSource hζTop hDζTop hg hJ)
  have hf₀ := meanZeroOn_cutoffSource hU hUb hWo hWU (hζ.of_le (by simp)) hg hJ hD hS
  obtain ⟨u, _, hu, hE⟩ := hN x R hR z r hr hsub hdj hf hf₀
  refine ⟨u, hu, cutoff_current_add_neumann hU hWo hWU hζ hζTop hDζTop hg hJ hD hS hu,
    ?_, hf, hE⟩
  intro y hy hζy
  simp only [hζy, sub_self, zero_smul, indicator_of_notMem hy, add_zero]

/-- One attached-crescent repair in the ambient divergence pairing, as in Section 4 of an earlier version,
`e.annular.4`, with the radius-linear energy estimate. -/
theorem exists_uniform_cutoff_repair_on_scaledPhysicalCrescent (hd : 2 ≤ d)
    {q : ℝ} (hq : 1 < q) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : CoordEquiv d) (β : Vec d),
      ‖T.toContinuousLinearMap‖ ≤ K → ‖T.symm.toContinuousLinearMap‖ ≤ K →
      ‖β‖ ≤ K → vecNormSq (T.symm β) ≤ (1 / (4 * q)) ^ 2 →
      ∀ (I : Finset (Fin d)) (c : Vec d) (R : ℝ), 0 < R →
      ∀ {U : Set (Vec d)}, IsOpen U → Bornology.IsBounded U →
      scaledPhysicalCrescent c R T β I q ⊆ U →
      ∀ (ζ g : Vec d → ℝ) (J : Vec d → Vec d),
      ContDiff ℝ (⊤ : ℕ∞) ζ → MemLpOn U ∞ ζ →
      GradMemLpOn U ∞ (classicalGradient ζ) → MemL2On U g → GradMemLpOn U 2 J →
      HasNegativeDivergenceOnH1 U J g →
      (∀ y ∈ U \ scaledPhysicalCrescent c R T β I q, cutoffSource ζ g J y = 0) →
      ∃ u : H1Function (scaledPhysicalCrescent c R T β I q),
        let W := scaledPhysicalCrescent c R T β I q
        let Jnew := fun y => (1 - ζ y) • J y + W.indicator u.grad y
        Neumann.IsWeakSolution u (cutoffSource ζ g J) 0 ∧
          HasNegativeDivergenceOnH1 U Jnew g ∧
          (∀ y ∉ W, ζ y = 1 → Jnew y = 0) ∧
          ∃ hf : MemL2On W (cutoffSource ζ g J),
            Real.sqrt (∫ y in W, vecNormSq (u.grad y)) ≤
              C * R * ‖hf.toLp (cutoffSource ζ g J)‖ := by
  obtain ⟨C, hC, hN⟩ := exists_uniform_neumann_on_scaledPhysicalCrescent hd hq K
  refine ⟨C, hC, fun T β hT hTi hβ hsmall I c R hR U hU hUb hWU
    ζ g J hζ hζTop hDζTop hg hJ hD hS => ?_⟩
  let W := scaledPhysicalCrescent c R T β I q
  let f := cutoffSource ζ g J
  have hWo : IsOpen W := (isOpen_bounded_scaledPhysicalCrescent hq T β c I hR).1
  have hf : MemL2On W f := memLpOn_mono hWU (memLpOn_cutoffSource hζTop hDζTop hg hJ)
  have hf₀ := meanZeroOn_cutoffSource hU hUb hWo hWU (hζ.of_le (by simp)) hg hJ hD hS
  have hz : GradMemLpOn W 2 0 := fun _ => MemLp.zero
  obtain ⟨u, _, hu, hE⟩ := hN T β hT hTi hβ hsmall I c R hR hf hf₀ hz
  have hzSq := setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hz
  have hzLp : ‖hz.toHilbertVectorLp‖ = 0 := by
    simp [vecNormSq, vecDot] at hzSq
    nlinarith [norm_nonneg hz.toHilbertVectorLp]
  rw [hzLp, add_zero] at hE
  refine ⟨u, hu, cutoff_current_add_neumann hU hWo hWU hζ hζTop hDζTop hg hJ hD hS hu,
    ?_, hf, hE⟩
  intro y hy hζy
  simp only [hζy, sub_self, zero_smul, indicator_of_notMem hy, add_zero]

end IsotropicDrift.Foundations.Poincare

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Algebra
import IsotropicDrift.Proofs.UpdateTestPair.Annulus
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.UpdateTestPair.ClearDomain
import IsotropicDrift.Proofs.UpdateTestPair.Pointwise
import IsotropicDrift.Proofs.UpdateTestPair.Vtilde
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The vector identity `e.upd.vector` (Section 11)

For a test pair `(a, 𝐕)` on `U = B_{6S}(z₀)`, a trial `φ*` solving `-∇·(a_n^{Z,t}∇φ* + f_ν) = 0`
in `H¹₀(U)`, `𝐪* = f_ν + a_n^{Z,t}∇φ*`, `𝐰*_i = L_{A_i}(∇λ_i·𝐪*)` and `Ψ ∈ H¹₀(U)` solving
`-∇·𝐀(Ṽ + ∇Ψ) = a`:
`∫𝐕·𝒥𝐪* - ∫aφ* = ∫f_ν·(Ṽ + ∇Ψ) - Σ_i ∫(𝐕 - 𝐕(p_i))·𝐰*_i`,
with every term integrable on `U`.

The proof is the weak-form algebra `testPair_weak_identity` (test the equation for `Ψ` with `φ*`,
the trial equation with `Ψ`), followed by the identity `∫ ℓ_i ∇λ_i·𝐪* = ∫ 𝐕(p_i)·𝐰*_i` of
`p.clearing(i)` for the affine function `ℓ_i`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The vector identity `e.upd.vector`** (Section 11). The hypotheses are `LiftSpec` (the
specification of `L_{A_i}`), the admissibility of the hierarchy at a large base scale, `f ∈ L^{2d}_loc`,
the weak gradients `∇λ_i` (bounded), the trial equation for `φ*`, the equation for `Ψ`, and
`𝐪* ∈ L^{2d}(B_{4S}(z₀))` (Section 11, the integrability of the trial current used in Step 1). -/
theorem testPair_vector_identity (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (n : ℕ)
      (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) (C : ℝ)
      (z₀ : Fin d → ℤ) (dlam : Label d → Vec d → Vec d) (f : Vec d → Vec d)
      (φ Ψ : Vec d → ℝ) (Dφ DΨ : Vec d → Vec d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let U := eBall (latticePoint z₀) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dlam i)) →
      ∀ tp : TestPair p st σ S C z₀,
      IsDirichletSolution U (fun x => (trialCoeff σ Pm st ω x).transpose) f
        (fun _ => 0) (fun _ => 0) (fun _ => 0) φ Dφ →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S)) (testQstar σ Pm st ω f Dφ) →
      IsDirichletSolution U (trialCoeff σ Pm st ω)
        (fun x => matVecMul (trialCoeff σ Pm st ω x) (testVtilde p st S z₀ dlam tp.V x))
        tp.a (fun _ => 0) (fun _ => 0) Ψ DΨ →
      IntegrableOn (fun x => vecDot (tp.V x)
        (testJq p kit S z₀ σ Pm st ω f Dφ dlam x)) U ∧
      IntegrableOn (fun x => tp.a x * φ x) U ∧
      IntegrableOn (fun x => vecDot (f x) (testVtilde p st S z₀ dlam tp.V x + DΨ x)) U ∧
      (∀ i ∈ annIndex p st S z₀, IntegrableOn (fun x => vecDot (tp.V x - tp.V i.center)
        (testWstar p kit σ Pm st ω f Dφ dlam i x)) U) ∧
      ((∫ x in U, vecDot (tp.V x) (testJq p kit S z₀ σ Pm st ω f Dφ dlam x)) -
          ∫ x in U, tp.a x * φ x =
        (∫ x in U, vecDot (f x) (testVtilde p st S z₀ dlam tp.V x + DΨ x)) -
          ∑ᶠ i ∈ annIndex p st S z₀, ∫ x in U, vecDot (tp.V x - tp.V i.center)
            (testWstar p kit σ Pm st ω f Dφ dlam i x)) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and (oldRoots_clearHyp hd)
    (ForHierarchyScales.and (testQstar_clearDomain hd) (piAnn_continuous_and_bounds hd))))
  intro K α T ⟨hgeo, hclear, hdomain, hPi⟩ E η Λ kit n σ Pm st ω ν C z₀ dlam f φ Ψ Dφ DΨ
  dsimp only
  intro hKit hstand hH hf hdlam tp hφ hq hΨ
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  let S := substepScale p n (ν + 1)
  have hS : 0 < S := hG.scale_pos ν
  let U := eBall (latticePoint z₀) (6 * S)
  let B4 := eBall (latticePoint z₀) (4 * S)
  have hUo : IsOpen U := testPair_isOpen_eBall _ _
  have hUb : Bornology.IsBounded U := testPair_isBounded_eBall _ _
  have hUm : MeasurableSet U := hUo.measurableSet
  have hU4 : B4 ⊆ U := testPair_eBall_mono _ (by linarith only [hS])
  have hFixed := oldBalls_isFixedObstacleBalls p n st hH
  have hfin := hG.index_finite S z₀
  have hV : Continuous tp.V := tp.V_contDiff.continuous
  have hFin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hFin4 : IsFiniteMeasure (volume.restrict B4) := testPair_finite_restrict_eBall _ _
  let q := testQstar σ Pm st ω f Dφ
  let Vt := testVtilde p st S z₀ dlam tp.V
  -- the terms of each annulus
  have hann : ∀ i ∈ annIndex p st S z₀,
      IntegrableOn (fun x => vecDot (tp.V i.center) (testWstar p kit σ Pm st ω f Dφ dlam i x)) U ∧
      IntegrableOn (fun x => vecDot (tp.V x) (testWstar p kit σ Pm st ω f Dφ dlam i x)) U ∧
      IntegrableOn (fun x => vecDot (tp.V i.center) (x - annMean p st i) *
        vecDot (dlam i x) (q x)) U ∧
      (∫ x in U, vecDot (tp.V i.center) (testWstar p kit σ Pm st ω f Dφ dlam i x)) =
        ∫ x in U, vecDot (tp.V i.center) (x - annMean p st i) * vecDot (dlam i x) (q x) := by
    intro i hi
    have hr := (hG.root i hi.1).1
    have hcl := hclear E η Λ n st hH i hi.1
    obtain ⟨hdom, hg0⟩ := hdomain n st hH p σ Pm ω f Dφ φ dlam z₀ i hS hi hr
      (hdlam i hi.1).1 (hdlam i hi.1).2 hq hφ
    have hA : clearA i.center i.radius ⊆ B4 := fun x hx =>
      hi.2 (subset_closure ((show vecEuclideanNorm (x - i.center) < 1.60 * i.radius from hx.2).trans
        (by linarith only [hr])))
    have hAp : clearAplus i.center i.radius ⊆ B4 := fun x hx => hi.2 (subset_closure hx.2)
    obtain ⟨h1, h2, h3, h4⟩ := testPair_annulus_terms hd κ p kit n st i hKit hstand hFixed hcl
      dlam q tp.V hV (hdlam i hi.1).1 hq hdom hg0 hA hAp hUo hUb hU4
    exact ⟨h2, h3, h1, h4⟩
  -- `L²` facts and the weak-form identity
  have hVt2 : MemVectorL2On U Vt :=
    testPair_memVectorL2_of_memLp (a := ⊤) le_top fun j =>
      testVtilde_memLp_top hUb hUm hV (hPi n st hH p).1 hfin
        (fun i hi => (hdlam i hi.1).1) j
  have hf2 : MemVectorL2On U f := fun j =>
    ((hf _ hUb.isCompact_closure j).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).mono_exponent
        (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hDΨ2 : MemVectorL2On U DΨ := fun j => hΨ.2.2.2.2.1 j
  have hfΨ : IntegrableOn (fun x => vecDot (f x) (DΨ x)) U :=
    integrableOn_vecDot_of_memVectorL2On hf2 hDΨ2
  have hfV : IntegrableOn (fun x => vecDot (f x) (Vt x)) U :=
    integrableOn_vecDot_of_memVectorL2On hf2 hVt2
  obtain ⟨-, hweak⟩ := testPair_weak_identity (U := U) (A := trialCoeff σ Pm st ω) (f := f)
    (Vt := Vt) (a := tp.a) (φ := φ) (Ψ := Ψ) hφ hΨ hfΨ hfV
  have haφ : IntegrableOn (fun x => tp.a x * φ x) U := by
    have ha : MemLp tp.a 2 (volume.restrict U) :=
      tp.a_memLp.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
    exact integrableOn_mul_of_memL2On ha hφ.2.2.2.1
  -- the integrand `Π 𝐕·𝐪*`
  have hJ1 : IntegrableOn (fun x => piAnn p st x * vecDot (tp.V x) (q x)) U := by
    refine testPair_integrableOn_of_ae_zero_off (s := B4) (testPair_isOpen_eBall _ _).measurableSet ?_ ?_
    · refine Filter.Eventually.of_forall fun x hx => ?_
      have hx0 : tp.V x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (testPair_eBall_mono _ (by linarith only [hS]) (tp.V_support h))
      simp [hx0, vecDot]
    · have hPiL : MemLp (piAnn p st) ⊤ (volume.restrict B4) :=
        testPair_memLp_top_of_continuous (testPair_isBounded_eBall _ _)
          (testPair_isOpen_eBall _ _).measurableSet (hPi n st hH p).1
      have e : (fun x => piAnn p st x * vecDot (tp.V x) (q x)) =
          fun x => ∑ j, piAnn p st x * (tp.V x j * q x j) := by
        funext x
        simp only [vecDot, Finset.mul_sum]
      rw [e]
      refine integrable_finsetSum _ fun j _ => ?_
      have hVj : MemLp (fun x => tp.V x j) ⊤ (volume.restrict B4) :=
        testPair_memLp_top_of_continuous (testPair_isBounded_eBall _ _)
          (testPair_isOpen_eBall _ _).measurableSet ((continuous_apply j).comp hV)
      have hVq : MemLp (fun x => tp.V x j * q x j) (2 * d : ℕ) (volume.restrict B4) :=
        hVj.mul (hq j)
      have hprod : MemLp (fun x => piAnn p st x * (tp.V x j * q x j)) (2 * d : ℕ)
          (volume.restrict B4) := hPiL.mul hVq
      exact hprod.integrable (by exact_mod_cast (show 1 ≤ 2 * d by omega))
  -- the finite sums over `I_{z₀}`
  set I' := hfin.toFinset with hI'
  have hmem : ∀ i ∈ I', i ∈ annIndex p st S z₀ := fun i hi => hfin.mem_toFinset.mp hi
  let w (i : Label d) : Vec d → Vec d := testWstar p kit σ Pm st ω f Dφ dlam i
  let ℓg (i : Label d) (x : Vec d) : ℝ :=
    vecDot (tp.V i.center) (x - annMean p st i) * vecDot (dlam i x) (q x)
  have hdecVt : ∀ x, vecDot (Vt x) (q x) =
      piAnn p st x * vecDot (tp.V x) (q x) - ∑ i ∈ I', ℓg i x := fun x =>
    testVtilde_dot_eq hfin dlam tp.V (q x) x
  have hdecJ : ∀ x, vecDot (tp.V x) (testJq p kit S z₀ σ Pm st ω f Dφ dlam x) =
      piAnn p st x * vecDot (tp.V x) (q x) - ∑ i ∈ I', vecDot (tp.V x) (w i x) := fun x =>
    testJq_dot_eq hfin tp.V (q x) (fun i => w i x) x
  have hIℓ : ∀ i ∈ I', IntegrableOn (ℓg i) U := fun i hi => (hann i (hmem i hi)).2.2.1
  have hIVw : ∀ i ∈ I', IntegrableOn (fun x => vecDot (tp.V x) (w i x)) U := fun i hi =>
    (hann i (hmem i hi)).2.1
  have hIcw : ∀ i ∈ I', IntegrableOn (fun x => vecDot (tp.V i.center) (w i x)) U := fun i hi =>
    (hann i (hmem i hi)).1
  have hsumℓ : IntegrableOn (fun x => ∑ i ∈ I', ℓg i x) U := integrable_finsetSum _ hIℓ
  have hsumVw : IntegrableOn (fun x => ∑ i ∈ I', vecDot (tp.V x) (w i x)) U :=
    integrable_finsetSum _ hIVw
  have hE2 : (∫ x in U, vecDot (Vt x) (q x)) =
      (∫ x in U, piAnn p st x * vecDot (tp.V x) (q x)) - ∑ i ∈ I', ∫ x in U, ℓg i x := by
    simp only [hdecVt]
    rw [integral_sub hJ1 hsumℓ, integral_finsetSum _ hIℓ]
  have hE1 : (∫ x in U, vecDot (tp.V x) (testJq p kit S z₀ σ Pm st ω f Dφ dlam x)) =
      (∫ x in U, piAnn p st x * vecDot (tp.V x) (q x)) -
        ∑ i ∈ I', ∫ x in U, vecDot (tp.V x) (w i x) := by
    simp only [hdecJ]
    rw [integral_sub hJ1 hsumVw, integral_finsetSum _ hIVw]
  have hE3 : (∫ x in U, vecDot (Vt x) (q x)) =
      (∫ x in U, tp.a x * φ x) + ∫ x in U, vecDot (f x) (Vt x + DΨ x) := hweak
  have hpair : ∑ i ∈ I', ∫ x in U, ℓg i x =
      ∑ i ∈ I', ∫ x in U, vecDot (tp.V i.center) (w i x) :=
    Finset.sum_congr rfl fun i hi => ((hann i (hmem i hi)).2.2.2).symm
  -- the differences `(𝐕 - 𝐕(p_i))·𝐰*_i`
  have hsub : ∀ i, (fun x => vecDot (tp.V x - tp.V i.center) (w i x)) =
      fun x => vecDot (tp.V x) (w i x) - vecDot (tp.V i.center) (w i x) := fun i => by
    funext x
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hIdiff : ∀ i ∈ I', IntegrableOn (fun x => vecDot (tp.V x - tp.V i.center) (w i x)) U :=
    fun i hi => by
      rw [hsub i]
      exact (hIVw i hi).sub (hIcw i hi)
  have hsumdiff : ∑ i ∈ I', ∫ x in U, vecDot (tp.V x - tp.V i.center) (w i x) =
      (∑ i ∈ I', ∫ x in U, vecDot (tp.V x) (w i x)) -
        ∑ i ∈ I', ∫ x in U, vecDot (tp.V i.center) (w i x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hsub i, integral_sub (hIVw i hi) (hIcw i hi)]
  have hfVΨ : (fun x => vecDot (f x) (Vt x + DΨ x)) =
      fun x => vecDot (f x) (Vt x) + vecDot (f x) (DΨ x) := by
    funext x
    simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨?_, haφ, ?_, fun i hi => hIdiff i (hfin.mem_toFinset.mpr hi), ?_⟩
  · exact (hJ1.sub hsumVw).congr_fun (fun x _ => (hdecJ x).symm) hUm
  · rw [hfVΨ]
    exact hfV.add hfΨ
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hsumdiff, hE1]
    rw [hpair] at hE2
    linarith only [hE2, hE3]

end IsotropicDrift.Construction

end

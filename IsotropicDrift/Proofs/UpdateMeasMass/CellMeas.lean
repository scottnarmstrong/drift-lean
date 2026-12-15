/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasMass.FillMeas
public import IsotropicDrift.Proofs.UpdateMeasurable.StateFields
public import IsotropicDrift.Proofs.UpdateMeasurable.DataFields
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
public import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.UpdateCells.Coefficient
import IsotropicDrift.Foundations.MeasFields.Integrals
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell mass is a measurable function of the realization (Section 11)

For a measurable family `g : Ω → ℝ^{d}`-realizations, the cell mass `Y_W` is a measurable function
of the parameter: the coefficient `a_n`, the free fill of `p · x` and the residual `f_ν` are
measurable random fields, so the cell solutions have measurable versions
(`hasMeasVersion_dirichlet` on the fixed cube `2W`), and so has the integral
`∫ π_W ∇u_{W,k} · f_ν`; the cell test is a measurable event.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open IsotropicDrift.Proofs.UpdateMeasurable IsotropicDrift.Proofs.UpdateMeasGeometry

namespace IsotropicDrift.Proofs.UpdateMeasMass

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The coefficient `a_n = ρ_n a - h_n` is a random field with a measurable version. -/
theorem hasMeasVersion_coeff {Lam R : ℝ} {m : ℕ} {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hΛ : 1 ≤ Lam)
    (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam m univ] g) :
    HasMeasVersion volume (fun ω x => (st (g ω).1).coeff (g ω).1 x) := by
  refine HasMeasVersion.matrix_iff.2 fun i j => ?_
  have h1 := (measField_state_rho hst le_rfl hrep hg).hasMeasVersion.mul
    (measField_realSpace_a hΛ hg i j).hasMeasVersion
  have h2 := (measField_state_h hst le_rfl hrep hg i j).hasMeasVersion
  exact (h1.sub h2).congr fun ω => Eventually.of_forall fun x => by
    simp [State.coeff, gaugedCoeff, mul_comm]

/-- The gradients of the cell solutions have a measurable version on `2W`. -/
theorem hasMeasVersion_cellGradient {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    {n : ℕ} (hd : 0 < d) {st : Realization d → State d} {R : ℝ}
    (hst : IsLocalState p.Lam (p.S.m n) R st) (hΛ : 1 ≤ p.Lam)
    (hrep : ∀ ω : RealSpace d p.Lam, (st ω.1).fields.IsRepresentative)
    (hadm : ∀ ω : RealSpace d p.Lam, IsAdmissibleHierarchy p.S n (st ω.1).labels)
    (hρ : ∀ ω : RealSpace d p.Lam, ∀ x, 0 < (st ω.1).fields.rho x)
    (hskew : ∀ ω : RealSpace d p.Lam, ∀ x, ((st ω.1).fields.h x).transpose = -(st ω.1).fields.h x)
    {g : Ω → RealSpace d p.Lam} (hg : Measurable[mΩ, realSigmaOn p.Lam (p.S.m n) univ] g)
    (hlist : HasMeasListing fun ω => (st (g ω).1).labels)
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hbor : FillBorelSpec p kit.fillPhi kit.fillL kit.fillLAdj kit.fillComp)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H → ∀ β ∈ H, ∀ β' ∈ H,
      β.generation < β'.generation → cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (xW : Vec d) (hsize : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H →
      8 * uStar H (cube xW (2 * p.rShifted (n + 1))) ≤ 2 * p.rShifted (n + 1))
    (j : Fin d) (u : Ω → Vec d → ℝ) (Du DG : Ω → Vec d → Vec d)
    (hsol : ∀ ω, IsDirichletSolution (cube xW (2 * p.rShifted (n + 1)))
      ((st (g ω).1).coeff (g ω).1) (fun _ => 0) (fun _ => 0)
      (freeFill kit (st (g ω).1).labels xW (2 * p.rShifted (n + 1)) (fun y => y j))
      (DG ω) (u ω) (Du ω)) :
    HasMeasVersion (volume.restrict (cube xW (2 * p.rShifted (n + 1)))) Du := by
  set B := cube xW (2 * p.rShifted (n + 1)) with hB
  have hBo : IsOpen B := Foundations.PoincareForms.isOpen_cube _ _
  have hBb : Bornology.IsBounded B :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW _).isBoundedDomain.isBounded
  have hH0 : 0 < p.rShifted (n + 1) := IsotropicDrift.UpdateConcentration.rShifted_pos p (n + 1)
  have hL : 0 < 2 * p.rShifted (n + 1) := by linarith only [hH0]
  -- the coefficient
  have hA := (hasMeasVersion_coeff hst hΛ hrep hg).restrict B
  -- the free fill and its weak gradient
  have hGfield := measField_freeFill (kit := kit) (N := n) hstand hfill hbor hγ hγ'
    (H := fun ω => (st (g ω).1).labels) hlist (fun ω => hadm (g ω))
    (fun ω => hgap _ (hadm (g ω))) hL (fun ω => hsize _ (hadm (g ω))) j
  have hGv := hGfield.hasMeasVersion.restrict B
  have hDg : HasMeasVersion (volume.restrict B) DG := by
    refine hasMeasVersion_weakGradient hBo hGv (fun ω i => ?_) fun ω => (hsol ω).2.2.1
    have := (hsol ω).2.1 i
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (this.locallyIntegrable (by norm_num))
  choose κ' M' hκ hAc using fun ω : Ω => (UpdateCells.coeff_isBoundedCoercive (g ω).2 hΛ
    (hrep (g ω)) (hρ (g ω)) (hskew (g ω)) hBo hBb).2
  exact (hasMeasVersion_dirichlet hd hBo hBb hA
    (HasMeasVersion.of_deterministic aemeasurable_const)
    (HasMeasVersion.of_deterministic aemeasurable_const) hGv hDg hκ hAc
    (fun ω i => MemLp.zero) (fun ω => MemLp.zero) hsol).2

/-- **The cell mass is a measurable function of the parameter.** -/
theorem exists_measurable_cellMass {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
    {n : ℕ} (hd : 0 < d) {st : Realization d → State d} {R : ℝ}
    (hst : IsLocalState p.Lam (p.S.m n) R st) (hΛ : 1 ≤ p.Lam)
    (hrep : ∀ ω : RealSpace d p.Lam, (st ω.1).fields.IsRepresentative)
    (hadm : ∀ ω : RealSpace d p.Lam, IsAdmissibleHierarchy p.S n (st ω.1).labels)
    (hρ : ∀ ω : RealSpace d p.Lam, ∀ x, 0 < (st ω.1).fields.rho x)
    (hskew : ∀ ω : RealSpace d p.Lam, ∀ x, ((st ω.1).fields.h x).transpose = -(st ω.1).fields.h x)
    {g : Ω → RealSpace d p.Lam} (hg : Measurable[mΩ, realSigmaOn p.Lam (p.S.m n) univ] g)
    (hlist : HasMeasListing fun ω => (st (g ω).1).labels)
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hbor : FillBorelSpec p kit.fillPhi kit.fillL kit.fillLAdj kit.fillComp)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H → ∀ β ∈ H, ∀ β' ∈ H,
      β.generation < β'.generation → cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (xW : Vec d) (hsize : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H →
      8 * uStar H (cube xW (2 * p.rShifted (n + 1))) ≤ 2 * p.rShifted (n + 1))
    (hsolex : ∀ (ω : RealSpace d p.Lam) (j : Fin d),
      ∃ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsCellSolution p kit n (st ω.1) ω.1 xW j u Du)
    {π : Vec d → ℝ} (hπ : PartitionSpec π) (hkit : kit.partition = π) (ν : ℕ)
    (Pm : Realization d → Set (Vec d)) (f : Realization d → Vec d → Vec d)
    (hf : MeasVecField (fun ω x => f (g ω).1 x))
    (hmask : MeasurableSet {ω : Ω | Disjoint (cube xW (2 * p.rShifted (n + 1))) (Pm (g ω).1)}) :
    ∃ Yh : Ω → Vec d, (∀ ω, IsCellMass p kit n ν (Pm (g ω).1) (st (g ω).1) (g ω).1
      (f (g ω).1) xW (Yh ω)) ∧ Measurable Yh := by
  classical
  set B := cube xW (2 * p.rShifted (n + 1)) with hB
  have hBo : IsOpen B := Foundations.PoincareForms.isOpen_cube _ _
  have hBm : MeasurableSet B := hBo.measurableSet
  have hH0 : 0 < p.rShifted (n + 1) := IsotropicDrift.UpdateConcentration.rShifted_pos p (n + 1)
  choose u Du hsol using fun (ω : Ω) (j : Fin d) => hsolex (g ω) j
  choose DG hDG using fun (ω : Ω) (j : Fin d) => (hsol ω j : ∃ DG, _)
  have hDu : ∀ j, HasMeasVersion (volume.restrict B) (fun ω => Du ω j) := fun j =>
    hasMeasVersion_cellGradient (κ := κ) hd hst hΛ hrep hadm hρ hskew hg hlist hstand hfill hbor
      hγ hγ' hgap xW hsize j (fun ω => u ω j) (fun ω => Du ω j) (fun ω => DG ω j) (hDG · j)
  let H := p.rShifted (n + 1)
  let Yc : Ω → Fin d → ℝ := fun ω j =>
    ∫ x in B, kit.partition (H⁻¹ • (x - xW)) * vecDot (Du ω j x) (f (g ω).1 x)
  have hπc : Continuous fun x : Vec d => kit.partition (H⁻¹ • (x - xW)) := by
    rw [hkit]
    exact hπ.1.continuous.comp (by fun_prop)
  have hYc : ∀ j, Measurable fun ω => Yc ω j := fun j => by
    have h1 : HasMeasVersion (volume.restrict B) (fun (_ : Ω) (x : Vec d) =>
        kit.partition (H⁻¹ • (x - xW))) := HasMeasVersion.of_deterministic hπc.aemeasurable
    have h2 : HasMeasVersion (volume.restrict B)
        (fun ω x => vecDot (Du ω j x) (f (g ω).1 x)) :=
      (hDu j).vecDot (hf.hasMeasVersion.restrict B)
    exact (h1.mul h2).measurable_integral
  have hnorm : Measurable fun ω => vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν))
      (f (g ω).1) := by
    unfold vecAvgLpNorm avgLpNorm
    have h := hf.hasMeasVersion.vecEuclideanNorm.mono_ac (ν :=
      (volume (eBall xW (3 * substepScale p n ν)))⁻¹ • volume.restrict (eBall xW (3 * substepScale p n ν)))
      (Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict)
    exact h.measurable_eLpNorm _
  let T : Set Ω := {ω | Disjoint B (Pm (g ω).1) ∧
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) (f (g ω).1) ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν)}
  have hT : MeasurableSet T :=
    hmask.inter (measurableSet_le (hnorm.const_mul _) measurable_const)
  refine ⟨fun ω => if ω ∈ T then Yc ω else 0, fun ω => ?_, ?_⟩
  · have hvan : ∀ j, ∀ x, x ∉ B →
        kit.partition (H⁻¹ • (x - xW)) * vecDot (Du ω j x) (f (g ω).1 x) = 0 := by
      intro j x hx
      by_cases h0 : kit.partition (H⁻¹ • (x - xW)) = 0
      · rw [h0, zero_mul]
      · rw [hkit] at h0
        exact (hx (UpdateD.partition_support hπ hH0 xW x h0)).elim
    by_cases hω : ω ∈ T
    · simp only [hω, ite_true]
      refine ⟨fun hn => (hn hω).elim, fun _ j => ⟨u ω j, Du ω j, hsol ω j, ?_⟩⟩
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hvan j))
    · simp only [hω, ite_false]
      exact ⟨fun _ => rfl, fun hn => (hω hn).elim⟩
  · exact Measurable.ite hT (Measurable.of_eval hYc) measurable_const

end IsotropicDrift.Proofs.UpdateMeasMass

end

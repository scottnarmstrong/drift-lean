/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.UpdatePartition.CurrentDivergence
import IsotropicDrift.Foundations.UpdatePartition.CurrentPointwise
import IsotropicDrift.Foundations.UpdatePartition.PartitionCoefficient
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Foundations.UpdatePartition.WeightedBounds
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# K3: current, skew field and update gradient

The full-current and convolution bounds are those in Section 11,
for the objects of Section 11. The gradient estimate is an a.e.
statement for the arbitrary weak partition gradients.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

private theorem memLp_of_scale_avgLpNorm_le {x : Vec d} {S : ℝ}
    {e : ℝ≥0∞} {f : Vec d → ℝ}
    {B : ℝ} (h : avgLpNorm e (eBall x S) f ≤ ENNReal.ofReal B) :
    MemLp f e (volume.restrict (eBall x S)) := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (volume_eBall_ne_top x S)] at hn
  have hv : (volume (eBall x S))⁻¹ ^ (1 / e).toReal ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.inv_pos.mpr (volume_eBall_ne_top x S))
      ENNReal.toReal_nonneg).ne'
  exact lt_top_iff_ne_top.mpr fun ht => hn (by rw [ht, ENNReal.mul_top hv])

private theorem divided_scale_bound {S B : ℝ} (hS : 0 < S) {a : ℝ≥0∞}
    (h : ENNReal.ofReal S * a ≤ ENNReal.ofReal B) :
    a ≤ ENNReal.ofReal (B / S) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hS).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hS.le, mul_comm S, div_mul_cancel₀ _ hS.ne']
  exact h

/-- K3, Section 11, with the coefficient bound on the derivative
support from the paper used only for the a.e. update-gradient estimate. The
constant is chosen before the hierarchy scales and all substep data. -/
theorem update_current_skew_gradient_bounds_of_coeff_bound (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      let J := jNu p kit dat n σ Pm st ω ν
      let b := C E.cCap * (1 + (n : ℝ)) * M
      kit.mollifier = κ.mollifier →
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        ContinuousOn (dat.phi ν z) B ∧
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      IsWeakDivergence J (dat.divJ ν) →
      (∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal b) ∧
      (∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ b) ∧
      ((∀ᵐ x ∂volume, (∃ z, dat.deta ν z x ≠ 0) → OpNormLe (trialCoeff σ Pm st ω x) 2) →
        ∀ᵐ x ∂volume, S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ b) := by
  classical
  by_cases href : ∃ ref : Kit d, ref.mollifier = κ.mollifier
  swap
  · refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
    apply forHierarchyScales_of_threshold 0
    intro K hK α hα hdα
    exact ⟨0, fun _ _ _ _ _ kit _ _ _ _ _ _ _ hm => (href ⟨kit, hm⟩).elim⟩
  obtain ⟨ref, hRef⟩ := href
  have hΦ : MollifierSpec ref.mollifier := hRef ▸ κ.mollifier_spec
  obtain ⟨A, hA, hTrial⟩ := trial_jQ_scaled_avgLpNorm_le hd κ
  obtain ⟨B, hB, hWeighted⟩ := partition_scaled_current_div_bounds hd
  obtain ⟨D, hD, hCoeffTerm⟩ := partition_coefficient_term_le hd
  obtain ⟨H, hH, hConvol⟩ := exists_update_pointwise_of_local_bounds hd ref hΦ
  let C (a : ℝ) : ℝ := (1 + 2 * H) * (B * A a) + D * a
  refine ⟨C, fun a ha => add_nonneg
    (mul_nonneg (by positivity) (mul_nonneg hB (hA a ha))) (mul_nonneg hD ha.le), ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hTrial
    (ForHierarchyScales.and (divJ_ae_eq_partition_sum hd κ)
    (ForHierarchyScales.and hWeighted hCoeffTerm)))
  intro K α T ⟨hTrial, hDivEq, hWeighted, hCoeffTerm⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hMoll hLift hStanding hHierarchy hDLam hDEta hData hWeak
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
  let J := jNu p kit dat n σ Pm st ω ν
  let f := dat.divJ ν
  let N := (1 + (n : ℝ)) * M
  let b := A E.cCap * (1 + (n : ℝ)) * M
  let F := B * b
  let P := C E.cCap * (1 + (n : ℝ)) * M
  let e : ℝ≥0∞ := (2 * d : ℕ)
  have hS : 0 < S := by unfold S substepScale ScaleParameters.r; positivity
  have hr (k : ℕ) : 0 < T.r k := by unfold ScaleParameters.r; positivity
  have hL : 0 < T.bigL n := div_pos (hr _) (hr _)
  have heps : 0 < T.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (Real.rpow_nonneg hL.le _) heps.le)
    (Real.rpow_nonneg hL.le _)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (hA E.cCap E.cCap_pos) (by linarith only [hn])) hM
  have hF : 0 ≤ F := mul_nonneg hB hb
  have hcap : capThreshold p n = E.cCap * M := by unfold capThreshold M p; dsimp only; ring
  have hP : P = F + (D * E.cCap * N + 2 * H * F) := by
    unfold P C F b N
    ring
  have herror : D * capThreshold p n + 2 * H * F ≤ P := by
    calc
      _ ≤ D * E.cCap * N + 2 * H * F := by
        apply add_le_add_left
        rw [hcap, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hD
        apply mul_le_mul_of_nonneg_left _ E.cCap_pos.le
        exact le_mul_of_one_le_left hM (by linarith only [hn])
      _ ≤ P := by
        rw [hP]
        exact le_add_of_nonneg_left hF
  have hP₀ : F ≤ P := by
    rw [hP]
    have hN : 0 ≤ N := mul_nonneg (by linarith only [hn]) hM
    exact le_add_of_nonneg_right (add_nonneg
      (mul_nonneg (mul_nonneg hD E.cCap_pos.le) hN) (mul_nonneg (by positivity) hF))
  have hP₁ : H * F ≤ P := by
    apply le_trans _ herror
    rw [hcap]
    have hbase := mul_nonneg hD (mul_nonneg E.cCap_pos.le hM)
    have hconv := mul_nonneg hH hF
    linarith only [hbase, hconv]
  have hNorm (z : Fin d → ℤ) := hTrial E η Λ kit dat n σ Pm st ω ν z hLift hStanding
    hHierarchy hDLam (hData z).1 (hData z).2.1 (hData z).2.2
  have hDiv := hDivEq E η Λ kit dat n σ Pm st ω ν hLift hStanding hHierarchy hDLam hDEta
    (fun z => (hData z).2) (fun z => (hNorm z).1) hWeak
  have hLoc := hWeighted E η Λ kit dat n σ Pm st ω ν b hHierarchy hDEta
    (fun z => (hNorm z).2) hWeak hDiv
  have hPoint (x : Vec d) :
      matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ H * F ∧
      vecEuclideanNorm (fun i => ∫ y, mollifierScaled kit.mollifier S (x - y) * J y i) ≤ H * (F / S) ∧
      vecEuclideanNorm (fun i => ∫ y, dGammaS kit S (x - y) i * f y) ≤ H * (F / S) := by
    have hJ : vecAvgLpNorm e (eBall x S) J ≤ ENNReal.ofReal (F / S) :=
      divided_scale_bound hS (hLoc x).1
    have hf : avgLpNorm e (eBall x S) f ≤ ENNReal.ofReal (F / S ^ 2) := by
      apply divided_scale_bound (sq_pos_of_pos hS)
      rw [ENNReal.ofReal_pow hS.le]
      exact (hLoc x).2
    have hmemF := memLp_of_scale_avgLpNorm_le hf
    have hmemJ : VecMemLp e (eBall x S) J := by
      intro i
      have hm := (continuous_apply i).comp_aestronglyMeasurable hWeak.1.aestronglyMeasurable
      apply memLp_of_scale_avgLpNorm_le
      refine le_trans ?_ hJ
      exact eLpNorm_mono_real (hm.restrict.mono_ac Measure.smul_absolutelyContinuous) fun y => by
          rw [Real.norm_eq_abs]
          exact abs_apply_le_vecEuclideanNorm _ _
    have hpoint := hConvol kit (hMoll.trans hRef.symm) p dat n σ Pm st ω ν x
      (F / S) (F / S ^ 2) (div_nonneg hF hS.le) (div_nonneg hF (sq_nonneg _)) hmemJ hmemF hJ hf
    obtain ⟨hj, hm, hg⟩ := hpoint
    have h1 : H * S * (F / S) = H * F := by field_simp
    have h2 : H * S * (F / S ^ 2) = H * (F / S) := by field_simp
    exact ⟨hj.trans_eq h1, hm, hg.trans_eq h2⟩
  refine ⟨fun x => (hLoc x).1.trans (ENNReal.ofReal_le_ofReal hP₀),
    fun x => (hPoint x).1.trans hP₁, fun hc => ?_⟩
  have hC := hCoeffTerm E η Λ dat n σ Pm st ω ν hHierarchy hDEta
    (fun z => (hData z).1) hc
  filter_upwards [hC] with x hx
  let u := matTVec (trialCoeff σ Pm st ω x)
    (∑ᶠ z : Fin d → ℤ, trialPhi p dat n σ Pm st ω ν z x • dat.deta ν z x)
  let v : Vec d := fun i => ∫ y, mollifierScaled kit.mollifier S (x - y) * J y i
  let w : Vec d := fun i => ∫ y, dGammaS kit S (x - y) i * f y
  have hv : S * vecEuclideanNorm v ≤ H * F := by
    refine (mul_le_mul_of_nonneg_left (hPoint x).2.1 hS.le).trans_eq ?_
    field_simp
  have hw : S * vecEuclideanNorm w ≤ H * F := by
    refine (mul_le_mul_of_nonneg_left (hPoint x).2.2 hS.le).trans_eq ?_
    field_simp
  change S * vecEuclideanNorm (u + v - w) ≤ P
  calc
    _ ≤ S * (vecEuclideanNorm u + vecEuclideanNorm v + vecEuclideanNorm w) := by
      apply mul_le_mul_of_nonneg_left _ hS.le
      rw [sub_eq_add_neg]
      exact (vecEuclideanNorm_add_le _ _).trans
        (by rw [vecEuclideanNorm_neg]; exact add_le_add_left (vecEuclideanNorm_add_le _ _) _)
    _ = S * vecEuclideanNorm u + S * vecEuclideanNorm v + S * vecEuclideanNorm w := by ring
    _ ≤ D * capThreshold p n + H * F + H * F := add_le_add (add_le_add hx hv) hw
    _ = D * capThreshold p n + 2 * H * F := by ring
    _ ≤ _ := herror

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.SweepInstall.Cutoff
import IsotropicDrift.Proofs.UpdateLinear.CoeffBound
import IsotropicDrift.Foundations.SweepCore.Solenoidal
import PDEFoundation.Geometry.EuclideanBall.Topology
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# The current `𝐉_γ` is in `L^{2d}(B')` and divergence free (Section 13)

For a witness `w` of `d.install` for `γ`, the current `𝐉_γ = (a'_t)ᵗ ∇u + u θ_γ e'_t` is in `L^{2d}` of
every compact set of `W_γ` (`u ∈ W^{1,2d}_loc(W_γ)` continuous, `θ_γ ∈ [0,1]`, `a'_t` locally bounded,
`e'_t ∈ L^{2d}_loc`), and `∇·𝐉_γ = 0` in `W_γ` by the unit equation.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem memLp_mul_bounded {μ : Measure (Vec d)} {p : ℝ≥0∞} {f g : Vec d → ℝ}
    (hg : MemLp g p μ) (hf : AEStronglyMeasurable f μ) (M : ℝ) (hb : ∀ᵐ x ∂μ, |f x| ≤ M) :
    MemLp (fun x => f x * g x) p μ := by
  refine hg.of_le_mul (c := M) (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private theorem isClosed_closedEBall' (x : Vec d) (r : ℝ) : IsClosed (closedEBall x r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem isCompact_closedEBall' (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (closedEBall x r) := by
  have : closedEBall x r = euclideanClosedBall x r :=
    Set.ext fun _ => (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).symm
  rw [this]
  exact isCompact_euclideanClosedBall x hr

/-- The cutoff-type factor `θ_γ` is continuous with values in `[0,1]`. -/
theorem theta_continuous_mem_Icc (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    (hfin : γ.ancestry.Finite) (hpos : ∀ α ∈ γ.ancestry, 0 ≤ α.radius) :
    Continuous (c.theta n γ) ∧ ∀ x, c.theta n γ x ∈ Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨s, hs⟩ := hfin.exists_finset_coe
  have hφc (α : CandBall d) : Continuous (c.phi n α) := by
    unfold RepairCtx.phi
    exact continuous_const.min
      ((((continuous_const.sub (distN_continuous c n α.center))).max continuous_const).div_const _)
  have hφ (α : CandBall d) (hα : α ∈ γ.ancestry) (x : Vec d) : c.phi n α x ∈ Icc (0 : ℝ) 1 := by
    unfold RepairCtx.phi
    have hden : 0 ≤ 0.42 * (cRad d * α.radius) := by
      have : 0 ≤ cRad d := by unfold cRad; positivity
      have := hpos α hα
      positivity
    exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hden), min_le_left _ _⟩
  have hprod : c.theta n γ = fun x => 1 - ∏ α ∈ s, (1 - c.phi n α x) := by
    funext x
    unfold RepairCtx.theta
    rw [← hs, finprod_mem_coe_finset]
  rw [hprod]
  refine ⟨continuous_const.sub (continuous_finsetProd _ fun α _ => continuous_const.sub (hφc α)),
    fun x => ⟨?_, ?_⟩⟩
  · have : ∏ α ∈ s, (1 - c.phi n α x) ≤ 1 :=
      Finset.prod_le_one₀ (fun α hα => sub_nonneg.mpr (hφ α (by rw [← hs]; exact hα) x).2)
        (fun α hα => sub_le_self _ (hφ α (by rw [← hs]; exact hα) x).1)
    linarith only [this]
  · have : 0 ≤ ∏ α ∈ s, (1 - c.phi n α x) :=
      Finset.prod_nonneg fun α hα => sub_nonneg.mpr (hφ α (by rw [← hs]; exact hα) x).2
    linarith only [this]

private theorem entry_bound (c : RepairCtx d) (hΛ : 1 ≤ c.p.Lam) (hω : InRealizationSpace c.p.Lam c.ω) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, |c.ω.a x i j| ≤ c.p.Lam := by
  filter_upwards [hω.2.1] with x hx i j
  exact abs_entry_le_of_isElliptic
    ⟨zero_lt_one, hΛ, fun ξ => by rw [one_mul]; exact (hx ξ).1, fun ξ => (hx ξ).2⟩ i j

private theorem aestronglyMeasurable_entry (c : RepairCtx d) (hω : InRealizationSpace c.p.Lam c.ω)
    (i j : Fin d) : AEStronglyMeasurable (fun x => c.ω.a x i j) volume :=
  (continuous_apply j).comp_aestronglyMeasurable
    ((continuous_apply i).comp_aestronglyMeasurable hω.1)

/-- `𝐉_γ ∈ L^{2d}(K)` for every compact `K ⊆ B̄_{1.8 R}(x_γ)`. -/
theorem current_memLp (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d)
    (hΛ : 1 ≤ c.p.Lam) (hω : InRealizationSpace c.p.Lam c.ω) (hrep : (c.upd n).IsRepresentative)
    (hw : c.IsWitness n γ w) (hγ : 0 < γ.radius)
    (hfin : γ.ancestry.Finite) (hpos : ∀ α ∈ γ.ancestry, 0 ≤ α.radius) :
    VecMemLp (2 * d : ℕ) (eBall γ.center (1.8 * γ.radius)) (c.current n γ w) := by
  classical
  set K := closedEBall γ.center (1.8 * γ.radius) with hKdef
  have hKc : IsCompact K := isCompact_closedEBall' _ (by positivity)
  have hKm : MeasurableSet K := (isClosed_closedEBall' _ _).measurableSet
  have hKU : K ⊆ repairBall γ := by
    intro x hx
    change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
    have : vecEuclideanNorm (x - γ.center) ≤ 1.8 * γ.radius := hx
    linarith only [this, hγ]
  have hSK : eBall γ.center (1.8 * γ.radius) ⊆ K := fun x hx => (show _ < _ from hx).le
  have hmono : volume.restrict (eBall γ.center (1.8 * γ.radius)) ≤ volume.restrict K :=
    Measure.restrict_mono hSK le_rfl
  suffices h : VecMemLp (2 * d : ℕ) K (c.current n γ w) from fun i => (h i).mono_measure hmono
  intro i
  -- the pieces
  have hdu : ∀ j, MemLp (fun x => w.du x j) (2 * d : ℕ) (volume.restrict K) :=
    fun j => hw.2.2.1.2.2 K hKc hKU j
  obtain ⟨hmeasA, M, hMa⟩ := coeff_measurable_bounded hΛ hω hrep hKc.isBounded
  have hMa' : ∀ᵐ x ∂(volume.restrict K), ∀ i j,
      |gaugedCoeff c.ω.a (c.upd n).rho (c.upd n).h x i j| ≤ M := by
    filter_upwards [ae_restrict_of_ae hMa, ae_restrict_mem hKm] with x h1 h2 using h1 h2
  have hterm1 : MemLp (fun x => matVecMul (c.aNew n x).transpose (w.du x) i) (2 * d : ℕ)
      (volume.restrict K) := by
    have := memLp_finsetSum (s := Finset.univ) (μ := volume.restrict K) (p := (2 * d : ℕ))
      (f := fun (j : Fin d) (x : Vec d) => gaugedCoeff c.ω.a (c.upd n).rho (c.upd n).h x j i *
        w.du x j) (fun j _ => memLp_mul_bounded (hdu j)
        ((hmeasA j i).mono_measure Measure.restrict_le_self) M (by
          filter_upwards [hMa'] with x hx using hx j i))
    simpa only [matVecMul, Matrix.transpose_apply, RepairCtx.aNew] using this
  obtain ⟨hdrho, hdh⟩ := hrep.2.2.2.2 K hKc.isBounded
  have hAbd : ∀ᵐ x ∂(volume.restrict K), ∀ i j, |c.ω.a x i j| ≤ c.p.Lam :=
    ae_restrict_of_ae (entry_bound c hΛ hω)
  have hA : MemLp (fun x => matVecMul (c.ω.a x).transpose ((c.upd n).drho x) i) (2 * d : ℕ)
      (volume.restrict K) := by
    have := memLp_finsetSum (s := Finset.univ) (μ := volume.restrict K) (p := (2 * d : ℕ))
      (f := fun (j : Fin d) (x : Vec d) => c.ω.a x j i * (c.upd n).drho x j)
      (fun j _ => memLp_mul_bounded (hdrho j)
        ((aestronglyMeasurable_entry c hω j i).mono_measure Measure.restrict_le_self) c.p.Lam (by
          filter_upwards [hAbd] with x hx using hx j i))
    simpa only [matVecMul, Matrix.transpose_apply] using this
  obtain ⟨Mρ, hMρ⟩ := hKc.exists_bound_of_continuousOn hrep.1.continuousOn
  have hB : MemLp (fun x => (c.upd n).rho x * c.ω.b (c.p.S.m (n + 1)) x i) (2 * d : ℕ)
      (volume.restrict K) :=
    memLp_mul_bounded (hω.2.2 (c.p.S.m (n + 1)) K hKc i)
      hrep.1.aestronglyMeasurable Mρ (by
        filter_upwards [ae_restrict_mem hKm] with x hx
        simpa only [Real.norm_eq_abs] using hMρ x hx)
  have hC : MemLp (fun x => ∑ k, (c.upd n).dh k i x k) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum (s := Finset.univ) (μ := volume.restrict K) (p := (2 * d : ℕ))
      (f := fun (k : Fin d) (x : Vec d) => (c.upd n).dh k i x k) (fun k _ => hdh k i k)
  have heN : MemLp (fun x => c.eNew n x i) (2 * d : ℕ) (volume.restrict K) := by
    have := (hA.add hB).sub hC
    have heq : (fun x => c.eNew n x i) = ((fun x => matVecMul (c.ω.a x).transpose
        ((c.upd n).drho x) i) + fun x => (c.upd n).rho x * c.ω.b (c.p.S.m (n + 1)) x i) -
        fun x => ∑ k, (c.upd n).dh k i x k := by
      funext x
      simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift, Pi.sub_apply, Pi.add_apply]
    rw [heq]
    exact this
  obtain ⟨Mu, hMu⟩ := hKc.exists_bound_of_continuousOn (hw.2.1.mono hKU)
  obtain ⟨hθc, hθ⟩ := theta_continuous_mem_Icc c n γ hfin hpos
  have huθ : MemLp (fun x => (w.u x * c.theta n γ x) * c.eNew n x i) (2 * d : ℕ)
      (volume.restrict K) := by
    refine memLp_mul_bounded heN ?_ Mu ?_
    · exact ((hw.2.1.mono hKU).aestronglyMeasurable hKm).mul hθc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hKm] with x hx
      have h1 := hMu x hx
      rw [Real.norm_eq_abs] at h1
      rw [abs_mul, abs_of_nonneg (hθ x).1]
      calc |w.u x| * c.theta n γ x ≤ |w.u x| * 1 :=
            mul_le_mul_of_nonneg_left (hθ x).2 (abs_nonneg _)
        _ ≤ Mu := by linarith only [h1]
  have := hterm1.add huθ
  have heq : (fun x => c.current n γ w x i) = (fun x => matVecMul (c.aNew n x).transpose
      (w.du x) i) + fun x => (w.u x * c.theta n γ x) * c.eNew n x i := by
    funext x
    simp only [RepairCtx.current, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact this

/-- `∇·𝐉_γ = 0` in `B_{1.8 R}(x_γ)` (Section 13, from the unit equation `e.unit` tested in `W_γ`). -/
theorem current_isDivFreeOn (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d)
    (hd : 0 < d) (hΛ : 1 ≤ c.p.Lam) (hω : InRealizationSpace c.p.Lam c.ω)
    (hrep : (c.upd n).IsRepresentative) (hw : c.IsWitness n γ w) (hγ : 0 < γ.radius)
    (hfin : γ.ancestry.Finite) (hpos : ∀ α ∈ γ.ancestry, 0 ≤ α.radius) :
    IsDivFreeOn (eBall γ.center (1.8 * γ.radius)) (c.current n γ w) := by
  have hBU : eBall γ.center (1.8 * γ.radius) ⊆ repairBall γ := by
    intro x hx
    change vecEuclideanNorm (x - γ.center) < 2 * γ.radius
    have : vecEuclideanNorm (x - γ.center) < 1.8 * γ.radius := hx
    linarith only [this, hγ]
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  refine ⟨Foundations.SweepCore.locallyIntegrableOn_of_vecMemLp hp (current_memLp c n γ w hΛ hω hrep hw hγ hfin hpos),
    fun φ hφ hφc hφs => ?_⟩
  have hint := (hw.1.2 ⟨φ, hφ, hφc, hφs.trans hBU⟩).2
  have hV : MeasurableSet (repairBall γ) := by
    have : repairBall γ = (fun y => vecEuclideanNorm (y - γ.center)) ⁻¹' Iio (2 * γ.radius) := rfl
    rw [this]
    exact (isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).measurableSet
  have hsub : ∫ x in repairBall γ, vecDot (c.current n γ w x) (fun i => fderiv ℝ φ x (basisVec i)) =
      ∫ x in eBall γ.center (1.8 * γ.radius),
        vecDot (c.current n γ w x) (fun i => fderiv ℝ φ x (basisVec i)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hBU
    intro x hx
    have hzero : fderiv ℝ φ x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun ht => hx.2 (hφs ht))
    simp only [vecDot, hzero, zero_apply, mul_zero, Finset.sum_const_zero]
  rw [← hsub]
  exact hint

end IsotropicDrift.Construction

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.InstallAssembly.Disjoint
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.InstallI.Cutoff

/-!
# Measurability of the installed correction fields

The norms `|g_γ - 1| + |h^add_γ|` and `|𝐫_γ|` are a.e. strongly measurable: `u_γ` is continuous
on the repair ball, `ζ_γ` is continuous, and `𝐏_γ`, `∇ζ_γ` and `a'_t` are a.e. strongly
measurable (`L^{2d}` on the balls, `L^∞`, resp. a measurable coefficient and continuous fields).
These are needed because `eLpNorm` and `avgLpNorm` of a function that is not a.e. strongly
measurable are `∞`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A matrix-valued function with a.e. strongly measurable entries is a.e. strongly measurable. -/
theorem instAsm_aesm_mat {μ : Measure (Vec d)} {M : Vec d → Mat d}
    (h : ∀ i j, AEStronglyMeasurable (fun x => M x i j) μ) : AEStronglyMeasurable M μ := by
  have h1 : ∀ i, AEMeasurable (fun x => fun j => M x i j) μ := fun i =>
    aemeasurable_pi_iff.mpr fun j => (h i j).aemeasurable
  have h2 : AEMeasurable (fun x => fun i => fun j => M x i j) μ := aemeasurable_pi_iff.mpr h1
  exact h2.aestronglyMeasurable

/-- A vector-valued function with a.e. strongly measurable entries is a.e. strongly measurable. -/
theorem instAsm_aesm_vec {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (h : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) : AEStronglyMeasurable F μ := by
  have h1 : AEMeasurable (fun x => fun i => F x i) μ :=
    aemeasurable_pi_iff.mpr fun i => (h i).aemeasurable
  exact h1.aestronglyMeasurable

/-- The entries of a matrix-valued a.e. strongly measurable function are. -/
theorem instAsm_aesm_entry {μ : Measure (Vec d)} {M : Vec d → Mat d}
    (h : AEStronglyMeasurable M μ) (i j : Fin d) : AEStronglyMeasurable (fun x => M x i j) μ :=
  (show Continuous (fun A : Mat d => A i j) from
    (continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable h

/-- The entries of a vector-valued a.e. strongly measurable function are. -/
theorem instAsm_aesm_comp {μ : Measure (Vec d)} {F : Vec d → Vec d}
    (h : AEStronglyMeasurable F μ) (i : Fin d) : AEStronglyMeasurable (fun x => F x i) μ :=
  (continuous_apply i).comp_aestronglyMeasurable h

/-- `x ↦ Mᵀ(x) D(x)` is a.e. strongly measurable. -/
theorem instAsm_aesm_transpose_mulVec {μ : Measure (Vec d)} {M : Vec d → Mat d}
    {D : Vec d → Vec d} (hM : AEStronglyMeasurable M μ) (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun x => matVecMul (M x).transpose (D x)) μ := by
  refine instAsm_aesm_vec fun i => ?_
  simp only [matVecMul_apply, Matrix.transpose_apply]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (instAsm_aesm_entry hM j i).mul (instAsm_aesm_comp hD j)

private theorem instAsm_isOpen_repairBall (γ : GroupBall d) : IsOpen (repairBall γ) := by
  have : repairBall γ = (fun y => vecEuclideanNorm (y - γ.center)) ⁻¹' Iio (2 * γ.radius) := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

private theorem instAsm_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) := by
  have : eBall z r = (fun y => vecEuclideanNorm (y - z)) ⁻¹' Iio r := rfl
  rw [this]
  exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))

/-- `g_γ` is a.e. strongly measurable. -/
theorem instAsm_gGroup_aesm (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (w : InstallWitness d)
    (hu : ContinuousOn w.u (repairBall γ)) :
    AEStronglyMeasurable (c.gGroup n γ w) (volume : Measure (Vec d)) := by
  classical
  have hs : MeasurableSet (repairBall γ) := (instAsm_isOpen_repairBall γ).measurableSet
  have e : c.gGroup n γ w = (repairBall γ).piecewise (fun x => 1 + c.zeta n γ x * (w.u x - 1))
      (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ repairBall γ
    · simp only [RepairCtx.gGroup, hx, ↓reduceIte, Set.piecewise_eq_of_mem]
    · simp only [RepairCtx.gGroup, hx, ↓reduceIte, Set.piecewise_eq_of_notMem, not_false_eq_true]
  rw [e, AEStronglyMeasurable.piecewise_iff hs]
  refine ⟨?_, aestronglyMeasurable_const⟩
  refine ContinuousOn.aestronglyMeasurable ?_ hs
  exact continuousOn_const.add (((c.continuous_zeta n γ).continuousOn).mul
    (hu.sub continuousOn_const))

/-- `h^add_γ` is a.e. strongly measurable, given that `𝐏_γ` is on the ball. -/
theorem instAsm_haddGroup_aesm (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d)
    (hP : AEStronglyMeasurable (c.pGroup kit n γ w)
      (volume.restrict (eBall γ.center (1.50 * γ.radius)))) :
    AEStronglyMeasurable (c.haddGroup kit n γ w) (volume : Measure (Vec d)) := by
  classical
  have hs : MeasurableSet (eBall γ.center (1.50 * γ.radius)) :=
    (instAsm_isOpen_eBall _ _).measurableSet
  have e : c.haddGroup kit n γ w = (eBall γ.center (1.50 * γ.radius)).indicator
      (fun x => c.zeta n γ x • c.pGroup kit n γ w x) := by
    funext x
    by_cases hx : x ∈ eBall γ.center (1.50 * γ.radius)
    · simp only [RepairCtx.haddGroup, hx, ↓reduceIte, Set.indicator_of_mem]
    · simp only [RepairCtx.haddGroup, hx, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true]
  rw [e, aestronglyMeasurable_indicator_iff hs]
  exact ((c.continuous_zeta n γ).aestronglyMeasurable).smul hP

/-- `𝐫_γ` is a.e. strongly measurable. -/
theorem instAsm_rGroup_aesm (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d) (hR : 0 ≤ γ.radius) (hu : ContinuousOn w.u (repairBall γ))
    (hA : AEStronglyMeasurable (c.aNew n) (volume : Measure (Vec d)))
    (hD : AEStronglyMeasurable w.dzeta (volume : Measure (Vec d)))
    (hP : AEStronglyMeasurable (c.pGroup kit n γ w)
      (volume.restrict (eBall γ.center (1.50 * γ.radius)))) :
    AEStronglyMeasurable (c.rGroup kit n γ w) (volume : Measure (Vec d)) := by
  classical
  have hs : MeasurableSet (eBall γ.center (1.50 * γ.radius)) :=
    (instAsm_isOpen_eBall _ _).measurableSet
  have e : c.rGroup kit n γ w = (eBall γ.center (1.50 * γ.radius)).indicator
      (fun x => (w.u x - 1) • matVecMul (c.aNew n x).transpose (w.dzeta x) -
        matVecMul (c.pGroup kit n γ w x).transpose (w.dzeta x)) := by
    funext x
    by_cases hx : x ∈ eBall γ.center (1.50 * γ.radius)
    · simp only [RepairCtx.rGroup, hx, ↓reduceIte, Set.indicator_of_mem]
    · simp only [RepairCtx.rGroup, hx, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true]
  rw [e, aestronglyMeasurable_indicator_iff hs]
  have hsub : eBall γ.center (1.50 * γ.radius) ⊆ repairBall γ := by
    intro y hy
    refine lt_of_lt_of_le (show vecEuclideanNorm (y - γ.center) < 1.50 * γ.radius from hy) ?_
    linarith only [hR]
  have h1 : AEStronglyMeasurable (fun x => w.u x - 1)
      (volume.restrict (eBall γ.center (1.50 * γ.radius))) :=
    ContinuousOn.aestronglyMeasurable ((hu.mono hsub).sub continuousOn_const) hs
  refine (h1.smul (instAsm_aesm_transpose_mulVec (hA.mono_measure Measure.restrict_le_self)
    (hD.mono_measure Measure.restrict_le_self))).sub ?_
  exact instAsm_aesm_transpose_mulVec hP (hD.mono_measure Measure.restrict_le_self)

/-- A function that equals, on each of countably many disjoint-or-not sets covering `s`, a.e.
strongly measurable functions, and a constant off `s`, is a.e. strongly measurable. -/
theorem instAsm_aesm_of_cover {ι : Type*} [Countable ι] (S : ι → Set (Vec d))
    (hS : ∀ i, MeasurableSet (S i)) {f : Vec d → ℝ} (g : ι → Vec d → ℝ)
    (hg : ∀ i, AEStronglyMeasurable (g i) (volume : Measure (Vec d)))
    (hfg : ∀ i, ∀ x ∈ S i, f x = g i x) (hf0 : ∀ x, (∀ i, x ∉ S i) → f x = 0) :
    AEStronglyMeasurable f (volume : Measure (Vec d)) := by
  have hunion : (⋃ i, S i) ∪ (⋃ i, S i)ᶜ = Set.univ := Set.union_compl_self _
  have hmeas : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have h1 : AEStronglyMeasurable f (volume.restrict (⋃ i, S i)) := by
    refine AEStronglyMeasurable.iUnion fun i => ?_
    refine ((hg i).mono_measure Measure.restrict_le_self).congr ?_
    exact (ae_restrict_of_forall_mem (hS i) fun x hx => (hfg i x hx).symm)
  have h2 : AEStronglyMeasurable f (volume.restrict (⋃ i, S i)ᶜ) := by
    refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
    refine ae_restrict_of_forall_mem hmeas.compl fun x hx => ?_
    exact (hf0 x fun i hi => hx (mem_iUnion.mpr ⟨i, hi⟩)).symm
  have := aestronglyMeasurable_union_iff.mpr ⟨h1, h2⟩
  rwa [hunion, Measure.restrict_univ] at this

/-- `|Σ_γ 𝐫_γ|` is a.e. strongly measurable. -/
theorem instAsm_rAll_aesm (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (hrg : ∀ γ ∈ c.admitted n, AEStronglyMeasurable (c.rGroup kit n γ (w γ))
      (volume : Measure (Vec d))) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (c.rAll kit n w x))
      (volume : Measure (Vec d)) := by
  have hcnt := instAsm_admitted_countable c n hR
  have : Countable ↥(c.admitted n) := hcnt.to_subtype
  refine instAsm_aesm_of_cover (fun γ : ↥(c.admitted n) => repairBall γ.1)
    (fun γ => (instAsm_isOpen_repairBall γ.1).measurableSet)
    (fun γ => fun x => vecEuclideanNorm (c.rGroup kit n γ.1 (w γ.1) x))
    (fun γ => continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hrg γ.1 γ.2))
    (fun γ x hx => ?_) (fun x hx => ?_)
  · rw [instAsm_rAll_eq c kit n w (fun γ hγ => (hR γ hγ).le) γ.2 hx]
  · rw [instAsm_rAll_eq_zero c kit n w (fun γ hγ => (hR γ hγ).le)
      (fun γ hγ => hx ⟨γ, hγ⟩), vecEuclideanNorm_eq_zero_iff.mpr rfl]

/-- The function `|g_γ - 1| + |h^add_γ|`. -/
@[expose] noncomputable def instAsmA (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d) (y : Vec d) : ℝ :=
  |c.gGroup n γ w y - 1| + matOpNorm (c.haddGroup kit n γ w y)

/-- `|g_γ - 1| + |h^add_γ|` is a.e. strongly measurable. -/
theorem instAsmA_aesm (c : RepairCtx d) (kit : Kit d) (n : ℕ) (γ : GroupBall d)
    (w : InstallWitness d) (hg : AEStronglyMeasurable (c.gGroup n γ w) (volume : Measure (Vec d)))
    (hh : AEStronglyMeasurable (c.haddGroup kit n γ w) (volume : Measure (Vec d))) :
    AEStronglyMeasurable (instAsmA c kit n γ w) (volume : Measure (Vec d)) := by
  unfold instAsmA
  exact ((hg.sub aestronglyMeasurable_const).norm).add
    (excess_continuous_matOpNorm.comp_aestronglyMeasurable hh)

/-- At a point of `Q`, where every group whose closed ball `B̄_{1.49 R}(x_γ)` meets `Q` is in the
finite set `G`, `|g_all - 1| + |h^add_all|` is the sum of `|g_γ - 1| + |h^add_γ|` over `G` (the
repair balls are disjoint, Section 13, (f)). -/
theorem instAsm_a_eq_sum (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (G : Finset (GroupBall d)) (hGa : ∀ γ ∈ G, γ ∈ c.admitted n) (Q : Set (Vec d))
    (hG : ∀ γ ∈ c.admitted n, ∀ y ∈ Q, y ∈ closedEBall γ.center (1.49 * γ.radius) → γ ∈ G)
    (hoff : ∀ γ ∈ c.admitted n, ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0)
    {y : Vec d} (hy : y ∈ Q) :
    |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y) =
      ∑ γ ∈ G, instAsmA c kit n γ (w γ) y := by
  classical
  have hR0 : ∀ γ ∈ c.admitted n, 0 ≤ γ.radius := fun γ hγ => (hR γ hγ).le
  have hm0 : matOpNorm (0 : Mat d) = 0 :=
    le_antisymm (matOpNorm_le_of_opNormLe le_rfl fun ξ => by
      have e : matVecMul (0 : Mat d) ξ = 0 := by
        funext i
        simp [matVecMul_apply]
      rw [e, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_mul]) (matOpNorm_nonneg' _)
  have hzero : ∀ γ ∈ c.admitted n, y ∉ repairBall γ → instAsmA c kit n γ (w γ) y = 0 := by
    intro γ hγ hyγ
    unfold instAsmA
    rw [instAsm_gGroup_eq_one_of_notMem c n γ (w γ) hyγ,
      instAsm_haddGroup_eq_zero_of_notMem c kit n γ (w γ) hyγ (hR0 γ hγ), sub_self, abs_zero, hm0,
      add_zero]
  by_cases hex : ∃ γ' ∈ c.admitted n, y ∈ repairBall γ'
  · obtain ⟨γ', hγ', hyγ'⟩ := hex
    have hlhs : |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y) =
        instAsmA c kit n γ' (w γ') y := by
      unfold instAsmA
      rw [instAsm_gAll_eq c n w hγ' hyγ', instAsm_hAddAll_eq c kit n w hR0 hγ' hyγ']
    rw [hlhs]
    by_cases hγG : γ' ∈ G
    · rw [Finset.sum_eq_single γ' (fun γ hγ hne => hzero γ (hGa γ hγ) fun hy' =>
        Set.disjoint_left.mp (instAsm_admitted_disjoint c n (hGa γ hγ) hγ' hne) hy' hyγ')
        (fun h => (h hγG).elim)]
    · have h1 : y ∉ closedEBall γ'.center (1.49 * γ'.radius) := fun h => hγG (hG γ' hγ' y hy h)
      obtain ⟨h2, h3⟩ := hoff γ' hγ' y h1
      have : instAsmA c kit n γ' (w γ') y = 0 := by
        unfold instAsmA
        rw [h2, h3, sub_self, abs_zero, hm0, add_zero]
      rw [this]
      symm
      exact Finset.sum_eq_zero fun γ hγ => hzero γ (hGa γ hγ) fun hy' =>
        have hne : γ ≠ γ' := fun h => hγG (h ▸ hγ)
        Set.disjoint_left.mp (instAsm_admitted_disjoint c n (hGa γ hγ) hγ' hne) hy' hyγ'
  · push Not at hex
    have h1 : c.gAll n w y = 1 := by
      unfold RepairCtx.gAll
      exact finprod_mem_eq_one_of_forall_eq_one fun γ hγ =>
        instAsm_gGroup_eq_one_of_notMem c n γ (w γ) (hex γ hγ)
    have h2 : c.hAddAll kit n w y = 0 := by
      unfold RepairCtx.hAddAll
      exact finsum_mem_eq_zero_of_forall_eq_zero fun γ hγ =>
        instAsm_haddGroup_eq_zero_of_notMem c kit n γ (w γ) (hex γ hγ) (hR0 γ hγ)
    rw [h1, h2, sub_self, abs_zero, hm0, add_zero]
    symm
    exact Finset.sum_eq_zero fun γ hγ => hzero γ (hGa γ hγ) (hex γ (hGa γ hγ))

end IsotropicDrift.Construction

end

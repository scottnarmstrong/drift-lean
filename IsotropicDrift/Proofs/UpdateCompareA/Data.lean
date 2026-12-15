/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2b.Geometry
public import IsotropicDrift.Proofs.UpdateStage2b.Vtilde
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateStage2b.Data
import IsotropicDrift.Proofs.UpdateStage2b.Coefficient
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateStage3.NearIdentity
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The data of `e.upd.compare` and the `L²` memberships

`CmpAData` collects the facts used by the energy comparison (Section 11) at one stage, one
substep and one centre `z₀`: the geometry of Stage 2, the coefficient `A = a_n^Z`, the test
field `F` and `𝐕`, and the facts about the cells `W ∈ 𝒮'` (functions `u_W`, fluxes `𝐪_W`).
The statements of this file are the `L²` memberships and the sign and ellipticity properties
of `A`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor IsotropicDrift.UpdateStage2b
  IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCompareA

variable {d : ℕ}

/-- The data of the energy comparison. `CF` is the constant of the test pair, `Cπ` a bound for
the profile `π` and its derivatives. -/
structure CmpAData (p : ConstructionParams d) (κ : KitConstants d) (kit : Kit d) (st : State d)
    (ω : Realization d) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (σ CF Cπ : ℝ)
    (dlam : Label d → Vec d → Vec d) (V F : Vec d → Vec d)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du q : (Fin d → ℤ) → Vec d → Vec d) : Prop where
  dim : 3 ≤ d
  geom : S2bGeom kit.partition p n ν st
  partition : PartitionSpec kit.partition
  profile : ∀ y, |kit.partition y| ≤ Cπ
  weight : ∀ H : ℝ, 0 < H → ∀ xW y : Vec d,
    ‖fderiv ℝ (cmpCellWeight kit.partition H xW) y‖ ≤ Cπ / H ∧
    ∀ i j : Fin d, |fderiv ℝ (fun w => fderiv ℝ (cmpCellWeight kit.partition H xW) w
      (basisVec i)) y (basisVec j)| ≤ Cπ / H ^ 2
  standing : κ.Standing p
  fill : FillIISpec κ p kit.fillComp
  flat : FlatSpec κ kit.currentRep
  sampling : ∀ β ∈ st.labels, tsupport (sampCutoff st.labels (sampLabel β)) ⊆
    closedEBall β.center (0.51 * (cRad d * β.radius))
  adm : IsAdmissibleHierarchy p.S n st.labels
  real : InRealizationSpace p.Lam ω
  lam_one : 1 ≤ p.Lam
  rep : st.fields.IsRepresentative
  rho_pos : ∀ x, 0 < st.fields.rho x
  skew : ∀ x, (st.fields.h x).transpose = -st.fields.h x
  sigma : |σ - 1| ≤ 2 * p.K.cEff
  cEff_le : p.K.cEff ≤ 1 / 8
  mask_meas : MeasurableSet Pm
  holes_plateau : holeUnion p st ⊆ fillBalls st.labels 3.20
  close : ∀ᵐ x ∂volume.restrict
    (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) \ ballUnion 1.60 st.labels),
    OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)
  weak : ∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
    HasWeakGradientOn univ (lamAnn p st i) (dlam i)
  V_cont : Continuous V
  V_compact : HasCompactSupport V
  V_support : tsupport V ⊆ eBall (latticePoint z0) (2 * substepScale p n (ν + 1))
  CF_nonneg : 0 ≤ CF
  F_bound : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
    vecEuclideanNorm (F y) ≤ CF * substepScale p n (ν + 1) ^ (1 - (d : ℝ))
  F_holder : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
    ∀ y' ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
    vecEuclideanNorm (F y - F y') ≤
      CF * substepScale p n (ν + 1) ^ (1 / 2 - (d : ℝ)) *
        Real.sqrt (vecEuclideanNorm (y - y'))
  cells : ∀ k ∈ cmpCells p n ν z z0 Pm,
    MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))) ∧
      VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (Du k) ∧
      HasWeakGradientOn (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (u k) (Du k)
  flux_eq : ∀ k ∈ cmpCells p n ν z z0 Pm,
    ∀ x ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
      matVecMul (trialCoeff σ Pm st ω x) (Du k x) = q k x
  flux_masked : ∀ k ∈ cmpCells p n ν z z0 Pm,
    cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
      ∀ x, q k x = σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)
  flux_solenoidal : ∀ k ∈ cmpCells p n ν z z0 Pm,
    ∀ ψ : H10Function (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
      ∫ y in cube (cellCenter p n z k) (2 * p.rShifted (n + 1)),
        vecDot (q k y) (ψ.toH1Function.grad y) = 0
  affine : ∀ k ∈ cmpCells p n ν z z0 Pm,
    avgLpNorm 2 (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))
        (fun x => |u k x -
          vecDot (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) x|) ≤
      ENNReal.ofReal (p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
        vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)))
  flux_H : ∀ k ∈ cmpCells p n ν z z0 Pm,
    ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
      ∀ t : Fin d → H10Function (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1))),
      |∫ x in cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)),
          vecDot (constitutiveQhat kit st.labels
              (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (q k) (fun _ => 0) x -
            σ • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k))
            (fun i => (t i).toH1Function.toFun x) /
          volume.real (cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)))| ≤
        p.S.r n ^ (-(0.22 * p.K.tau p.α)) * p.rShifted (n + 1) *
          vecEuclideanNorm (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) *
          Real.sqrt (⨍ x in cube (cellCenter p n z k) (7 / 4 * p.rShifted (n + 1)),
            ∑ i, vecNormSq ((t i).toH1Function.grad x))

variable {p : ConstructionParams d} {κ : KitConstants d} {kit : Kit d} {st : State d}
  {ω : Realization d} {n ν : ℕ} {z z0 : Fin d → ℤ} {Pm : Set (Vec d)} {σ CF Cπ : ℝ}
  {dlam : Label d → Vec d → Vec d} {V F : Vec d → Vec d} {u : (Fin d → ℤ) → Vec d → ℝ}
  {Du q : (Fin d → ℤ) → Vec d → Vec d}

/-- The product of a cell weight (bounded, continuous, zero off `Q`) with an `L²(Q)` field. -/
theorem cmpA_cut_memLp {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) {w : Vec d → ℝ} (hw : Continuous w) {B : ℝ} (hB : ∀ x, |w x| ≤ B)
    (h0 : ∀ x, x ∉ Q → w x = 0) {G : Vec d → Vec d} (hG : VecMemLp 2 Q G) (U : Set (Vec d)) :
    VecMemLp 2 U (fun x => w x • G x) := by
  intro i
  have hwm : MemLp w ⊤ (volume.restrict Q) :=
    memLp_top_of_bound hw.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hB x)
  have h1 : MemLp (fun x => w x * G x i) 2 (volume.restrict Q) := hwm.mul (hG i)
  have h2 : MemLp (Q.indicator fun x => w x * G x i) 2 volume :=
    (memLp_indicator_iff_restrict hQ).mpr h1
  have e : (Q.indicator fun x => w x * G x i) = fun x => (w x • G x) i := by
    funext x
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx, Pi.smul_apply, h0 x hx, zero_smul]
  rw [e] at h2
  exact h2.mono_measure Measure.restrict_le_self

namespace CmpAData

variable (D : CmpAData p κ kit st ω n ν z z0 Pm σ CF Cπ dlam V F u Du q)
include D

theorem side_pos : 0 < p.rShifted (n + 1) := D.geom.side_pos

theorem scale_pos : 0 < substepScale p n (ν + 1) := by
  linarith only [D.geom.side_pos, D.geom.side_le]

theorem Cπ_nonneg : 0 ≤ Cπ := (abs_nonneg _).trans (D.profile 0)

/-- `A = a_n^Z` is bounded and coercive on bounded open sets. -/
theorem coercive {B : Set (Vec d)} (hBo : IsOpen B) (hB : Bornology.IsBounded B) :
    ∃ μ M : ℝ, 0 < μ ∧ IsBoundedCoercive (trialCoeff σ Pm st ω) B μ M := by
  have hσ0 : 0 < σ := by
    have h := (abs_le.mp D.sigma).1
    linarith only [h, D.cEff_le]
  exact s2b_trial_coercive D.real D.lam_one hσ0 D.mask_meas D.rep D.rho_pos D.skew hBo hB

/-- `A` is near the identity off the old obstacle. -/
theorem near : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
    y ∉ closure (oldObstacle p st.labels) →
      (∀ ξ, vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (trialCoeff σ Pm st ω y) ξ)) ∧
      ∀ ξ, vecEuclideanNorm (matVecMul (trialCoeff σ Pm st ω y) ξ) ≤
        2 * vecEuclideanNorm ξ := by
  have hEm : MeasurableSet (ballUnion 1.60 st.labels) :=
    (isOpen_biUnion fun β _ => (s2b_isOpen_window β.center _)).measurableSet
  exact s2b_trial_near (c := p.K.cEff) (s2b_isOpen_window _ _).measurableSet hEm
    D.geom.obstacle.2 (by linarith only [D.cEff_le]) D.sigma D.close

omit D in
/-- A field bounded on `U` and measurable is in `L²(U)`. -/
theorem memLp_of_bound {G : Vec d → Vec d} {B : ℝ}
    (hm : AEStronglyMeasurable G
      (volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))))
    (hb : ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))),
      vecEuclideanNorm (G y) ≤ B) :
    VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) G := by
  have : IsFiniteMeasure
      (volume.restrict (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))) :=
    isFiniteMeasure_restrict.mpr (s2b_isBounded_window _ _).measure_lt_top.ne
  intro i
  refine MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hm) B ?_
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_vecEuclideanNorm _ i).trans hy

theorem F_memLp : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) F := by
  have hc := cmp_continuousOn_of_sqrt D.F_holder
  refine memLp_of_bound (z0 := z0) (p := p) (n := n) (ν := ν) (hc.aestronglyMeasurable (s2b_isOpen_window _ _).measurableSet)
    (B := CF * substepScale p n (ν + 1) ^ (1 - (d : ℝ))) ?_
  filter_upwards [ae_restrict_mem (s2b_isOpen_window _ _).measurableSet] with y hy
  exact D.F_bound y hy

/-- The test field of Stage 2. -/
theorem field : S2bField p st (p.rShifted (n + 1)) (substepScale p n (ν + 1)) z0 dlam V :=
  ⟨D.geom.roots, D.geom.side_pos, D.geom.side_le, D.weak, D.V_support, D.V_cont,
    D.geom.index _ _⟩

/-- `Ṽ ∈ L²(U)`. -/
theorem vtilde_memLp : VecMemLp 2 (eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (cmpVtilde p st dlam (substepScale p n (ν + 1)) z0 V) := by
  obtain ⟨M, hM⟩ := D.V_cont.bounded_above_of_compact_support D.V_compact
  have hB : ∀ y, vecEuclideanNorm (V y) ≤ d * max M 0 := by
    intro y
    refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    have h : ∀ i ∈ Finset.univ, |V y i| ≤ max M 0 := fun i _ => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (V y) i).trans ((hM y).trans (le_max_left _ _))
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have Fd := D.field
  obtain ⟨I, hI⟩ := Fd.exists_roots
  set B : ℝ := d * max M 0 with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  refine memLp_of_bound Fd.aesm_vtilde.restrict (B := B + 16 * B) ?_
  filter_upwards [Fd.ae_bound hI] with y hy
  have h := hy 0 B B hB0 (by rw [sub_zero]; exact hB y) fun i _ _ => by
    rw [zero_sub, vecEuclideanNorm_neg]
    exact hB _
  simpa only [s2b_cgrad_aff_zero, sub_zero] using h

/-- `π_W` vanishes off `2W`. -/
theorem weight_zero (xW : Vec d) {x : Vec d} {R : ℝ} (hR : 1.4 * p.rShifted (n + 1) ≤ R)
    (hx : x ∉ cube xW R) : cmpCellWeight kit.partition (p.rShifted (n + 1)) xW x = 0 := by
  by_contra h
  have h' := mem_cube_of_cmpCellWeight_ne_zero D.partition D.side_pos h
  exact hx (cmp_mem_cube.mpr fun i => (cmp_mem_cube.mp h' i).trans_le (by linarith only [hR]))

theorem weight_abs (xW x : Vec d) :
    |cmpCellWeight kit.partition (p.rShifted (n + 1)) xW x| ≤ Cπ := D.profile _

theorem weight_continuous (xW : Vec d) :
    Continuous (cmpCellWeight kit.partition (p.rShifted (n + 1)) xW) :=
  (contDiff_cmpCellWeight D.partition _ _).continuous

/-- `π_W G ∈ L²` for `G ∈ L²(2W)`. -/
theorem weight_memLp {xW : Vec d} {G : Vec d → Vec d}
    (hG : VecMemLp 2 (cube xW (2 * p.rShifted (n + 1))) G) (U : Set (Vec d)) :
    VecMemLp 2 U (fun x => cmpCellWeight kit.partition (p.rShifted (n + 1)) xW x • G x) :=
  cmpA_cut_memLp (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
    (D.weight_continuous xW) (D.weight_abs xW)
    (fun _ hx => D.weight_zero xW (by linarith only [D.side_pos]) hx) hG U

/-- The flux `𝐪_W ∈ L²(2W)`. -/
theorem flux_memLp {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) :
    VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) (q k) := by
  have hQ := Foundations.PoincareForms.isOpenBoundedConvexDomain_cube (cellCenter p n z k)
    (2 * p.rShifted (n + 1))
  obtain ⟨μ, M, -, hco⟩ := D.coercive hQ.isOpen hQ.isBoundedDomain.isBounded
  have h : MemVectorL2On (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)))
      (fun x => matVecMul (trialCoeff σ Pm st ω x) (Du k x)) :=
    hco.memVectorL2On_matVecMul (D.cells k hk).2.1
  intro i
  refine (h i).ae_eq ?_
  filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
  rw [D.flux_eq k hk x hx]

end CmpAData

end IsotropicDrift.UpdateCompareA

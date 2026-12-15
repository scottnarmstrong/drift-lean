/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Excess.StageGauge
public import IsotropicDrift.Proofs.Excess.Instances
public import IsotropicDrift.Proofs.Excess.IncrementBound
import IsotropicDrift.Proofs.Excess.InteriorLabels
import IsotropicDrift.Proofs.Excess.StageS2
import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Proofs.Excess.GaugeData
import IsotropicDrift.Proofs.Excess.ResidualMeas
import IsotropicDrift.Proofs.Excess.ResidualNorm
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Foundations.EnergyCore.Residual
import IsotropicDrift.Foundations.EnergyCore.Value
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents
import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Proofs.Excess.CoefficientData
import IsotropicDrift.Foundations.LABlocks.OpNorm

/-! # Lemma `l.S` on a cube of Proposition `p.energy` (Section 12)

The hypotheses (S1)–(S3) on a cube `Q = y + ℓ□₀` with `a_- = a_n^{∂Q}`, `a_+ = a_{n+1}^{∂Q}`,
followed by the bounds `e.en.G` for the residual term and `e.en.value` for the value term. -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {ω : Realization d} {n : ℕ}
  {z : Fin d → ℤ} {Cu CI A B cNext CE CG : ℝ}

/-- All scale conditions used on a target cube. -/
structure CubeConstants (p : ConstructionParams d) (A Cu CI : ℝ) : Prop where
  seed : SeedConstants p A
  contrast : ContrastConstants p A CI
  gauge : GaugeConstants p A Cu
  strip : 6 * p.K.rSep ≤ A
  drift : 6 * p.E.cDrift ≤ A
  eta : p.η ≤ 1

/-- The constant `M` of (S2). -/
@[expose] def faceM (CE CG : ℝ) : ℝ := max 1 (2 * |CE| + 8 * |CG|)

/-- `D_0^♭`, with the unmarked interior labels of the seed on `Q`. -/
@[expose] def stageFlat (p : ConstructionParams d) (run : Run d) (ω : Realization d) (n : ℕ)
    (Q : Set (Vec d)) : Set (Vec d) :=
  (Q \ stageF p run ω n Q) \
    ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels |
      (eBall β.center (p.K.rSep * β.radius) ∩ Q).Nonempty ∧
      ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty ∧
      β ∉ markedLabels (run.state (n + 1) ω).labels (n + 1) (stageSeed p run ω n Q)},
    closedEBall β.center (6 * (cRad d * β.radius))

private theorem symm_lower {a h : Mat d} {ρ μ : ℝ} (hμ : 0 ≤ μ) (hρ : μ ≤ ρ)
    (hh : hᵀ = -h) (ξ : Vec d) (ha : vecNormSq ξ ≤ vecDot ξ (matVecMul a ξ)) :
    μ * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (ρ • a - h)) ξ) := by
  have hsym : symmPart (ρ • a - h) = ρ • symmPart a := by
    ext i j
    have hij := congr_fun (congr_fun hh i) j
    change h j i = -h i j at hij
    simp only [symmPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij]
    ring
  rw [hsym]
  change μ * vecNormSq ξ ≤ ξ ⬝ᵥ ((ρ • symmPart a) *ᵥ ξ)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h2 : vecNormSq ξ ≤ ξ ⬝ᵥ (symmPart a *ᵥ ξ) := by
    rw [show (ξ ⬝ᵥ (symmPart a *ᵥ ξ)) = vecDot ξ (matVecMul (symmPart a) ξ) from rfl,
      vecDot_symmPart_matVecMul]
    exact ha
  exact (mul_le_mul_of_nonneg_right hρ (vecNormSq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h2 (hμ.trans hρ))

/-- (S2) for the coefficient of one of the two stages. -/
theorem StageData.s2 (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : CubeConstants p A Cu CI) (hF : FacesInstance CE CG p.S) {s : ℕ}
    (hs : s = n ∨ s = n + 1) (y : Vec d) {R σ : ℝ} (hR : 0 < R)
    (hσ : |run.sigma s - 1| ≤ 2 * p.K.cEff) (hσ₁ : 1 / 2 ≤ σ) (hσ₂ : σ ≤ 2) :
    ∃ Kc : Set (Vec d), IsClosed Kc ∧
      Kc ⊆ (⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels |
          (eBall β.center (p.K.rSep * β.radius) ∩ cube y R).Nonempty ∧
          ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier (cube y R)).Nonempty},
        closedEBall β.center (6 * (cRad d * β.radius))) ∧
      (let a := cubeCoeff p.K (holes p (run.state s ω).labels) (run.state s ω) ω
          (run.sigma s) (cube y R);
        (∀ A' : Mat2 d, IsCoarseGrainedMatrix (cube y R) a A' →
            LoewnerLE A' (faceM CE CG • bSigma σ)) ∧
          (∀ᵐ x ∂volume.restrict (cube y R \ Kc), matOpNorm (a x) ≤ 2) ∧
          ∀ (u' v' : Vec d) (u v : H1Function (cube y R)),
            IsCGPotentials (cube y R) a u' v' u v →
            avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube y R) ((cube y R \ Kc).indicator fun x =>
                Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
                  vecNormSq (u.grad x + v.grad x) +
                  vecNormSq (matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x)))) ≤
              ENNReal.ofReal (faceM CE CG * Real.sqrt (loadEnergy σ u' v'))) := by
  have hsn : s ≤ n + 1 := by omega
  set H := (run.state s ω).labels with hH
  have hadm := D.admissible_at hsn
  rw [← hH] at hadm
  set Q := cube y R with hQ
  set I := interiorLabels p.K H Q with hI
  obtain ⟨hIfin, hIdet, _⟩ := finite_interior_labels hadm y hR
  have hIfin' : I.Finite := hIfin
  have hIH : I ⊆ H := sep_subset _ _
  have hcount : LabelCountFive p.S I := by
    intro k y'
    have hfull : LabelCountFive p.S H := by
      rcases hs with rfl | rfl
      · exact ((D.ind s le_rfl).h2 ω D.realize).2
      · exact D.count
    have hsub : {β ∈ I | β.generation = k ∧ β.center ∈ cube y' (p.S.r k)} ⊆
        {β ∈ H | β.generation = k ∧ β.center ∈ cube y' (p.S.r k)} :=
      fun β hβ => ⟨hIH hβ.1, hβ.2⟩
    exact (encard_le_encard hsub).trans (hfull k y')
  obtain ⟨hK1, hK2⟩ := obstacle_pair_bounds hG.obstacle hS.hole hadm hIH hIfin'
  set K₁ := closure (fixedObstacle 1.6 (nominalBalls I)) with hK₁
  set K₂ := closure (fixedObstacle 2.50 (nominalBalls I)) with hK₂
  have hσs : 0 < run.sigma s := by
    have h := (abs_le.mp hσ).1
    have hc := p.K.cEff_le
    linarith only [h, hc]
  have hCG := D.isCGData hd hC.contrast.lam hs y hR hσs
  rw [← hQ] at hCG
  have hoff : ∀ᵐ x ∂volume, x ∉ removedSet p s H → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul ((run.state s ω).coeff ω x - 1) ξ) ≤
        2 * p.K.cEff * vecEuclideanNorm ξ := by
    rcases hs with rfl | rfl
    · exact (D.off_removed hd hC.contrast).mono fun x hx h => (hx h).2
    · exact D.off_removed_next hd hG hS hC.contrast
  have hrad : ∀ β ∈ H, 0 ≤ β.radius := fun β hβ => (hadm.1.1 β hβ).1.le
  have hnear : IsNearIdentityOff p.K.cEff Q K₁
      (cubeCoeff p.K (holes p H) (run.state s ω) ω (run.sigma s) Q) := by
    exact isNearIdentityOff_cubeCoeff (st := run.state s ω) (U := removedSet p s H) hCG hσ
      (hG.removed s H hadm).1 hrad isClosed_closure.measurableSet hK1 hoff
  have hrho : ∀ β ∈ I, β.radius ≤ β.radius ∧ β.radius ≤ 2 * cRad d * β.radius := by
    intro β hβ
    have hc : (1 : ℝ) ≤ cRad d := by
      unfold cRad
      have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [this]
    exact ⟨le_rfl, le_mul_of_one_le_left (hrad β (hIH hβ)) (by linarith only [hc])⟩
  have hface := hF s H hadm y R hR I hIH hIdet (fun β => β.radius) hrho 1.6 2.50
    (by norm_num) (by norm_num) le_rfl (by norm_num) _ hnear
  have hsub12 : K₁ ⊆ K₂ := by
    have hbuf : K₁ ⊆ K₂ := by
      refine closure_mono ?_
      exact (hG.obstacle s H hadm I hIH 1.6 (by norm_num) (by norm_num)).2.trans
        (Subset.trans (by
          refine iUnion₂_subset fun B hB x hx => mem_iUnion₂.mpr ⟨B, hB, ?_⟩
          obtain ⟨β, hβ, rfl⟩ := hB
          have hr := hrad β (hIH hβ)
          change vecEuclideanNorm (x - β.center) <
            (1 + 10 * Real.sqrt (gHole p.S)) * 1.6 * β.radius at hx
          change vecEuclideanNorm (x - β.center) < 2.50 * β.radius
          have hsq : Real.sqrt (gHole p.S) ≤ 1 / 10000 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, hS.hole.trans_eq (by norm_num)⟩
          exact hx.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hsq]) hr))
          (hG.obstacle s H hadm I hIH 2.50 (by norm_num) le_rfl).1)
    exact hbuf
  have hM1 : 2 * |CE| ≤ faceM CE CG :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _)))
      (le_max_right _ _)
  have hM2 : 8 * |CG| ≤ faceM CE CG :=
    le_trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _)))
      (le_max_right _ _)
  have hres := s2_of_face_estimates (c := p.K.cEff) (CE := CE) (CG := CG)
    (M := faceM CE CG) (σ := σ) p.K.cEff_le hσ₁ hσ₂ hM1 hM2 (K₁ := K₁) (K₂ := K₂)
    hsub12 isClosed_closure.measurableSet hCG hnear hface.1 (hface.2 hcount)
  refine ⟨K₂, isClosed_closure, hK2.trans (iUnion₂_subset fun β hβ => ?_), hres⟩
  exact subset_biUnion_of_mem (u := fun β : Label d =>
    closedEBall β.center (6 * (cRad d * β.radius)))
    ⟨D.labels_mono hsn hβ.1, hβ.2⟩

/-- Lemma `l.S` on the cube `Q`, followed by `e.en.G` and `e.en.value`. The comparison holds for
the reference scalar `σ ∈ [1/2, 2]`; the two error norms which remain are the stage-`n` residual
on `D_0` and the installation factors on `D_0^♭`. -/
theorem StageData.comparison (D : StageData p kit P X run ω n z Cu CI) (hd : 3 ≤ d)
    (hG : GeometryFacts p.S) (hS : StageScales p.S A B p.E.cDepth cNext)
    (hC : CubeConstants p A Cu CI) (hF : FacesInstance CE CG p.S) (hM : MarkedInstance p.S)
    (hL : GaugeInstance p.E p.S) (y : Vec d) {ℓ σ : ℝ} (hℓ : 0 < ℓ)
    (hℓT : ℓ ≤ p.S.r (n + 1))
    (hQ : cube y ℓ ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    (hσ₁ : 1 / 2 ≤ σ) (hσ₂ : σ ≤ 2) :
    ∃ w : GroupBall d → InstallWitness d,
      (∀ γ ∈ (RepairCtx.ofRun p (good p kit run) run ω).admitted n,
        (RepairCtx.ofRun p (good p kit run) run ω).IsWitness n γ (w γ)) ∧
      (∀ x, (run.state (n + 1) ω).fields.rho x =
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x * (run.upd n ω).rho x) ∧
      (∀ᵐ x ∂volume, (run.state (n + 1) ω).fields.h x =
        (RepairCtx.ofRun p (good p kit run) run ω).gAll n w x • (run.upd n ω).h x +
          (RepairCtx.ofRun p (good p kit run) run ω).hAddAll kit n w x) ∧
      let Q := cube y ℓ
      let c := RepairCtx.ofRun p (good p kit run) run ω
      stageFlat p run ω n Q ⊆ (Q \ stageF p run ω n Q) ∧
      Disjoint (stageFlat p run ω n Q)
        (removedSet p (n + 1) (run.state (n + 1) ω).labels) ∧
      MeasurableSet (stageFlat p run ω n Q) ∧
      ∀ Aplus Aminus : Mat2 d,
        IsCoarseGrainedMatrix Q (cubeCoeff p.K (holes p (run.state (n + 1) ω).labels)
          (run.state (n + 1) ω) ω (run.sigma (n + 1)) Q) Aplus →
        IsCoarseGrainedMatrix Q (cubeCoeff p.K (holes p (run.state n ω).labels)
          (run.state n ω) ω (run.sigma n) Q) Aminus →
        ∀ u v : Vec d,
          ENNReal.ofReal |vec2 u v ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 u v)| ≤
            ENNReal.ofReal (p.E.cDepth ^ (n + 2) * faceM CE CG ^ 2 * loadEnergy σ u v) *
              (ENNReal.ofReal (((volume (stageF p run ω n Q)).toReal /
                    (volume Q).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
                (ENNReal.ofReal (2 * (p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n)) +
                  2 * avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
                    ((stageFlat p run ω n Q).indicator fun x =>
                      |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x))) +
                ENNReal.ofReal (80 * p.S.r n ^ p.K.delta1 p.α) *
                  (eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
                      vecEuclideanNorm ((run.state n ω).residual ω (p.S.m n) x)) (d : ℕ)
                      (volume.restrict Q) +
                    ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))))) := by
  classical
  obtain ⟨w, hw, hρ, hρpos, hskew, hhf, hcoef⟩ := D.exists_witness hd
  refine ⟨w, hw, hρ, hhf, ?_⟩
  intro Q c
  have hQo : IsOpen Q := Foundations.PoincareForms.isOpen_cube y ℓ
  have hQb : Bornology.IsBounded Q := by
    change Bornology.IsBounded (cube y ℓ)
    rw [Foundations.PoincareForms.cube_eq_metric_ball y hℓ]
    exact Metric.isBounded_ball
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hr0 := scale_r_pos p.S n
  have hA20 : 20 ≤ A := hC.gauge.twenty
  -- the seed and `F`
  have hseed : IsClosed (stageSeed p run ω n Q) :=
    D.isClosed_stepSeed hd hG hS hC.seed hQb hQ (stripW p n)
  have hmarked := hM (n + 1) _ D.admissible (stageSeed p run ω n Q) hseed
  have hFclosed : IsClosed (stageF p run ω n Q) := hmarked.1.inter isClosed_closure
  have hFsub : stageF p run ω n Q ⊆ closure (cube y ℓ) := inter_subset_right
  have hD0open : IsOpen (Q \ stageF p run ω n Q) := hQo.sdiff hFclosed
  obtain ⟨heqn, heqs, hflat⟩ := D.changed_set hd hG hS hC.strip Q (run.sigma n)
    (run.sigma (n + 1))
  have hflatsub : stageFlat p run ω n Q ⊆ (Q \ stageF p run ω n Q) := sdiff_subset
  have hflatU : Disjoint (stageFlat p run ω n Q)
      (removedSet p (n + 1) (run.state (n + 1) ω).labels) :=
    hflat.mono_right subset_union_right
  have hflatmeas : MeasurableSet (stageFlat p run ω n Q) := by
    obtain ⟨hfin, _, _⟩ := finite_interior_labels (K := p.K) D.admissible y hℓ
    refine hD0open.measurableSet.diff (IsClosed.measurableSet ?_)
    refine (hfin.subset ?_).isClosed_biUnion fun β _ => isClosed_Iic.preimage
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    exact fun β hβ => ⟨hβ.1, hβ.2.1, hβ.2.2.1⟩
  refine ⟨hflatsub, hflatU, hflatmeas, fun Aplus Aminus hAp hAm u v => ?_⟩
  -- the interior labels
  obtain ⟨hIfin, _, hI9⟩ := finite_interior_labels (K := p.K) D.admissible y hℓ
  set I := hIfin.toFinset with hI
  have hImem : ∀ β, β ∈ I ↔ β ∈ (run.state (n + 1) ω).labels ∧
      (eBall β.center (p.K.rSep * β.radius) ∩ Q).Nonempty ∧
      ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier Q).Nonempty := fun β => by
    rw [hI]
    exact hIfin.mem_toFinset
  have hIH : (I : Set (Label d)) ⊆ (run.state (n + 1) ω).labels :=
    fun β hβ => ((hImem β).mp hβ).1
  set Mk := markedLabels (run.state (n + 1) ω).labels (n + 1) (stageSeed p run ω n Q) with hMk
  set Im := I.filter (fun β => β ∈ Mk) with hIm
  set Iu := I.filter (fun β => β ∉ Mk) with hIu
  have hS1 := hmarked.2.2.2.2.2 y ℓ hℓ I hIH (fun β hβ => hI9 β (hIfin.mem_toFinset.mp hβ))
  have hS1m : ∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆
      stageF p run ω n Q ∩ cube y ℓ := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    exact hS1.1 β ⟨h1, h2⟩
  have hS1u : ∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆
      cube y ℓ \ stageF p run ω n Q := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    exact hS1.2 β ⟨h1, h2⟩
  have hunion : (Im : Set (Label d)) ∪ Iu = I := by
    ext β
    simp only [hIm, hIu, Finset.coe_filter, mem_union, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hm : β ∈ Mk
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr ⟨h, hm⟩
  -- (S2)
  have hsig : |run.sigma n - 1| ≤ 2 * p.K.cEff := (D.ind n le_rfl).h3_sigma
  obtain ⟨Km, hKm, hKmsub, hm1, hm2, hm3⟩ := D.s2 (σ := σ) hd hG hS hC hF (Or.inl rfl) y hℓ
    hsig hσ₁ hσ₂
  obtain ⟨Kp, hKp, hKpsub, hp1, hp2, hp3⟩ := D.s2 (σ := σ) hd hG hS hC hF (Or.inr rfl) y hℓ
    D.sigma_next hσ₁ hσ₂
  have hKsub : ∀ Kc : Set (Vec d), Kc ⊆ (⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels |
        (eBall β.center (p.K.rSep * β.radius) ∩ cube y ℓ).Nonempty ∧
        ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier (cube y ℓ)).Nonempty},
      closedEBall β.center (6 * (cRad d * β.radius))) →
      Kc ⊆ ⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius)) := by
    intro Kc h
    rw [hunion]
    refine h.trans (iUnion₂_subset fun β hβ => ?_)
    exact subset_biUnion_of_mem (u := fun β : Label d =>
      closedEBall β.center (6 * (cRad d * β.radius))) (Finset.mem_coe.mpr ((hImem β).mpr hβ))
  have hsn0 : 0 < run.sigma n := by
    have h := (abs_le.mp hsig).1
    have hc := p.K.cEff_le
    linarith only [h, hc]
  have hsn1 : 0 < run.sigma (n + 1) := by
    have h := (abs_le.mp D.sigma_next).1
    have hc := p.K.cEff_le
    linarith only [h, hc]
  have hCGm := D.isCGData hd hC.contrast.lam (Or.inl rfl) y hℓ hsn0
  have hCGp := D.isCGData hd hC.contrast.lam (Or.inr rfl) y hℓ hsn1
  set am := cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
    (cube y ℓ) with ham
  set ap := cubeCoeff p.K (holes p (run.state (n + 1) ω).labels) (run.state (n + 1) ω) ω
    (run.sigma (n + 1)) (cube y ℓ) with hap
  -- (S3)
  set lam := p.S.r n ^ (-p.K.delta1 p.α) / 4 with hlam
  have hr1 := scale_one_le_r p.S n
  have hδ : 0 ≤ p.K.delta1 p.α := by
    rw [p.K.delta1_eq]
    positivity
  have hlam0 : 0 < lam := div_pos (Real.rpow_pos_of_pos hr0 _) (by norm_num)
  have hrneg : p.S.r n ^ (-p.K.delta1 p.α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hδ])
  have hlam1 : lam ≤ 1 := by
    rw [hlam]
    linarith only [hrneg]
  set χ : Vec d → ℝ := fun x => (run.state (n + 1) ω).fields.rho x /
    (run.state n ω).fields.rho x with hχ
  set jj : Vec d → Mat d := fun x => (run.state (n + 1) ω).fields.h x -
    χ x • (run.state n ω).fields.h x with hjj
  have hposn := ((D.ind n le_rfl).h3 ω D.realize).2.2.1
  have hχbounds : ∀ x ∈ Q \ stageF p run ω n Q, 1 / 4 ≤ χ x ∧ χ x ≤ 4 := by
    intro x hx
    have hg := D.gAll_near_one hd hS hC.gauge w hw hx
    have hu := ((D.update_small hd hG hS).1 x).trans (scale_update_le_half p n)
    have he : χ x = c.gAll n w x * ((run.upd n ω).rho x / (run.state n ω).fields.rho x) := by
      rw [hχ]
      dsimp only
      rw [hρ x, mul_div_assoc]
    obtain ⟨g1, g2⟩ := abs_le.mp hg
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have g1' : 1 / 2 ≤ c.gAll n w x := by linarith only [g1]
    have g2' : c.gAll n w x ≤ 2 := by linarith only [g2]
    have u1' : 1 / 2 ≤ (run.upd n ω).rho x / (run.state n ω).fields.rho x := by
      linarith only [u1]
    have u2' : (run.upd n ω).rho x / (run.state n ω).fields.rho x ≤ 2 := by
      linarith only [u2]
    rw [he]
    constructor
    · have h := mul_le_mul g1' u1' (by norm_num) (le_trans (by norm_num) g1')
      linarith only [h]
    · have h := mul_le_mul g2' u2' (le_trans (by norm_num) u1') (by norm_num)
      linarith only [h]
  have hrhob := D.rho_bounds hd hG hS hC.contrast hA20 hQ
  have hD0meas := hD0open.measurableSet
  have hS3 : ∀ᵐ x ∂volume.restrict (cube y ℓ \ stageF p run ω n Q), ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (ap x)) ξ) ∧
        lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (am x)) ξ) := by
    change ∀ᵐ x ∂volume.restrict (Q \ stageF p run ω n Q), _
    filter_upwards [ae_restrict_mem hD0meas, ae_restrict_of_ae hrhob,
      ae_restrict_of_ae D.realize.2.1] with x hx hrho ha ξ
    have hρn := (hrho hx).1
    have hξ := (ha ξ).1
    have hn : ap x = (run.state (n + 1) ω).coeff ω x := heqs hx
    have hm : am x = (run.state n ω).coeff ω x := heqn hx
    rw [hn, hm]
    have hρn' : lam ≤ (run.state n ω).fields.rho x := by
      refine le_trans ?_ hρn
      rw [hlam]
      linarith only [Real.rpow_nonneg hr0.le (-p.K.delta1 p.α)]
    have hρs : lam ≤ (run.state (n + 1) ω).fields.rho x := by
      have h1 := (hχbounds x hx).1
      have h2 : (run.state (n + 1) ω).fields.rho x =
          χ x * (run.state n ω).fields.rho x :=
        (div_mul_cancel₀ _ (hposn x).ne').symm
      rw [h2, hlam]
      have h3 := mul_le_mul h1 hρn (Real.rpow_nonneg hr0.le _) (le_trans (by norm_num) h1)
      linarith only [h3]
    exact ⟨symm_lower hlam0.le hρs (hskew x) ξ hξ,
      symm_lower hlam0.le hρn' (D.skew_state x) ξ hξ⟩
  have hrepn := D.isRun.state_representative n (Nat.le_succ n) ω
  have hreps := D.isRun.state_representative (n + 1) le_rfl ω
  obtain ⟨Dχ, Dj, hWχ, hWj, hgauge, hGeq⟩ := exists_gauge_derivatives_on_eqOn_coeff
    hD0open hd (run.state (n + 1) ω) (run.state n ω) hreps hrepn (fun x _ => hρpos x)
    (fun x _ => hposn x) (fun x _ => hskew x) (fun x _ => D.skew_state x) ω (p.S.m (n + 1))
    (p.S.m n) (aplus := ap) (aminus := am) heqs heqn
  set G : Vec d → Vec d := fun x k => matVecMul (am x)ᵀ (Dχ x) k - ∑ i, Dj i k x i with hGdef
  set e₀ : Vec d → Vec d := fun x => (run.state n ω).residual ω (p.S.m n) x with he₀
  set e₁ : Vec d → Vec d := fun x => (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x
    with he₁
  set Δb : Vec d → Vec d := fun x => ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x with hΔb
  have hGae : ∀ᵐ x ∂volume.restrict (Q \ stageF p run ω n Q),
      G x = e₁ x - χ x • e₀ x - (χ x * (run.state n ω).fields.rho x) • Δb x := by
    filter_upwards [hGeq] with x hx
    have h2 : χ x * (run.state n ω).fields.rho x = (run.state (n + 1) ω).fields.rho x :=
      div_mul_cancel₀ _ (hposn x).ne'
    rw [h2]
    exact hx
  -- measurability
  have hχm : AEStronglyMeasurable χ (volume.restrict (Q \ stageF p run ω n Q)) :=
    ((hreps.1.aemeasurable.div hrepn.1.aemeasurable).aestronglyMeasurable).restrict
  have he₀m := aestronglyMeasurable_residual D.realize hrepn (p.S.m n)
  have he₁m := aestronglyMeasurable_residual D.realize hreps (p.S.m (n + 1))
  have hbm := aestronglyMeasurable_increment D.realize (p.S.m (n + 1)) (p.S.m n)
  have hGm : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x))
      (volume.restrict (Q \ stageF p run ω n Q)) := by
    have hres (st : State d) (hrep : st.fields.IsRepresentative) (m : ℕ) :
        AEMeasurable (fun x => st.residual ω m x) volume := by
      refine aemeasurable_pi_iff.mpr fun j => ?_
      have hρm : AEMeasurable st.fields.rho volume := hrep.1.aemeasurable
      have hloc {f : Vec d → ℝ} (h : ∀ k : ℕ,
          AEMeasurable f (volume.restrict (Metric.closedBall (0 : Vec d) k))) :
          AEMeasurable f volume := by
        have h' := AEMeasurable.iUnion h
        rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h'
      have hDρ (i : Fin d) : AEMeasurable (fun x => st.fields.drho x i) volume :=
        hloc fun k => ((hrep.2.2.2.2 _ Metric.isBounded_closedBall).1 i).aemeasurable
      have hDh (i j l : Fin d) : AEMeasurable (fun x => st.fields.dh i j x l) volume :=
        hloc fun k => ((hrep.2.2.2.2 _ Metric.isBounded_closedBall).2 i j l).aemeasurable
      have haω (i k : Fin d) : AEMeasurable (fun x => ω.a x i k) volume := by
        have hc : Continuous (fun A : Mat d => A i k) :=
          (continuous_apply k).comp (continuous_apply i)
        exact (hc.comp_aestronglyMeasurable D.realize.1).aemeasurable
      have hbj : AEMeasurable (fun x => ω.b m x j) volume :=
        hloc fun k => (D.realize.2.2 m _
          (isCompact_closedBall (0 : Vec d) k) j).aemeasurable
      change AEMeasurable (fun x => matVecMul (ω.a x).transpose (st.fields.drho x) j +
        st.fields.rho x * ω.b m x j - ∑ i, st.fields.dh i j x i) volume
      refine ((AEMeasurable.add ?_ (hρm.mul hbj))).sub
        (Finset.aemeasurable_fun_sum _ fun i _ => hDh i j i)
      simp only [matVecMul, Matrix.transpose_apply]
      exact Finset.aemeasurable_fun_sum _ fun i _ => (haω i j).mul (hDρ i)
    have hΔm : AEMeasurable Δb volume := by
      refine aemeasurable_pi_iff.mpr fun j => ?_
      have hb (m : ℕ) : AEMeasurable (fun x => ω.b m x j) volume := by
        have h' := AEMeasurable.iUnion (f := fun x => ω.b m x j) (μ := volume)
          (s := fun k : ℕ => Metric.closedBall (0 : Vec d) k)
          (fun k => (D.realize.2.2 m _
            (isCompact_closedBall (0 : Vec d) k) j).aemeasurable)
        rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h'
      exact (hb _).sub (hb _)
    have hχ' : AEMeasurable χ volume := hreps.1.aemeasurable.div hrepn.1.aemeasurable
    have hcomb : AEMeasurable (fun x => e₁ x - χ x • e₀ x -
        (χ x * (run.state n ω).fields.rho x) • Δb x) volume :=
      ((hres _ hreps _).sub (hχ'.smul (hres _ hrepn _))).sub
        ((hχ'.mul hrepn.1.aemeasurable).smul hΔm)
    refine ((continuous_vecEuclideanNorm.measurable.comp_aemeasurable
      hcomb).aestronglyMeasurable.restrict).congr ?_
    filter_upwards [hGae] with x hx
    rw [Function.comp_apply, hx]
  have hGχm : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x) / χ x)
      (volume.restrict (Q \ stageF p run ω n Q)) :=
    (hGm.aemeasurable.div hχm.aemeasurable).aestronglyMeasurable
  -- the residual of stage `n + 1` and the drift increment, on a cube of side `T`
  set T := p.S.r (n + 1) with hT
  have hT0 : 0 < T := scale_r_pos p.S _
  let y' : Vec d := fun i =>
    max (latticePoint z i - 3 * T / 2) (min (y i) (latticePoint z i + 3 * T / 2))
  have hQ' : Q ⊆ cube y' T := by
    intro x hx i _
    have h1 := hx i (mem_univ i)
    change x i ∈ Ioo (y i - ℓ / 2) (y i + ℓ / 2) at h1
    have hyl : latticePoint z i - 4 * T / 2 ≤ y i - ℓ / 2 ∧
        y i + ℓ / 2 ≤ latticePoint z i + 4 * T / 2 := by
      have hside : Ioo (y i - ℓ / 2) (y i + ℓ / 2) ⊆
          Ioo (latticePoint z i - 4 * T / 2) (latticePoint z i + 4 * T / 2) := by
        intro t ht
        have hmem : Function.update y i t ∈ cube y ℓ := by
          intro j _
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            exact ht
          · rw [Function.update_of_ne hj]
            exact ⟨by linarith only [hℓ], by linarith only [hℓ]⟩
        have h := hQ hmem i (mem_univ i)
        rwa [Function.update_self] at h
      have h := (Ioo_subset_Ioo_iff (by linarith only [hℓ])).mp hside
      exact h
    have h2 := (mem_Ioo.mp h1)
    change x i ∈ Ioo (y' i - T / 2) (y' i + T / 2)
    refine mem_Ioo.mpr ?_
    dsimp only [y']
    rcases le_total (y i) (latticePoint z i - 3 * T / 2) with hlo | hlo
    · rw [min_eq_left (le_trans hlo (by linarith only [hT0])), max_eq_left hlo]
      exact ⟨by linarith only [h2.1, hyl.1], by linarith only [h2.2, hlo, hℓT]⟩
    rcases le_total (y i) (latticePoint z i + 3 * T / 2) with hhi | hhi
    · rw [min_eq_left hhi, max_eq_right hlo]
      exact ⟨by linarith only [h2.1, hℓT], by linarith only [h2.2, hℓT]⟩
    · rw [min_eq_right hhi, max_eq_right (by linarith only [hT0])]
      exact ⟨by linarith only [h2.1, hhi, hℓT], by linarith only [h2.2, hyl.2]⟩
  have hQ'z : cube y' T ⊆ cube (latticePoint z) (4 * T) := by
    intro x hx i _
    have h := mem_Ioo.mp (hx i (mem_univ i))
    have h1 : latticePoint z i - 3 * T / 2 ≤ y' i := le_max_left _ _
    have h2 : y' i ≤ latticePoint z i + 3 * T / 2 :=
      max_le (by linarith only [hT0]) (min_le_right _ _)
    change x i ∈ Ioo (latticePoint z i - 4 * T / 2) (latticePoint z i + 4 * T / 2)
    exact mem_Ioo.mpr ⟨by linarith only [h.1, h1], by linarith only [h.2, h2]⟩
  have hnew : eLpNorm (fun x => vecEuclideanNorm (e₁ x)) (d : ℕ)
      (volume.restrict (Q \ stageF p run ω n Q)) ≤
      ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))) := by
    have hPm : MeasurableSet (pendingMaterial (holes p (run.state (n + 1) ω).labels)
        (run.state (n + 1) ω).pending) :=
      (isOpen_pendingMaterial p _ _).measurableSet
    have h1 := residual_eLpNorm_le_of_avgLpNorm (by omega : 0 < d) hT0
      (D := Q \ stageF p run ω n Q) hPm
      (fun x hx => ⟨hQ' hx.1, notMem_pendingMaterial hx (Or.inr rfl)⟩) e₁
    refine h1.trans ((D.residual_next y' hQ'z).trans (ENNReal.ofReal_le_ofReal ?_))
    have hrm : p.S.r n ≤ p.S.r (n + 1) := scale_r_mono p.S (Nat.le_succ n)
    have heps : p.S.eps (n + 1) ≤ p.S.eps n := by
      unfold ScaleParameters.eps
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr0 hrm (by linarith only [hτ])) (by norm_num)
    have hLpos : 0 < p.S.bigL n := div_pos (scale_r_pos p.S _) hr0
    have hLmono : p.S.bigL n ≤ p.S.bigL (n + 1) := by
      have hodd (k : ℕ) : p.S.bigL k = (3 : ℝ) ^ (p.S.m (k + 1) - p.S.m k) := by
        unfold ScaleParameters.bigL ScaleParameters.r
        rw [pow_sub₀ (3 : ℝ) (by norm_num) (excess_scale_m_mono p.S (Nat.le_succ k)),
          div_eq_mul_inv]
      have hlow (k : ℕ) := (scale_T_bounds hS k).1
      rw [hodd, hodd]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hceil (m : ℕ) : p.S.m (m + 1) =
          ⌈(1 + p.K.tau p.α / 2) * (p.S.m m : ℝ)⌉₊ := rfl
      have hstep (a b : ℕ) (hab : a ≤ b) :
          ⌈(1 + p.K.tau p.α / 2) * (a : ℝ)⌉₊ + b ≤
            ⌈(1 + p.K.tau p.α / 2) * (b : ℝ)⌉₊ + a := by
        have hsplit (m : ℕ) : ⌈(1 + p.K.tau p.α / 2) * (m : ℝ)⌉₊ =
            ⌈p.K.tau p.α / 2 * (m : ℝ)⌉₊ + m := by
          rw [add_mul, one_mul, add_comm,
            Nat.ceil_add_natCast (mul_nonneg (by linarith only [hτ]) (Nat.cast_nonneg _))]
        have h := Nat.ceil_mono (mul_le_mul_of_nonneg_left
          (show (a : ℝ) ≤ b by exact_mod_cast hab)
          (show 0 ≤ p.K.tau p.α / 2 by linarith only [hτ]))
        rw [hsplit, hsplit]
        omega
      have h := hstep (p.S.m n) (p.S.m (n + 1)) (excess_scale_m_mono p.S (Nat.le_succ n))
      rw [← hceil, ← hceil] at h
      have h1 := excess_scale_m_mono p.S (Nat.le_succ n)
      have h2 := excess_scale_m_mono p.S (Nat.le_succ (n + 1))
      simp only [Nat.succ_eq_add_one] at h1 h2
      omega
    have hL5 : p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) ≤ p.S.bigL n ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hLpos hLmono (by norm_num)
    exact mul_le_mul heps hL5 (Real.rpow_nonneg (hLpos.le.trans hLmono) _)
      (div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num))
  have hdrift : eLpNorm (fun x => vecEuclideanNorm (Δb x)) (d : ℕ) (volume.restrict Q) ≤
      ENNReal.ofReal (p.S.r n ^ (-(15 * p.K.tau p.α))) := by
    have hinc := ((good_succ p kit run n z ω).mp D.good_next).2.1
    have hLle : p.S.bigL n ≤ 3 * p.S.r n ^ (p.K.tau p.α / 2) := by
      have h := (scale_T_bounds hS n).2
      exact (div_le_iff₀ hr0).mpr h
    have h6 : 6 * p.E.cDrift ≤ p.S.r n ^ (2 / 5 * p.K.tau p.α) :=
      scale_const_le hS n hC.drift (tau_div_le hd hτ.le (by linarith only [hτ]))
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hQ')).trans ?_
    exact increment_eLpNorm_le_rpow hd hinc hC.eta hQ'z hbm hLle h6
  have heG := Foundations.EnergyCore.gaugeResidual_norm_le p.S n hd
    (scale_const_le hS n (c := 60) (le_trans (by norm_num) hC.seed.twenty)
      (tau_div_le hd hτ.le (by linarith only [hτ])))
    (by
      have h := (scale_T_bounds hS n).2
      exact (div_le_iff₀ hr0).mpr h)
    (Q := Q) (D₀ := Q \ stageF p run ω n Q) hD0meas sdiff_subset
    (χ := χ) (ρ := (run.state n ω).fields.rho) (e₀ := e₀) (e₁ := e₁) (b := Δb) (G := G)
    (by
      filter_upwards [ae_restrict_mem hD0meas, ae_restrict_of_ae hrhob, hGae]
        with x hx hrho hG'
      exact ⟨(hχbounds x hx).1, (hχbounds x hx).2, (hposn x).le, (hrho hx).2, hG'⟩)
    hGm hGχm hnew hdrift
  have hlaminv : lam⁻¹ = (1 / 4 * p.S.r n ^ (-p.K.delta1 p.α))⁻¹ := by
    rw [hlam]
    congr 1
    ring
  -- finiteness of the residual norms
  have hfin : eLpNorm (fun x => vecEuclideanNorm (G x)) (d : ℕ)
        (volume.restrict (Q \ stageF p run ω n Q)) +
      eLpNorm (fun x => vecEuclideanNorm (G x) / χ x) (d : ℕ)
        (volume.restrict (Q \ stageF p run ω n Q)) < ∞ := by
    have he₀fin : eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
        vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) < ∞ := by
      have hmem : MemLp (fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) := by
        have hKc : IsCompact (closure Q) := Metric.isCompact_of_isClosed_isBounded
          isClosed_closure hQb.closure
        have : IsFiniteMeasure (volume.restrict (closure Q)) :=
          isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
        have h2d : MemLp (fun x => e₀ x) (2 * d : ℕ) (volume.restrict (closure Q)) := by
          refine MemLp.of_eval fun j => ?_
          have hbd := hrepn.2.2.2.2 _ hQb.closure
          have hρb : MemLp (run.state n ω).fields.rho ∞ (volume.restrict (closure Q)) := by
            obtain ⟨C, hCb⟩ := hKc.exists_bound_of_continuousOn hrepn.1.continuousOn
            exact memLp_top_of_bound hrepn.1.aestronglyMeasurable.restrict C
              (ae_restrict_of_forall_mem hKc.measurableSet hCb)
          have hbj := D.realize.2.2 (p.S.m n) _ hKc j
          have haent (i : Fin d) : MemLp (fun x => ω.a x i j) ∞
              (volume.restrict (closure Q)) := by
            have hc : Continuous (fun A : Mat d => A i j) :=
              (continuous_apply j).comp (continuous_apply i)
            refine memLp_top_of_bound
              (hc.comp_aestronglyMeasurable D.realize.1).restrict p.Lam ?_
            filter_upwards [ae_restrict_of_ae D.realize.2.1] with x hx
            have hell : IsEllipticMatrix 1 p.Lam (ω.a x) :=
              ⟨one_pos, hC.contrast.lam,
                fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
            have hop : Foundations.OpNormLE (ω.a x) p.Lam := fun ξ =>
              vecEuclideanNorm_matVecMul_le_of_isEllipticMatrix hell ξ
            rw [Real.norm_eq_abs]
            exact Foundations.abs_apply_le_of_opNormLE hop i j
          have hterm1 : MemLp (fun x => ∑ i, ω.a x i j *
              (run.state n ω).fields.drho x i) (2 * d : ℕ)
              (volume.restrict (closure Q)) :=
            memLp_finsetSum _ fun i _ => (haent i).fun_mul (hbd.1 i)
          have hterm2 : MemLp (fun x => (run.state n ω).fields.rho x *
              ω.b (p.S.m n) x j) (2 * d : ℕ) (volume.restrict (closure Q)) :=
            hρb.fun_mul hbj
          have hterm3 : MemLp (fun x => ∑ i, (run.state n ω).fields.dh i j x i)
              (2 * d : ℕ) (volume.restrict (closure Q)) :=
            memLp_finsetSum _ fun i _ => hbd.2 i j i
          exact (hterm1.add hterm2).sub hterm3
        have hdle : ((d : ℕ) : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (show d ≤ 2 * d by omega)
        have h := (h2d.mono_exponent hdle).mono_measure
          (Measure.restrict_mono_set volume subset_closure)
        refine h.of_le_mul (c := Real.sqrt d) he₀m.restrict
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact vecEuclideanNorm_le_sqrt_natCast_mul_norm _
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hD0meas]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hmem
    have hRhs : ENNReal.ofReal (80 * p.S.r n ^ p.K.delta1 p.α) *
        (eLpNorm ((Q \ stageF p run ω n Q).indicator fun x =>
            vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) +
          ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)))) < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨he₀fin, ENNReal.ofReal_lt_top⟩)
    have h := heG.trans_lt hRhs
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.mul_top] at h
    · exact h.false
    refine (ENNReal.ofReal_pos.mpr (inv_pos.mpr ?_)).ne'
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hr0 _)
  have hGmem : MemLp (fun x => vecEuclideanNorm (G x)) (d : ℕ)
      (volume.restrict (cube y ℓ \ stageF p run ω n Q)) :=
    le_self_add.trans_lt hfin
  have hGχmem : MemLp (fun x => vecEuclideanNorm (G x) / χ x) (d : ℕ)
      (volume.restrict (cube y ℓ \ stageF p run ω n Q)) :=
    le_add_self.trans_lt hfin
  have hM1 : 1 ≤ faceM CE CG := le_max_left _ _
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ₁
  -- `l.S` at stage `n + 1`
  have hmain := hL (n + 1) (run.state (n + 1) ω).labels D.admissible y ℓ σ hℓ hσ0
    (stageF p run ω n Q) hFclosed hFsub ap am hCGp hCGm Im Iu
    (fun β hβ => hIH (Finset.mem_coe.mpr (Finset.mem_filter.mp hβ).1))
    (fun β hβ => hIH (Finset.mem_coe.mpr (Finset.mem_filter.mp hβ).1))
    hS1m hS1u (faceM CE CG) Kp Km hM1 hKp hKm (hKsub Kp hKpsub) (hKsub Km hKmsub)
    Aplus Aminus hAp hAm (hp1 Aplus hAp) (hm1 Aminus hAm) hp2 hm2
    (by
      rintro co Kc (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) u' v' uu vv h
      · exact hp3 u' v' uu vv h
      · exact hm3 u' v' uu vv h)
    lam hlam0 hlam1 hS3 χ Dχ jj Dj hWχ hWj hgauge G rfl hGmem hGχmem u v
  refine hmain.trans (mul_le_mul_right (add_le_add (add_le_add le_rfl ?_) ?_) _)
  swap
  · rw [hlaminv]
    exact heG
  -- the value term `e.en.value`
  have hflatIu : (cube y ℓ \ stageF p run ω n Q) \ (⋃ β ∈ Iu,
      closedEBall β.center (6 * (cRad d * β.radius))) = stageFlat p run ω n Q := by
    unfold stageFlat
    congr 1
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, hIu, Finset.mem_filter, hImem, exists_prop]
    exact ⟨fun ⟨β, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ => ⟨β, ⟨h1, h2, h3, h4⟩, h5⟩,
      fun ⟨β, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨β, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩⟩
  rw [hflatIu]
  have hvol0 : volume Q ≠ 0 := by
    change volume (cube y ℓ) ≠ 0
    rw [DriftLimit.volume_cube]
    exact (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hℓ) _).ne'
  have hvoltop : volume Q ≠ ∞ := by
    change volume (cube y ℓ) ≠ ∞
    rw [DriftLimit.volume_cube]
    exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  set a' := gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h with ha'
  set χ' : Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x with hχ'
  set j' : Vec d → Mat d := fun x => (run.upd n ω).h x -
    χ' x • (run.state n ω).fields.h x with hj'
  have haeval : ∀ᵐ x ∂volume.restrict Q, x ∈ stageFlat p run ω n Q →
      matOpNorm (am x) ≤ 2 ∧ matOpNorm (a' x) ≤ 2 ∧
      a' x = χ' x • am x - j' x ∧ ap x = c.gAll n w x • a' x - c.hAddAll kit n w x ∧
      |χ' x - 1| + matOpNorm (j' x) ≤ p.S.r n ^ (-p.K.tau p.α / 2) * p.S.eps n := by
    have hchain := D.removed_chain hG
    have hvext := hG.vext n _ (D.admissible_at (Nat.le_succ n))
    refine ae_restrict_of_ae ?_
    filter_upwards [D.off_removed hd hC.contrast, D.upd_coeff, hcoef,
      (D.update_small hd hG hS).2, hvext] with x hoff hupc hco hsmall hv hx
    have hx0 := hflatsub hx
    have hU : x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels :=
      Set.disjoint_left.mp hflatU hx
    have hW4 : x ∉ dilatedSet p n (run.state n ω).labels 4 := fun h => hU (hchain.2 h)
    have hUn : x ∉ removedSet p n (run.state n ω).labels := fun h => hW4 (hchain.1 h)
    have hold : x ∉ oldObstacle p (run.state n ω).labels := fun h =>
      Set.disjoint_left.mp hflat hx (Or.inl h)
    have hV : x ∈ Vext p (run.state n ω).labels := by
      have h : x ∈ (oldObstacleSet (run.state n ω).labels)ᶜ := hold
      exact (iff_of_eq hv).mpr h
    have hc16 := p.K.cEff_le
    have hnorm {M : Mat d} (h : ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (M - 1) ξ) ≤ 2 * p.K.cEff * vecEuclideanNorm ξ) :
        matOpNorm M ≤ 2 := by
      refine matOpNorm_le_of_opNormLe (by norm_num) fun ξ => ?_
      have hsplit : matVecMul M ξ = matVecMul (M - 1) ξ + ξ := by
        change M *ᵥ ξ = (M - 1) *ᵥ ξ + ξ
        rw [sub_mulVec, one_mulVec, sub_add_cancel]
      rw [hsplit]
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      have h1 := (h ξ).trans (mul_le_mul_of_nonneg_right
        (show 2 * p.K.cEff ≤ 1 by linarith only [hc16]) (vecEuclideanNorm_nonneg ξ))
      linarith only [h1]
    have ham' : am x = (run.state n ω).coeff ω x := heqn hx0
    have hap' : ap x = (run.state (n + 1) ω).coeff ω x := heqs hx0
    refine ⟨?_, hnorm (hupc hW4), ?_, ?_, hsmall hV⟩
    · rw [ham']
      exact hnorm (hoff hUn).2
    · rw [ham', hj']
      change (run.upd n ω).rho x • ω.a x - (run.upd n ω).h x =
        χ' x • ((run.state n ω).fields.rho x • ω.a x - (run.state n ω).fields.h x) -
          ((run.upd n ω).h x - χ' x • (run.state n ω).fields.h x)
      have h2 : χ' x * (run.state n ω).fields.rho x = (run.upd n ω).rho x :=
        div_mul_cancel₀ _ (hposn x).ne'
      rw [smul_sub, smul_smul, h2]
      abel
    · rw [hap', hco]
  have hmeas : AEStronglyMeasurable ((stageFlat p run ω n Q).indicator fun x =>
      matOpNorm (ap x - am x)) (volume.restrict Q) := by
    have hap := (Foundations.isCGData_iff_exists_ellipticOn.mp hCGp).2.2
    have ham := (Foundations.isCGData_iff_exists_ellipticOn.mp hCGm).2.2
    obtain ⟨_, _, h1⟩ := hap
    obtain ⟨_, _, h2⟩ := ham
    refine AEStronglyMeasurable.indicator ?_ hflatmeas
    have toC : Continuous (fun A : Mat d => fun i j : Fin d => A i j) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)
    have ofC : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Mat d) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)
    have h := (toC.comp_aestronglyMeasurable h1.aestronglyMeasurable).sub
      (toC.comp_aestronglyMeasurable h2.aestronglyMeasurable)
    exact excess_continuous_matOpNorm.comp_aestronglyMeasurable
      (ofC.comp_aestronglyMeasurable h)
  exact Foundations.EnergyCore.avgLpNorm_coefficient_change_le p.S n hd hvol0 hvoltop
    haeval hmeas

end IsotropicDrift.Construction

end

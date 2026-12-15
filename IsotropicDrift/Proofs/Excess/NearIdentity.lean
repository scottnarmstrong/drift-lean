/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import PDEFoundation.Ambient.CoefficientField

/-! # The coefficients are near the identity off the obstacle (Section 12)

Replaced points carry a scalar close to `1`. A point of the removed set which is not replaced lies
within `1.51 r̃_β` of an interior label, hence in the obstacle `K^{(1.6)}`. Elsewhere the contrast
of the environment and the bounds on `ρ - 1` and `h` apply. -/

public section

open MeasureTheory Set PDE Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The contrast bound `|a - Id| ≤ c_eff / 4` of `d.induction`, from ellipticity with a small
upper constant. -/
theorem ae_contrast {ω : Realization d} {Lam c : ℝ} (hω : InRealizationSpace Lam ω)
    (h1 : 1 ≤ Lam) (hc : 0 ≤ c) (hLam : Lam ≤ 1 + c ^ 2 / 16) (hc1 : c ≤ 1) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (ω.a x - 1) ξ) ≤ c / 4 * vecEuclideanNorm ξ := by
  filter_upwards [hω.2.1] with x hx ξ
  have hA : IsEllipticMatrix 1 Lam (ω.a x) :=
    ⟨one_pos, h1, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
  have henergy := vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix hA ξ
  have hlow := (hx ξ).1
  have hLam2 : Lam ≤ 2 := by
    have : c ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul hc1 hc1 hc zero_le_one).trans_eq (one_mul 1)
    linarith only [hLam, this]
  have hsplit : matVecMul (ω.a x - 1) ξ = matVecMul (ω.a x) ξ - ξ := by
    change (ω.a x - 1) *ᵥ ξ = ω.a x *ᵥ ξ - ξ
    rw [sub_mulVec, one_mulVec]
  have hexpand : vecNormSq (matVecMul (ω.a x) ξ - ξ) =
      vecNormSq (matVecMul (ω.a x) ξ) - 2 * vecDot ξ (matVecMul (ω.a x) ξ) + vecNormSq ξ := by
    set η := matVecMul (ω.a x) ξ
    change (η - ξ) ⬝ᵥ (η - ξ) = η ⬝ᵥ η - 2 * (ξ ⬝ᵥ η) + ξ ⬝ᵥ ξ
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm η ξ]
    ring
  have hsq : vecNormSq (matVecMul (ω.a x - 1) ξ) ≤ (c / 4) ^ 2 * vecNormSq ξ := by
    rw [hsplit, hexpand]
    have h2 : (Lam - 2) * vecDot ξ (matVecMul (ω.a x) ξ) ≤ (Lam - 2) * vecNormSq ξ :=
      mul_le_mul_of_nonpos_left hlow (by linarith only [hLam2])
    have h3 := mul_le_mul_of_nonneg_right (show Lam - 1 ≤ (c / 4) ^ 2 by
      rw [div_pow]; norm_num; linarith only [hLam]) (vecNormSq_nonneg ξ)
    linarith only [henergy, h2, h3]
  unfold vecEuclideanNorm
  rw [show c / 4 * Real.sqrt (vecNormSq ξ) = Real.sqrt ((c / 4) ^ 2 * vecNormSq ξ) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt hsq

/-- The gauged coefficient is within `c/4 · ρ + B` of the identity when `|ρ - 1| + |h| ≤ B`. -/
theorem opNormLe_gauged_sub_one {a h : Mat d} {ρ c B : ℝ} (hρ : 0 ≤ ρ)
    (ha : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (a - 1) ξ) ≤ c / 4 * vecEuclideanNorm ξ)
    (hh : ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul h ξ) ≤ (B - |ρ - 1|) * vecEuclideanNorm ξ) :
    ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (ρ • a - h - 1) ξ) ≤
      (ρ * (c / 4) + B) * vecEuclideanNorm ξ := by
  intro ξ
  have hsplit : matVecMul (ρ • a - h - 1) ξ =
      ρ • matVecMul (a - 1) ξ + ((ρ - 1) • ξ + -matVecMul h ξ) := by
    change (ρ • a - h - 1) *ᵥ ξ = ρ • ((a - 1) *ᵥ ξ) + ((ρ - 1) • ξ + -(h *ᵥ ξ))
    simp only [sub_mulVec, smul_mulVec, one_mulVec, smul_sub, sub_smul, one_smul]
    abel
  rw [hsplit]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  have h1 : vecEuclideanNorm (ρ • matVecMul (a - 1) ξ) ≤
      ρ * (c / 4) * vecEuclideanNorm ξ := by
    rw [vecEuclideanNorm_smul, abs_of_nonneg hρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha ξ) hρ
  have h2 := vecEuclideanNorm_add_le ((ρ - 1) • ξ) (-matVecMul h ξ)
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_neg] at h2
  have h3 := hh ξ
  rw [sub_mul] at h3
  rw [add_mul]
  linarith only [h1, h2, h3]

/-- The labels of `H` whose detector balls meet `Q` and miss its boundary (`d.face`). -/
@[expose] def interiorLabels (K : DimensionalConstants d) (H : Set (Label d)) (Q : Set (Vec d)) :
    Set (Label d) :=
  {β ∈ H | (eBall β.center (K.rSep * β.radius) ∩ Q).Nonempty ∧
    ¬ (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty}

/-- The nominal balls `(x_β, r̃_β)` of a set of labels. -/
@[expose] def nominalBalls (I : Set (Label d)) : Set (LBall d) :=
  (fun β : Label d => (⟨β, β.center, β.radius⟩ : LBall d)) '' I

/-- The scales at which `d.obstacle`(b) applies: the buffer and sandwich of the fixed obstacle
on the nominal balls of any subfamily. -/
@[expose] def ObstacleFacts {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ I ⊆ H, ∀ t : ℝ,
    1.05 ≤ t → t ≤ 2.50 →
      listUnion t (nominalBalls I) ⊆ fixedObstacle t (nominalBalls I) ∧
        fixedObstacle t (nominalBalls I) ⊆
          listUnion ((1 + 10 * Real.sqrt (gHole S)) * t) (nominalBalls I)

/-- `ObstacleFacts` holds at all admissible scales. -/
theorem forHierarchyScales_obstacleFacts (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ObstacleFacts S := by
  have h := fixed_sandwich (d := d) hd
  refine h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h =>
    h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => ?_
  intro K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd
  refine (h K h1 h2 h3 h4 h5 E h6 h7 h8 α hα hαd).mono fun _ h => h.mono fun _ h S hS => ?_
  intro n H hH I hI t ht1 ht2
  have hcA : 1 ≤ cAttach d := enlargement_cAttach_one_le d
  refine h S hS n H hH 1 le_rfl (by linarith only [hcA]) (nominalBalls I) ?_ t ht1 ht2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
    exact congrArg (fun β : Label d => (⟨β, β.center, β.radius⟩ : LBall d)) he
  · rintro _ ⟨β, hβ, rfl⟩
    have hr := (hH.1.1 β (hI hβ)).1
    refine ⟨hI hβ, le_rfl, (one_mul β.radius).ge, ?_⟩
    change vecEuclideanNorm (β.center - β.center) ≤ 1 * β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, one_mul]
    exact hr.le

/-- Section 12: the inner and outer obstacle of a pair built on the interior labels. -/
theorem obstacle_pair_bounds {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    (hF : ObstacleFacts S) (hg : gHole S ≤ 1 / 100000000) {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {I : Set (Label d)} (hI : I ⊆ H) (hIfin : I.Finite) :
    (⋃ β ∈ I, eBall β.center (1.6 * β.radius)) ⊆
        closure (fixedObstacle 1.6 (nominalBalls I)) ∧
      closure (fixedObstacle 2.50 (nominalBalls I)) ⊆
        ⋃ β ∈ I, closedEBall β.center (6 * (cRad d * β.radius)) := by
  constructor
  · refine Subset.trans ?_ subset_closure
    refine Subset.trans ?_ (hF n H hH I hI 1.6 (by norm_num) (by norm_num)).1
    refine iUnion₂_subset fun β hβ x hx => ?_
    exact mem_iUnion₂.mpr ⟨_, ⟨β, hβ, rfl⟩, hx⟩
  · refine closure_minimal ?_ (hIfin.isClosed_biUnion fun β _ =>
      isClosed_Iic.preimage (continuous_vecEuclideanNorm.comp
        (continuous_id.sub continuous_const)))
    refine (hF n H hH I hI 2.50 (by norm_num) le_rfl).2.trans (iUnion₂_subset ?_)
    rintro _ ⟨β, hβ, rfl⟩ x hx
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) ≤ 6 * (cRad d * β.radius)
    change vecEuclideanNorm (x - β.center) <
      (1 + 10 * Real.sqrt (gHole S)) * 2.50 * β.radius at hx
    have hr := (hH.1.1 β (hI hβ)).1
    have hs : Real.sqrt (gHole S) ≤ 1 / 10000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hg.trans_eq (by norm_num)⟩
    have hc : (6 : ℝ) ≤ cRad d := by
      unfold cRad
      have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [this]
    have h1 : (1 + 10 * Real.sqrt (gHole S)) * 2.50 ≤ 6 * cRad d := by
      linarith only [hs, hc]
    refine hx.le.trans ((mul_le_mul_of_nonneg_right h1 hr.le).trans_eq ?_)
    ring

/-- Section 12. The cube coefficient of a state is near the identity off `K^{(1.6)}`, once the scalar
is close to `1` and the contrast bound holds off the removed set `U`. -/
theorem isNearIdentityOff_cubeCoeff {p : ConstructionParams d} {ω : Realization d}
    {st : State d} {D : Set (Hole d)} {σ : ℝ} {y : Vec d} {R : ℝ}
    (hCG : IsCGData (cube y R) (cubeCoeff p.K D st ω σ (cube y R)))
    (hσ : |σ - 1| ≤ 2 * p.K.cEff) {U Kset : Set (Vec d)}
    (hU : U ⊆ ⋃ β ∈ st.labels, eBall β.center (1.51 * β.radius))
    (hr : ∀ β ∈ st.labels, 0 ≤ β.radius) (hKm : MeasurableSet Kset)
    (hK : (⋃ β ∈ interiorLabels p.K st.labels (cube y R),
      eBall β.center (1.6 * β.radius)) ⊆ Kset)
    (hoff : ∀ᵐ x ∂volume, x ∉ U → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.coeff ω x - 1) ξ) ≤
        2 * p.K.cEff * vecEuclideanNorm ξ) :
    IsNearIdentityOff p.K.cEff (cube y R) Kset
      (cubeCoeff p.K D st ω σ (cube y R)) := by
  classical
  obtain ⟨hQo, _, μ, M, hell⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hCG
  refine ⟨hell.aestronglyMeasurable, ⟨M, hell.bound⟩, ⟨μ, hell.pos, hell.elliptic⟩, ?_⟩
  filter_upwards [ae_restrict_mem (hQo.measurableSet.diff hKm), ae_restrict_of_ae hoff]
    with x hx hbound
  intro ξ
  have hscalar : vecEuclideanNorm (matVecMul (σ • (1 : Mat d) - 1) ξ) ≤
      2 * p.K.cEff * vecEuclideanNorm ξ := by
    have he : matVecMul (σ • (1 : Mat d) - 1) ξ = (σ - 1) • ξ := by
      change (σ • (1 : Mat d) - 1) *ᵥ ξ = _
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_smul, one_smul]
    rw [he, vecEuclideanNorm_smul]
    exact mul_le_mul_of_nonneg_right hσ (vecEuclideanNorm_nonneg _)
  unfold cubeCoeff faceModified
  dsimp only
  split_ifs with hface hpend
  · exact hscalar
  · exact hscalar
  · refine hbound (fun hxU => ?_) ξ
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp (hU hxU)
    have hrβ := hr β hβ
    have hc : (6 : ℝ) ≤ cRad d := by
      unfold cRad
      have : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      linarith only [this]
    have hx151 : vecEuclideanNorm (x - β.center) < 1.51 * β.radius := hxβ
    have h4 : x ∈ eBall β.center (4 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius)
      have h := mul_le_mul_of_nonneg_right
        (show (1.51 : ℝ) ≤ 4 * cRad d by linarith only [hc]) hrβ
      rw [mul_assoc] at h
      exact hx151.trans_le h
    have hdet : x ∈ eBall β.center (p.K.rSep * β.radius) := by
      change vecEuclideanNorm (x - β.center) < p.K.rSep * β.radius
      have h := mul_le_mul_of_nonneg_right
        (show (1.51 : ℝ) ≤ p.K.rSep by linarith only [hc, p.K.rSep_ge]) hrβ
      exact hx151.trans_le h
    have hnf : ¬ (eBall β.center (p.K.rSep * β.radius) ∩ frontier (cube y R)).Nonempty := by
      intro h
      exact hface (mem_iUnion₂.mpr ⟨β, hβ, mem_iUnion.mpr ⟨h, hx.1, h4⟩⟩)
    refine hx.2 (hK (mem_iUnion₂.mpr ⟨β, ⟨hβ, ⟨x, hdet, hx.1⟩, hnf⟩, ?_⟩))
    change vecEuclideanNorm (x - β.center) < 1.6 * β.radius
    exact hx151.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hrβ)

end IsotropicDrift.Construction

end

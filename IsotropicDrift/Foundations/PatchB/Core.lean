/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchB.Strong
import IsotropicDrift.Foundations.PatchB.Basics
import IsotropicDrift.Foundations.PatchB.Linear
public import IsotropicDrift.Foundations.PatchB.Operator
import IsotropicDrift.Foundations.PatchB.Shift
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.RoughGradient.Embedding
import IsotropicDrift.Foundations.PatchCore.Transfer
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# `l.patch`(b) at one hole, from `l.patch`(a) (Section 11)

The Neumann series of Section 11 gives `F = (1 + d_F) 𝐯`, hence the solution `u = 1 + d_F`; the
bounds follow from `l.patch`(a) with `½ C_d`. Uniqueness of `u` among all `H¹`-solutions and the
maximum bound for `w` are hypotheses here (Section 11).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ}

section FromA

variable {C : ℝ} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {H : Set (Label d)} {tr : ℕ}
  {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {h : Vec d → Mat d}

/-- The estimate of `l.patch`(a) for the data `(F, 0, 0)`, as a statement on the Dirichlet solution. -/
theorem strong_response (hA : PatchAStrongAt C p kit n H tr D a ρ h)
    {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
      IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF ∧
      ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume ≤
        ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          vecLpNorm (2 * d : ℕ) D.carrier F := by
  obtain ⟨-, hmain⟩ := hA
  obtain ⟨⟨out, hout⟩, hall⟩ := hmain F _ _ _ (patchData_zero D _ hF)
  obtain ⟨-, dF, DdF, -, -, -, hsol, hloc, -, -, -, -, -, -, -, -, -, -, -, -, hbound, -⟩ :=
    hall out hout
  exact ⟨dF, DdF, hsol, hloc, le_trans le_self_add (le_trans le_self_add hbound)⟩

theorem matTVec_zero (A : Mat d) : matTVec A (fun _ => 0) = 0 := by
  funext i
  simp [matTVec, matVecMul]

theorem vecLpNorm_zero_field (q : ℝ≥0∞) (S : Set (Vec d)) :
    vecLpNorm q S (fun _ => (0 : Vec d)) = 0 := by
  simp [vecLpNorm, vecEuclideanNorm, vecNormSq, vecDot]

/-- The remaining conclusions of `l.patch`(a) for the data `(F, 0, 0)` and any output. -/
theorem strong_out (hA : PatchAStrongAt C p kit n H tr D a ρ h)
    {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) D.carrier F) (out : PatchOut d)
    (hout : IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F (fun _ => 0) (fun _ => 0)
      (fun _ => 0) out) :
    ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
      (out.w =ᵐ[volume.restrict D.carrier] dF) ∧ AEStronglyMeasurable out.w volume ∧
      ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
        ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          vecLpNorm (2 * d : ℕ) D.carrier F ∧
      ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * D.rootRadius) \
          (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
        ENNReal.ofReal (matNorm (out.P x)) ≤
          ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * D.rootRadius ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F) := by
  obtain ⟨-, hmain⟩ := hA
  obtain ⟨-, hall⟩ := hmain F _ _ _ (patchData_zero D _ hF)
  obtain ⟨-, dF, DdF, -, -, -, hsol, -, hwD, -, -, -, -, -, -, hwL, -, -, -, -, hbound, hPb⟩ :=
    hall out hout
  refine ⟨dF, DdF, hsol, ?_, hwL.aestronglyMeasurable, ?_, ?_⟩
  · filter_upwards [hwD] with x hx
    simpa using hx
  · exact le_trans le_add_self hbound
  · filter_upwards [hPb] with x hx hxm
    refine (hx hxm).trans (mul_le_mul_right ?_ _)
    have h0 : vecIndicator (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
        (fun y => matTVec (gaugedCoeff a ρ h y) ((fun _ => (0 : Vec d)) y) +
          (fun _ => (0 : Vec d)) y) = fun _ => 0 := by
      funext y i
      simp only [vecIndicator]
      split_ifs <;> simp [matTVec, matVecMul]
    rw [h0, vecLpNorm_zero_field, add_zero]

theorem le_ofReal_rpow_mul_of_le {R : ℝ} (hR : 0 < R) {x y : ℝ≥0∞}
    (h : ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * x ≤ y) :
    x ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * y := by
  calc x = ENNReal.ofReal (R ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR]
        simp
    _ ≤ _ := by gcongr

end FromA

section Main

variable {C : ℝ} {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {H : Set (Label d)} {tr : ℕ}
  {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d} {h : Vec d → Mat d}
  {Dh : Fin d → Fin d → Vec d → Vec d}

private theorem ball_isBounded (x : Vec d) (r : ℝ) : Bornology.IsBounded (eBall x r) :=
  Metric.isBounded_ball.subset (fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans_lt (show vecEuclideanNorm (y - x) < r from hy))

/-- The Neumann step of Section 11: a fixed point `F = (1 + d_F) 𝐯` with `‖F‖ ≤ (4/3) ‖𝐯‖`, from the
estimate of `l.patch`(a) with `½ C_d`. -/
theorem patch_b_fixed_point (hd : 3 ≤ d) (hp : PatchHyp p C n H tr D a ρ Dρ h Dh)
    (hR : 0 < D.rootRadius) (hDm : MeasurableSet D.carrier)
    (hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius))
    (hA : PatchAStrongAt C p kit n H tr D a ρ h)
    {vv : Vec d → Vec d} (hvv : VecMemLp (2 * d : ℕ) D.carrier vv)
    (hκ : p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
      (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2) :
    ∃ (F : Vec d → Vec d) (dF : Vec d → ℝ), VecMemLp (2 * d : ℕ) D.carrier F ∧
      IsResponse (eBall D.rootCenter (1.8 * D.rootRadius)) D.carrier
        (fun x => (gaugedCoeff a ρ h x).transpose) F dF ∧
      (F =ᵐ[volume.restrict D.carrier] fun x => (1 + dF x) • vv x) ∧
      vecLpNorm (2 * d : ℕ) D.carrier F ≤ ENNReal.ofReal (4 / 3) *
        vecLpNorm (2 * d : ℕ) D.carrier vv := by
  have : Fact (1 ≤ ((2 * d : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * d)⟩
  have hcD : 0 < p.E.cDepth := zero_lt_one.trans_le p.E.one_le_cDepth
  have hBfin : volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤ :=
    (ball_isBounded _ _).measure_lt_top.ne
  obtain ⟨μ, Mc, hμ, hcoef⟩ := PatchCore.patch_coeff_transpose_boundedCoercive hp
  refine exists_neumann_solution (B := eBall D.rootCenter (1.8 * D.rootRadius))
    (A := fun x => (gaugedCoeff a ρ h x).transpose) (M := D.rootRadius ^ (1 / 2 : ℝ) *
      (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α))) hDm ?_ ?_ ?_ hvv ?_
  · have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
    exact mul_nonneg (Real.rpow_nonneg hR.le _) (mul_nonneg (by positivity)
      (Real.rpow_nonneg hr.le _))
  · intro F hF
    obtain ⟨dF, DdF, hsol, -, hb⟩ := strong_response hA hF
    refine ⟨dF, ⟨DdF, hsol⟩, ?_⟩
    calc eLpNorm dF ⊤ (volume.restrict D.carrier) ≤ eLpNorm dF ⊤ volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ _ := le_ofReal_rpow_mul_of_le hR hb
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  · intro F hF dF dF' ⟨Du, hu⟩ ⟨Du', hu'⟩
    obtain ⟨h1, -⟩ := PatchCore.patch_dirichlet_unique hd (eBall_isOpen _ _)
      (ball_isBounded _ _) hμ hcoef (memVectorL2On_vecIndicator (by omega) hDm hBfin hF) hu hu'
    exact ae_restrict_of_ae_restrict_of_subset hDB h1
  · have hm : D.rootRadius ^ (1 / 2 : ℝ) * (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
        (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal =
        1 / 2 * (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
          (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal) := by ring
    rw [hm]
    linarith only [hκ]

theorem ofReal_mul_le_of_le {k k' : ℝ} (hk : k ≤ k') {x y : ℝ≥0∞} (h : x ≤ y) :
    ENNReal.ofReal k * x ≤ ENNReal.ofReal k' * y :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal hk) h

/-- The statement of `l.patch`(b) at one hole, given `l.patch`(a) with `½ C_d`, the uniqueness of the
solution `u` (Section 11) and the maximum bound for `w` (Section 11). -/
theorem patch_b_at (hd : 3 ≤ d) (hp : PatchHyp p C n H tr D a ρ Dρ h Dh)
    (hR : 0 < D.rootRadius) (hDm : MeasurableSet D.carrier)
    (hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius))
    (hA : PatchAStrongAt C p kit n H tr D a ρ h)
    (hU : ∀ vv : Vec d → Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
      p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
      ∀ (u u' : Vec d → ℝ) (Du Du' : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u Du →
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose)
          (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          u' Du' →
        u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u ∧
          Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du)
    (hW : ∀ (F : Vec d → Vec d) (out : PatchOut d),
      IsPatchOut p kit n H tr D (gaugedCoeff a ρ h) F (fun _ => 0) (fun _ => 0) (fun _ => 0)
        out → AEStronglyMeasurable out.w volume →
      ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
          (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        eLpNorm out.w ⊤ volume ≤
          eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))) :
    PatchBBodyAt C p kit n H tr D a ρ h := by
  unfold PatchBBodyAt
  intro c R vv hvv hκ
  have hcD : 0 < p.E.cDepth := zero_lt_one.trans_le p.E.one_le_cDepth
  have hBfin : volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤ :=
    (ball_isBounded _ _).measure_lt_top.ne
  obtain ⟨μ, Mc, hμ, hcoef⟩ := PatchCore.patch_coeff_transpose_boundedCoercive hp
  obtain ⟨F, dF, hFmem, ⟨DdF, hsolF⟩, hFeq, hFnorm⟩ :=
    patch_b_fixed_point hd hp hR hDm hDB hA hvv hκ
  have hflux := vecIndicator_ae_congr hDm hFeq (eBall D.rootCenter (1.8 * D.rootRadius))
  have hsolu := isDirichletSolution_congr_flux hsolF hflux
  have hsol1 := isDirichletSolution_one_add hBfin hsolu
  have hq1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hrpow : 0 ≤ p.S.r n ^ (2 * p.K.delta1 p.α) := Real.rpow_nonneg hr.le _
  have hRpow : 0 ≤ D.rootRadius ^ (1 / 2 : ℝ) := Real.rpow_nonneg hR.le _
  have hmfin : vecLpNorm (2 * d : ℕ) D.carrier vv ≠ ⊤ :=
    (RoughGradient.memLp_vecEuclideanNorm hvv).eLpNorm_ne_top
  have huniq : ∀ {F₁ : Vec d → Vec d}, VecMemLp (2 * d : ℕ) D.carrier F₁ →
      ∀ {u₁ u₂ : Vec d → ℝ} {Du₁ Du₂ : Vec d → Vec d},
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F₁)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) u₁ Du₁ →
      IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
        (fun x => (gaugedCoeff a ρ h x).transpose) (vecIndicator D.carrier F₁)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) u₂ Du₂ →
      u₁ =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] u₂ ∧
        Du₁ =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))] Du₂ :=
    fun hF₁ _ _ _ _ h₁ h₂ => PatchCore.patch_dirichlet_unique hd (eBall_isOpen _ _)
      (ball_isBounded _ _) hμ hcoef (memVectorL2On_vecIndicator (by omega) hDm hBfin hF₁) h₁ h₂
  obtain ⟨dF2, DdF2, hsol2, hloc2, hb2⟩ := strong_response hA hFmem
  obtain ⟨hdd, hDD⟩ := huniq hFmem hsolF hsol2
  have hloc : IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * D.rootRadius)) (2 * d : ℕ) dF DdF :=
    PatchCore.isW1pLocOnWithGrad_congr_ae hloc2 hdd.symm hDD.symm
  -- the maximum bound for `d_F`
  have hA1 : ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
      eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤
      ENNReal.ofReal (2 / 3 * (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α))) *
        vecLpNorm (2 * d : ℕ) D.carrier vv := by
    calc _ = ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
          eLpNorm dF2 ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) := by
          rw [eLpNorm_congr_ae hdd]
      _ ≤ ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm dF2 ⊤ volume := by
          exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
      _ ≤ _ := hb2
      _ ≤ ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          (ENNReal.ofReal (4 / 3) * vecLpNorm (2 * d : ℕ) D.carrier vv) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hNfin : eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'] at hA1
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmfin) (top_le_iff.mp hA1)
  have hNreal : (eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))).toReal ≤
      2 / 3 * (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
        (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal) := by
    have h1 := le_ofReal_rpow_mul_of_le hR hA1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmfin)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hRpow,
      ENNReal.toReal_ofReal (by positivity)] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hae : ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)),
      |dF x| ≤ (eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))).toReal := by
    have h := enorm_ae_le_eLpNormEssSup dF (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))
    rw [← eLpNorm_exponent_top hsolF.2.2.2.1.aestronglyMeasurable] at h
    filter_upwards [h] with x hx
    have := ENNReal.toReal_mono hNfin hx
    simpa only [toReal_enorm, Real.norm_eq_abs] using this
  refine ⟨fun x => 1 + dF x, DdF, hsol1, ?_, ?_, ?_, ?_, ?_⟩
  · exact isW1pLocOnWithGrad_one_add hq1 hloc hsol1.2.2.2.2.2.1
  · exact fun u' Du' hu' => hU vv hvv hκ _ _ _ _ hsol1 hu'
  · filter_upwards [hae] with x hx
    have := abs_le.mp hx
    show 0 < 1 + dF x
    linarith only [this.1, hNreal, hκ]
  · have e : (fun x => (1 + dF x) - 1) = dF := funext fun x => by ring
    show ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) *
      eLpNorm (fun x => (1 + dF x) - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) ≤ _
    rw [e]
    refine hA1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have := mul_nonneg hcD.le hrpow
    linarith only [this]
  · intro out hout
    have hF'mem : VecMemLp (2 * d : ℕ) D.carrier (fun x => (1 + dF x) • vv x) :=
      vecMemLp_congr hFmem hFeq
    have hnormF' : vecLpNorm (2 * d : ℕ) D.carrier (fun x => (1 + dF x) • vv x) =
        vecLpNorm (2 * d : ℕ) D.carrier F := (vecLpNorm_congr hFeq).symm
    obtain ⟨dF3, DdF3, hsol3, hwD3, hwm, hEb, hPb⟩ := strong_out hA hF'mem out hout
    obtain ⟨h34, -⟩ := huniq hF'mem hsolu hsol3
    obtain ⟨dF4, DdF4, hsol4, hle4⟩ := hW _ out hout hwm
    obtain ⟨h44, -⟩ := huniq hF'mem hsolu hsol4
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hwD3, ae_restrict_of_ae_restrict_of_subset hDB h34] with x h1 h2
      show 1 + out.w x = 1 + dF x
      rw [h1, h2]
    · calc eLpNorm (fun x => out.w x) ⊤ volume ≤ _ := hle4
        _ = eLpNorm dF ⊤ (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))) :=
          eLpNorm_congr_ae h44.symm
        _ = _ := by
          congr 1
          funext x
          ring
    · have hcn : 0 < p.E.cDepth ^ (n + 1) := pow_pos hcD _
      have hE0 : vecLpNorm (2 * d : ℕ) Set.univ out.E =
          ENNReal.ofReal (p.E.cDepth ^ (n + 1)) *
            (ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hcn.le, mul_inv_cancel₀ hcn.ne',
          ENNReal.ofReal_one, one_mul]
      rw [hE0]
      calc _ ≤ ENNReal.ofReal (p.E.cDepth ^ (n + 1)) *
            (ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier (fun x => (1 + dF x) • vv x)) :=
            mul_le_mul_right hEb _
        _ ≤ ENNReal.ofReal (p.E.cDepth ^ (n + 1)) *
            (ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              (ENNReal.ofReal (4 / 3) * vecLpNorm (2 * d : ℕ) D.carrier vv)) := by
            rw [hnormF']
            gcongr
        _ = ENNReal.ofReal (p.E.cDepth ^ (n + 1) *
            (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) * (4 / 3)) *
              vecLpNorm (2 * d : ℕ) D.carrier vv := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have h0 : 0 ≤ p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α) := by
              positivity
            have h1 : p.E.cDepth ^ (n + 1) * (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
                (4 / 3) = 2 / 3 * (p.E.cDepth * p.E.cDepth ^ (n + 1) *
                  p.S.r n ^ (2 * p.K.delta1 p.α)) := by ring
            linarith only [h0, h1]
    · filter_upwards [hPb] with x hx hxm
      refine (hx hxm).trans ?_
      have hk : 0 ≤ (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) := Real.rpow_nonneg (by norm_num) _
      calc _ ≤ ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) *
              D.rootRadius ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) *
              (ENNReal.ofReal (4 / 3) * vecLpNorm (2 * d : ℕ) D.carrier vv)) := by
            rw [hnormF']
            gcongr
        _ = ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) *
              D.rootRadius ^ (1 / 2 : ℝ) * (p.S.r n ^ (2 * p.K.delta1 p.α) * (4 / 3))) *
              vecLpNorm (2 * d : ℕ) D.carrier vv := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have h0 : 0 ≤ (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
                D.rootRadius ^ (1 / 2 : ℝ) := by positivity
            have h1 : 1 / 2 * (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * D.rootRadius ^ (1 / 2 : ℝ) *
                (p.S.r n ^ (2 * p.K.delta1 p.α) * (4 / 3)) =
                2 / 3 * ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
                  D.rootRadius ^ (1 / 2 : ℝ)) := by ring
            linarith only [h0, h1]

end Main

end IsotropicDrift.Foundations.PatchB

end

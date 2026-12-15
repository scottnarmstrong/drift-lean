/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import PDEFoundation.Sobolev.WeakDerivative
public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.Gauge.Change
import IsotropicDrift.Foundations.Gauge.Skew

/-!
# The equation for the ratio of two densities (Section 14, (e.mom.veq))

For two gauge pairs `(ρ_b, h_b)` (with drift `b_b`) and `(ρ_h, h_h)` (with drift `b_h`) in
`W^{1,2d}_loc(ℝ^d)`, with `ρ_h` continuous and positive and `h_b`, `h_h` skew, the change of gauge
`l.gauge`(ii) gives `v = ρ_b/ρ_h ∈ W^{1,2d}_loc` and a skew `𝕛 ∈ W^{1,2d}_loc` with
`a_hᵗ∇v - ∇·𝕛 = e_b - v e_h - ρ_b (b_b - b_h)`. Where `e_b = 0` on an open set `Q`, taking the
divergence gives `∇·(a_hᵗ∇v + v D) = 0` weakly in `Q`, with `D = e_h + ρ_h (b_b - b_h)`.
No bound on the coefficient `a` is used, since the flux equals `∇·𝕛` a.e. on `Q`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `D = e_h + ρ_h (b_b - b_h)` of (e.mom.veq) (Section 14), where `e_h` is the residual
of the pair `F = (ρ_h, h_h)` with drift `bh`, and `bb`, `bh` are the drifts `b_{m_b}`, `b_{m_h}`. -/
@[expose] def momRatioDrift (a : Vec d → Mat d) (bb bh : Vec d → Vec d) (F : FieldPair d) :
    Vec d → Vec d :=
  fun x => gaugedDrift a bh F.rho F.drho F.dh x + F.rho x • (bb x - bh x)

/-- The equation of (e.mom.veq), with the divergence of a skew field on the right: where the
column divergence `∇·J` of a skew `J ∈ W^{1,2d}_loc` equals a flux a.e. on an open `Q`, the flux is
weakly divergence free on `Q`, with integrable pairing. -/
theorem momRatio_flux_of_columnDivergence (hd : 0 < d) {Q : Set (Vec d)} (hQ : IsOpen Q)
    {J : Vec d → Mat d} {DJ : Fin d → Fin d → Vec d → Vec d} {G : Vec d → Vec d}
    (hw : ∀ i j, HasWeakGradientOn univ (fun x => J x i j) (DJ i j))
    (hDJ : ∀ i j k, Foundations.MemLpLocOn univ (ENNReal.ofReal (2 * d)) (fun x => DJ i j x k))
    (hskew : ∀ x i j, J x i j = -J x j i)
    (hG : ∀ᵐ x ∂volume.restrict Q, ∀ j, G x j = ∑ i, DJ i j x i)
    (φ : WeakTestFunction Q) :
    IntegrableOn (fun x => vecDot (G x) (fun i => φ.partialDeriv i x)) Q ∧
      ∫ x in Q, vecDot (G x) (fun i => φ.partialDeriv i x) = 0 := by
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_one]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact ENNReal.ofReal_le_ofReal (by linarith only [this])
  have hDloc (i j : Fin d) : LocallyIntegrableOn (fun x => DJ i j x i) Q volume := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ Q
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
    have hm : MemLp (fun x => DJ i j x i) (ENNReal.ofReal (2 * d)) (volume.restrict K) :=
      hDJ i j i K hK (subset_univ _)
    exact hm.integrable hp
  have hint (i j : Fin d) :
      IntegrableOn (fun x => DJ i j x i * φ.partialDeriv j x) Q := by
    have hc : Continuous (fun x => φ.partialDeriv j x) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (fun x => φ.partialDeriv j x) :=
      φ.hasCompactSupport.fderiv_apply ℝ (basisVec j)
    have hsub : tsupport (fun x => φ.partialDeriv j x) ⊆ Q :=
      (tsupport_fderiv_apply_subset ℝ (basisVec j)).trans φ.tsupport_subset
    have h1 := (hDloc i j).integrableOn_compact_subset hsub hs
    have h2 : IntegrableOn (fun x => DJ i j x i * φ.partialDeriv j x)
        (tsupport (fun x => φ.partialDeriv j x)) :=
      h1.mul_continuousOn hc.continuousOn hs
    have h3 : Integrable (fun x => DJ i j x i * φ.partialDeriv j x) := by
      refine h2.integrable_of_forall_notMem_eq_zero fun x hx => ?_
      have h0 : φ.partialDeriv j x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0, mul_zero]
    exact h3.integrableOn
  have hsum : IntegrableOn (fun x => ∑ j, (∑ i, DJ i j x i) * φ.partialDeriv j x) Q := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hint i j
  have he : (fun x => vecDot (G x) (fun i => φ.partialDeriv i x)) =ᵐ[volume.restrict Q]
      fun x => ∑ j, (∑ i, DJ i j x i) * φ.partialDeriv j x := by
    filter_upwards [hG] with x hx
    exact Finset.sum_congr rfl fun j _ => by rw [hx j]
  refine ⟨hsum.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact Foundations.integral_columnDivergence_dot_grad_eq_zero hQ (H := J) (D := DJ)
    (fun i j => (hw i j).restrict hQ (subset_univ _)) (ae_of_all _ hskew) hDloc φ

/-- **(e.mom.veq)** (Section 14). Let `(ρ_b, h_b) = Fb` and `(ρ_h, h_h) = Fh` be
in `W^{1,2d}_loc(ℝ^d)` with skew `h`, `ρ_h` continuous and positive, and let `e_b = 0` a.e. on the
open set `Q` (the paper takes `Q = 5Q_top`). Then `v = ρ_b/ρ_h ∈ W^{1,2d}_loc(ℝ^d)` and
`∇·(a_hᵗ∇v + v D) = 0` weakly in `Q`, where `a_h = ρ_h a - h_h` and
`D = e_h + ρ_h (b_b - b_h)`. -/
theorem ratio_weak_equation (hd : 3 ≤ d) {Q : Set (Vec d)} (hQ : IsOpen Q)
    (a : Vec d → Mat d) (bb bh : Vec d → Vec d) (Fb Fh : FieldPair d)
    (hρb : IsW1pLocWithGrad (2 * d : ℕ) Fb.rho Fb.drho)
    (hhb : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fb.h x i j) (Fb.dh i j))
    (hskb : ∀ x, (Fb.h x).transpose = -Fb.h x)
    (hρh : IsW1pLocWithGrad (2 * d : ℕ) Fh.rho Fh.drho)
    (hhh : ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fh.h x i j) (Fh.dh i j))
    (hskh : ∀ x, (Fh.h x).transpose = -Fh.h x)
    (hcont : Continuous Fh.rho) (hpos : ∀ x, 0 < Fh.rho x)
    (heb : ∀ᵐ x ∂volume.restrict Q, gaugedDrift a bb Fb.rho Fb.drho Fb.dh x = 0) :
    ∃ Dv : Vec d → Vec d,
      IsW1pLocWithGrad (2 * d : ℕ) (fun x => Fb.rho x / Fh.rho x) Dv ∧
      ∀ φ : WeakTestFunction Q,
        IntegrableOn (fun x => vecDot
            (matVecMul (gaugedCoeff a Fh.rho Fh.h x).transpose (Dv x) +
              (Fb.rho x / Fh.rho x) • momRatioDrift a bb bh Fh x)
            (fun i => φ.partialDeriv i x)) Q ∧
          ∫ x in Q, vecDot
            (matVecMul (gaugedCoeff a Fh.rho Fh.h x).transpose (Dv x) +
              (Fb.rho x / Fh.rho x) • momRatioDrift a bb bh Fh x)
            (fun i => φ.partialDeriv i x) = 0 := by
  have he : ENNReal.ofReal (2 * d) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    norm_num
  have hloc {u : Vec d → ℝ} {Du : Vec d → Vec d}
      (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) :
      W1pLoc univ (ENNReal.ofReal (2 * d)) u ∧ HasWeakGradientOn univ u Du ∧
        ∀ i, Foundations.MemLpLocOn univ (ENNReal.ofReal (2 * d)) (fun x => Du x i) := by
    rw [he]
    exact ⟨h.1, h.2.1, fun i K hK _ => h.2.2 K hK i⟩
  have hsk {M : Vec d → Mat d} (h : ∀ x, (M x).transpose = -M x) :
      ∀ x ∈ (univ : Set (Vec d)), ∀ i j, M x i j = -M x j i := fun x _ i j => by
    have := congrFun (congrFun (h x) j) i
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using this
  obtain ⟨Dv, DJ, hv, hwv, hDv, hJ, hwJ, hDJ, hskJ, hid⟩ :=
    Foundations.gauge_change (a := a) (bp := bb) (bm := bh) (ρp := Fb.rho) (ρm := Fh.rho)
      (hp := Fb.h) (hm := Fh.h) hd isOpen_univ
      (hloc hρb).1 (hloc hρh).1 (hloc hρb).2.1 (hloc hρh).2.1 (hloc hρb).2.2 (hloc hρh).2.2
      hcont.continuousOn (fun x _ => hpos x)
      (fun i j => (hloc (hhb i j)).1) (fun i j => (hloc (hhh i j)).1)
      (fun i j => (hloc (hhb i j)).2.1) (fun i j => (hloc (hhh i j)).2.1)
      (fun i j k => (hloc (hhb i j)).2.2 k) (fun i j k => (hloc (hhh i j)).2.2 k)
      (hsk hskb) (hsk hskh)
  refine ⟨Dv, ⟨by rwa [← he], hwv, fun K hK i => ?_⟩, fun φ => ?_⟩
  · rw [← he]
    exact hDv i K hK (subset_univ _)
  refine momRatio_flux_of_columnDivergence (by omega) hQ
    (J := fun x => Fb.h x - (Fb.rho x / Fh.rho x) • Fh.h x) (DJ := DJ) hwJ hDJ
    (fun x i j => hskJ x (mem_univ _) i j) ?_ φ
  have hid' : ∀ᵐ x ∂volume.restrict Q, ∀ j,
      matVecMul (gaugedCoeff a Fh.rho Fh.h x).transpose (Dv x) j - (∑ i, DJ i j x i) =
        gaugedDrift a bb Fb.rho Fb.drho Fb.dh x j -
          Fb.rho x / Fh.rho x * gaugedDrift a bh Fh.rho Fh.drho Fh.dh x j -
          Fb.rho x * (bb x j - bh x j) := by
    have h0 : volumeOn (univ : Set (Vec d)) = volume := Measure.restrict_univ
    rw [h0] at hid
    exact ae_restrict_of_ae (hid.mono fun x hx => hx.2)
  filter_upwards [hid', heb] with x hx h0 j
  have hrel : Fb.rho x = Fb.rho x / Fh.rho x * Fh.rho x := (div_mul_cancel₀ _ (hpos x).ne').symm
  have h1 := hx j
  rw [h0, Pi.zero_apply] at h1
  simp only [momRatioDrift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination h1 - (bb x j - bh x j) * hrel

end IsotropicDrift.Construction

end

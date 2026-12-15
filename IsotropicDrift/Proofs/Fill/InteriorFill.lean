/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.InteriorLpBounds
import IsotropicDrift.Proofs.Fill.InteriorAdjoint
import IsotropicDrift.Proofs.Fill.InteriorSupportLp
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# Interior fills on explicit hierarchy data

The scalar composition and the paired field extensions satisfy the
Sobolev, support, norm and orthogonality clauses simultaneously.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The Sobolev and field clauses of p.fill(i), including both adjoint
pairings and the estimates in all three exponents. -/
theorem hierarchyFillInterior_estimates (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
        IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
        ∀ (Ω : Set (Vec d)), IsOpen Ω → volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
        let Φ := hierarchyScalarFill I 7 7.8 8 9 n
        let E := fillBalls (↑I) 6
        let G := (closure (fillBalls (↑I) 8))ᶜ
        let t := conjExp (4 * d)
        let s : ℝ≥0∞ := (4 * d : ℕ)
        ∃ (L A : (Vec d → Vec d) → Vec d → Vec d),
          (∀ Y, VecMemLp 2 Ω Y →
            L Y =ᵐ[volumeOn Ω] hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) I
              (by norm_num) (by norm_num) 7.8 8 n (fun _ => none) Y ∧
            A Y =ᵐ[volumeOn Ω] fillAdjointThrough I (hierarchyFillAdjointStep I 7 7.8 8 9) (n + 1) Y) ∧
          (∀ w : H1Function Ω, HasWeakGradientOn Ω (Φ w) (L w.grad) ∧
            IsW10pIn 2 Ω (fun x => Φ w x - w x) (fun x => L w.grad x - w.grad x) ∧
            ∀ x ∈ G, Φ w x = w x) ∧
          (∀ Y, VecMemLp t Ω Y →
            (∀ᵐ x ∂volumeOn Ω, x ∈ G → L Y x = Y x) ∧
            (∀ᵐ x ∂volumeOn Ω, x ∈ E → L Y x = 0 ∧ A Y x = 0) ∧
            ((∀ᵐ x ∂volumeOn Ω, x ∉ E → Y x = 0) →
              L Y =ᵐ[volumeOn Ω] 0 ∧ A Y =ᵐ[volumeOn Ω] 0)) ∧
          (∀ v ∈ ({2, s, t} : Set ℝ≥0∞), ∀ Y, VecMemLp v Ω Y →
            VecMemLp v Ω (L Y) ∧ VecMemLp v Ω (A Y) ∧
            vecLpNorm v Ω (L Y) + vecLpNorm v Ω (A Y) ≤
                ENNReal.ofReal (C ^ (n + 1)) * vecLpNorm v Ω Y) ∧
          (∀ Y Z, VecMemLp 2 Ω Y → VecMemLp 2 Ω Z →
            (∫ x in Ω, vecDot (L Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
          (∀ Y Z, VecMemLp t Ω Y → VecMemLp s Ω Z →
            (∫ x in Ω, vecDot (L Y x) (Z x)) = ∫ x in Ω, vecDot (Y x) (A Z x)) ∧
          (∀ Y q, VecMemLp 2 Ω Y →
            (∀ w : H1Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.grad x) = 0) →
            ∀ w : H1Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.grad x) = 0) ∧
          (∀ Y q, VecMemLp 2 Ω Y →
            (∀ w : H10Function Ω, ∫ x in Ω, vecDot (Y x - q) (w.toH1Function.grad x) = 0) →
            ∀ w : H10Function Ω, ∫ x in Ω, vecDot (A Y x - q) (w.toH1Function.grad x) = 0) ∧
          ∀ Y Z, VecMemLp t Ω Y → VecMemLp t Ω Z → ∀ c : ℝ,
            L (Y + c • Z) =ᵐ[volumeOn Ω] L Y + c • L Z ∧
            A (Y + c • Z) =ᵐ[volumeOn Ω] A Y + c • A Z := by
  let p : ℝ := 4 * (d : ℝ)
  let q := Real.conjExponent p
  have hp2 : 2 ≤ p := by
    have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
    change 2 ≤ 4 * (d : ℝ)
    linarith only [h]
  have hp : 1 < p := (by norm_num : (1 : ℝ) < 2).trans_le hp2
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hq2 : q ≤ 2 := (div_le_iff₀ (sub_pos.mpr hp)).mpr (by linarith only [hp2])
  obtain ⟨C, hC, hBounds⟩ := hierarchyFillInterior_lp hd hpq hq2 hp2
  obtain ⟨_, _, hForward⟩ := hierarchyFillInterior_l2 hd
  obtain ⟨_, _, hAdjoint⟩ := hierarchyFillInterior_adjoint_l2 hd
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation (forFillScales_and hBounds (forFillScales_and hForward hAdjoint))
  intro _ _ _ _ ⟨hn, hf, ha⟩ n H I hH hI Ω hΩ hfin hballs Φ E G t s
  have ht : t = ENNReal.ofReal q := rfl
  have hs : s = ENNReal.ofReal p := by
    change (↑(4 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 * (d : ℝ))
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  obtain ⟨L, A, hAgree, hLp, hPair₂, hPair, hPair', hLinear⟩ := hn n H I hH hI Ω hΩ hfin hballs
  obtain ⟨hPhi, hSupp, _⟩ := hf n H I hH hI Ω hΩ hfin hballs
  obtain ⟨T, hPa, _, _, hOrth, hOrth₀⟩ := ha n H I hH hI Ω hΩ hfin hballs
  have hm₂ (Y : Vec d → Vec d) (hy : VecMemLp 2 Ω Y) :=
    hLp 2 (Or.inl rfl) Y hy
  have hmₚ (Y : Vec d → Vec d) (hy : VecMemLp (ENNReal.ofReal p) Ω Y) :=
    hLp (ENNReal.ofReal p) (Or.inr (Or.inl rfl)) Y hy
  have hmᵩ (Y : Vec d → Vec d) (hy : VecMemLp (ENNReal.ofReal q) Ω Y) :=
    hLp (ENNReal.ofReal q) (Or.inr (Or.inr rfl)) Y hy
  have hL₂ (Y : Vec d → Vec d) (hy : VecMemLp 2 Ω Y) :
      (∀ᵐ x ∂volumeOn Ω, x ∈ G → L Y x = Y x) ∧
      (∀ᵐ x ∂volumeOn Ω, x ∈ E → L Y x = 0) ∧
      ((∀ᵐ x ∂volumeOn Ω, x ∉ E → Y x = 0) → L Y =ᵐ[volumeOn Ω] 0) := by
    have he := (hAgree Y hy).1
    obtain ⟨ho, hz, hk⟩ := hSupp Y
    refine ⟨he.mono (fun x hx hm => hx.trans (ho x (fun h => hm (subset_closure h)))),
      he.mono (fun x hx hm => hx.trans (hz x hm)), fun hh => he.trans (hk hh)⟩
  have hSupport := fillInterior_support_of_pairs hfin hpq hp2
    (isOpen_fillBalls _ _).measurableSet isClosed_closure.measurableSet.compl
    (fun Y hY => ⟨(hm₂ Y hY).1, (hm₂ Y hY).2.1⟩)
    (fun Y hY => ⟨(hmₚ Y hY).1, (hmₚ Y hY).2.1⟩)
    (fun Y hY => ⟨(hmᵩ Y hY).1, (hmᵩ Y hY).2.1⟩)
    hPair₂ hPair hPair' hL₂
  have hAdj (Y : Vec d → Vec d) (hy : GradMemLpOn Ω 2 Y) : A Y =ᵐ[volumeOn Ω] fillAdjointL2 T Y := by
    apply fill_l2_ae_eq_of_pairings (hm₂ Y hy).2.1 (fillAdjointL2_norm T le_rfl hy).1
    intro Z hz
    calc
      _ = ∫ x in Ω, vecDot (Z x) (A Y x) :=
        integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)
      _ = ∫ x in Ω, vecDot (L Z x) (Y x) := (hPair₂ Z Y hz hy).symm
      _ = ∫ x in Ω, vecDot (Z x) (fillAdjointL2 T Y x) := by
        refine (integral_congr_ae ((hAgree Z hz).1.mono fun x hx => congrArg (fun w => vecDot w (Y x)) hx)).trans ?_
        exact hPa Z Y hz hy
      _ = _ := integral_congr_ae (Eventually.of_forall fun _ => vecDot_comm _ _)
  refine ⟨L, A, hAgree, ?_, ?_, ?_, hPair₂, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨hW, ⟨u, happrox, hv, hG⟩, hOff⟩ := hPhi w
    have he := (hAgree w.grad w.gradMemL2).1
    refine ⟨Foundations.SobolevAdapt.hasWeakGradientOn_congr_ae hW EventuallyEq.rfl he.symm, ?_, ?_⟩
    · exact ⟨u, happrox, hv, hG.trans (he.symm.mono fun x hx => congrArg (fun w' => w' - w.grad x) hx)⟩
    · exact fun x hx => hOff x (fun hm => hx (subset_closure hm))
  · simpa only [ht] using hSupport
  · intro v hv Y hy
    rw [ht, hs] at hv
    exact hLp v hv Y hy
  · simpa only [ht, hs] using hPair
  · intro Y c hy h w
    exact (integral_congr_ae ((hAdj Y hy).mono fun x hx => congrArg (fun f => vecDot (f - c) (w.grad x)) hx)).trans
      (hOrth Y c hy h w)
  · intro Y c hy h w
    exact (integral_congr_ae ((hAdj Y hy).mono fun x hx =>
      congrArg (fun f => vecDot (f - c) (w.toH1Function.grad x)) hx)).trans (hOrth₀ Y c hy h w)
  · simpa only [ht] using hLinear

end IsotropicDrift.Construction

end

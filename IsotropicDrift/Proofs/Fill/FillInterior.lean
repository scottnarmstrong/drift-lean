/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.FieldPairs
public import IsotropicDrift.Proofs.Fill.FieldComponentwise
public import IsotropicDrift.Proofs.Fill.FieldCovariance
public import IsotropicDrift.Proofs.Fill.InteriorScalarLinear
public import IsotropicDrift.Proofs.Fill.ScalarLocality
public import IsotropicDrift.Proofs.Fill.ScalarCovariance
public import IsotropicDrift.Construction.KitFill
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct

/-!
# p.fill(i) for the interior fills

The operators `fillPhi`, `fillL`, `fillLs` satisfy every clause of `FillISpec`, with a constant
depending only on the dimension, beyond the threshold scales.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fillI_ae_vol {Ω : Set (Vec d)} (hΩ : MeasurableSet Ω) {P : Vec d → Prop}
    (h : ∀ᵐ x ∂volumeOn Ω, P x) : ∀ᵐ x ∂volume, x ∈ Ω → P x :=
  (ae_restrict_iff' hΩ).mp h

private theorem fillI_vecMemLp_mono {Ω : Set (Vec d)} (hfin : volume Ω ≠ ⊤) {p q : ℝ≥0∞}
    (hqp : q ≤ p) {Y : Vec d → Vec d} (h : VecMemLp p Ω Y) : VecMemLp q Ω Y := by
  have : IsFiniteMeasure (volumeOn Ω) := isFiniteMeasure_restrict.mpr hfin
  exact fun i => (h i).mono_exponent hqp

private theorem fillI_two_le_four_mul (hd : 3 ≤ d) : (2 : ℝ≥0∞) ≤ ((4 * d : ℕ) : ℝ≥0∞) := by
  have : (2 : ℕ) ≤ 4 * d := by omega
  exact_mod_cast this

/-- The filled value and the field `ℒ ∇ w` are square integrable (Section 8). -/
private theorem fillI_hierarchy_l2 (hd : 3 ≤ d) :
    ForFillScales d fun K α S =>
      ∀ (X : ExtraConstants d) (η Λ : ℝ) (n : ℕ) (I : Set (Label d)) (Ω : Set (Vec d)),
        FillHypI ⟨K, X, α, S, η, Λ⟩ n I Ω → ∀ w : H1Function Ω,
          MemLp (fillPhi I Ω w) 2 (volume.restrict Ω) ∧ VecMemLp 2 Ω (fillL hd I Ω w.grad) := by
  obtain ⟨C, hC, hPair⟩ := hierarchyFillInterior_pair hd
  apply forFillScales_fillSeparation hPair
  intro K α S _ hP X η Λ n I Ω ⟨hIfin, ⟨H, hH, hIH⟩, ⟨x₀, s, hs, hΩ⟩, hclos⟩ w
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Label d), (↑F : Set (Label d)) = I :=
    ⟨hIfin.toFinset, by simp⟩
  have hn : ∀ β ∈ F, β.generation ≤ n := fun β h => (hH.1.1 β (hIH h)).2.2
  subst hΩ
  have hΩo : IsOpen (cube x₀ s) := Foundations.PoincareForms.isOpen_cube x₀ s
  have hvol : volume (cube x₀ s) ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hs).ne
  have hballs : fillBalls (↑F : Set (Label d)) 9 ⊆ cube x₀ s := subset_closure.trans hclos
  generalize cube x₀ s = Ω at hΩo hvol hballs hclos w
  obtain ⟨L, A, hpair, hrest⟩ := hP n H F hH hIH Ω hΩo hvol hballs
  obtain ⟨hSob, -⟩ := hrest
  have hw2 : VecMemLp 2 Ω w.grad := w.gradMemL2
  have hw' := fillI_vecMemLp_mono hvol (conjExp_four_mul_le_two hd) hw2
  have he := (fillL_ae_eq hd hΩo.measurableSet hvol hpair hw').1
  obtain ⟨-, ⟨u, -, hu, hg⟩, -⟩ := hSob w
  rw [fillPhi_eq_stage F Ω hn]
  refine ⟨?_, ?_⟩
  · have hm : MemLp (fun x => hierarchyScalarFill F 7 7.8 8 9 n w x - w x) 2 (volume.restrict Ω) :=
      u.memLp.ae_eq hu
    have := hm.add w.memL2
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  · intro i
    have hm : MemLp (fun x => u.grad x i + w.grad x i) 2 (volume.restrict Ω) :=
      (u.gradMemLp i).add (w.gradMemL2 i)
    refine hm.ae_eq ?_
    filter_upwards [hg, he] with x h1 h2
    rw [h2, ← sub_add_cancel (L w.grad x) (w.grad x)]
    simp [h1]

/-- The interior fill satisfies the clauses of `FillISpec` beyond the threshold scales. -/
theorem fillI_hierarchy (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ForFillScales d fun K α S =>
      ∀ (X : ExtraConstants d) (η Λ : ℝ) (κ : KitConstants d), C ≤ κ.C →
        FillISpec κ ⟨K, X, α, S, η, Λ⟩ fillPhi (fillL hd) (fillLs hd) := by
  obtain ⟨C, hC, hPair⟩ := hierarchyFillInterior_pair hd
  refine ⟨C, hC, ?_⟩
  apply forFillScales_fillSeparation
    (forFillScales_and (forFillScales_and hPair (fillI_hierarchy_l2 hd))
      (forFillScales_and (fillField_componentwise hd)
        (forFillScales_and (fillField_act hd)
          (forFillScales_and (hierarchyScalarFill_linear hd)
            (hierarchyScalarFill_componentwise hd)))))
  intro K α S _ ⟨⟨hP, hL2⟩, hComp, hCov, hLin, hSC⟩ X η Λ κ hκ _ n I Ω hyp
  have hL2' := hL2 X η Λ n I Ω hyp
  obtain ⟨hIfin, ⟨H, hH, hIH⟩, ⟨x₀, s, hs, hΩ⟩, hclos⟩ := hyp
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Label d), (↑F : Set (Label d)) = I :=
    ⟨hIfin.toFinset, by simp⟩
  have hn : ∀ β ∈ F, β.generation ≤ n := fun β h => (hH.1.1 β (hIH h)).2.2
  subst hΩ
  have hΩo : IsOpen (cube x₀ s) := Foundations.PoincareForms.isOpen_cube x₀ s
  have hvol : volume (cube x₀ s) ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hs).ne
  have hballs : fillBalls (↑F : Set (Label d)) 9 ⊆ cube x₀ s := subset_closure.trans hclos
  generalize cube x₀ s = Ω at hΩo hvol hballs hclos hL2'
  obtain ⟨L, A, hpair, hrest⟩ := hP n H F hH hIH Ω hΩo hvol hballs
  have hag := fun Y (hY : VecMemLp (conjExp (4 * d)) Ω Y) => fillL_ae_eq hd hΩo.measurableSet hvol hpair hY
  obtain ⟨-, -, ⟨K₀, hK₀, hb⟩, hl⟩ := fillFieldPair_choice hd hΩo.measurableSet hvol hpair
  obtain ⟨hSob, hSupp, hNorm, hP2, hPts, hO1, hO0⟩ := hrest
  have hΩm := hΩo.measurableSet
  have hΦ : ∀ w, fillPhi (↑F : Set (Label d)) Ω w = hierarchyScalarFill F 7 7.8 8 9 n w :=
    fun w => fillPhi_eq_stage F Ω hn w
  have htc2 : conjExp (4 * d) ≤ 2 := conjExp_four_mul_le_two hd
  have hmono2 (Y : Vec d → Vec d) (hY : VecMemLp 2 Ω Y) : VecMemLp (conjExp (4 * d)) Ω Y :=
    fillI_vecMemLp_mono hvol htc2 hY
  have hmonos (Y : Vec d → Vec d) (hY : VecMemLp ((4 * d : ℕ) : ℝ≥0∞) Ω Y) :
      VecMemLp (conjExp (4 * d)) Ω Y :=
    fillI_vecMemLp_mono hvol (htc2.trans (fillI_two_le_four_mul hd)) hY
  have hLae (Y : Vec d → Vec d) (hY : VecMemLp (conjExp (4 * d)) Ω Y) :
      ∀ᵐ x ∂volume, x ∈ Ω → fillL hd (↑F) Ω Y x = L Y x ∧ fillLs hd (↑F) Ω Y x = A Y x := by
    obtain ⟨h₁, h₂⟩ := hag Y hY
    exact fillI_ae_vol hΩm (by filter_upwards [h₁, h₂] with x e₁ e₂ using ⟨e₁, e₂⟩)
  have hnormL (Y : Vec d → Vec d) (hY : VecMemLp (conjExp (4 * d)) Ω Y) (t : ℝ≥0∞) :
      vecLpNorm t Ω (fillL hd (↑F) Ω Y) = vecLpNorm t Ω (L Y) :=
    eLpNorm_congr_ae ((hag Y hY).1.mono fun _ e => congrArg vecEuclideanNorm e)
  have hnormA (Y : Vec d → Vec d) (hY : VecMemLp (conjExp (4 * d)) Ω Y) (t : ℝ≥0∞) :
      vecLpNorm t Ω (fillLs hd (↑F) Ω Y) = vecLpNorm t Ω (A Y) :=
    eLpNorm_congr_ae ((hag Y hY).2.mono fun _ e => congrArg vecEuclideanNorm e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨hW, hIso, hOff⟩ := hSob w
    have he := (hag w.grad (hmono2 _ w.gradMemL2)).1
    obtain ⟨hm, hmg⟩ := hL2' w
    refine ⟨hm, hmg, ?_⟩
    simp only [hΦ]
    refine ⟨Foundations.SobolevAdapt.hasWeakGradientOn_congr_ae hW EventuallyEq.rfl he.symm, ?_, ?_⟩
    · obtain ⟨u, happrox, hv, hG⟩ := hIso
      exact ⟨u, happrox, hv, hG.trans (he.symm.mono fun x hx => congrArg (fun w' => w' - w.grad x) hx)⟩
    · exact fun x _ hx => hOff x hx
  · intro Y hY
    obtain ⟨b1, -, -⟩ := hSupp Y hY
    filter_upwards [fillI_ae_vol hΩm b1, hLae Y hY] with x h1 h2 hx
    exact ((h2 hx.1).1).trans (h1 hx.1 hx.2)
  · intro Y hY
    obtain ⟨-, b2, -⟩ := hSupp Y hY
    have hsub : fillBalls (↑F : Set (Label d)) 6 ⊆ Ω :=
      (fillBalls_mono_radius (fun β h => (hH.1.1 β (hIH h)).1.le) (by norm_num : (6 : ℝ) ≤ 9)).trans
        hballs
    filter_upwards [fillI_ae_vol hΩm b2, hLae Y hY] with x h1 h2 hx
    have h3 := h1 (hsub hx) hx
    exact ⟨((h2 (hsub hx)).1).trans h3.1, ((h2 (hsub hx)).2).trans h3.2⟩
  · intro Y hY hz
    obtain ⟨-, -, b3⟩ := hSupp Y hY
    have hz' : ∀ᵐ x ∂volumeOn Ω, x ∉ fillBalls (↑F : Set (Label d)) 6 → Y x = 0 :=
      (ae_restrict_iff' hΩm).mpr (by filter_upwards [hz] with x hx hxΩ hxE using hx ⟨hxΩ, hxE⟩)
    obtain ⟨hL0, hA0⟩ := b3 hz'
    filter_upwards [fillI_ae_vol hΩm hL0, fillI_ae_vol hΩm hA0, hLae Y hY] with x e1 e2 e3 hx
    exact ⟨((e3 hx).1).trans (e1 hx), ((e3 hx).2).trans (e2 hx)⟩
  · intro t ht Y hY hYt
    obtain ⟨-, -, hb⟩ := hNorm t ht Y hYt
    rw [hnormL Y hY, hnormA Y hY]
    exact hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (zero_le_one.trans hC) hκ _)) _)
  · intro Y Z hY hZ
    refine (integral_congr_ae ((hag Y hY).1.mono fun x hx =>
      congrArg (fun w => vecDot w (Z x)) hx)).trans ((hPts Y Z hY hZ).trans
        (integral_congr_ae ((hag Z (hmonos Z hZ)).2.symm.mono fun x hx =>
          congrArg (vecDot (Y x)) hx)))
  · intro Y Z hY hZ
    have hY' := hmono2 Y hY
    have hZ' := hmono2 Z hZ
    refine (integral_congr_ae ((hag Y hY').1.mono fun x hx =>
      congrArg (fun w => vecDot w (Z x)) hx)).trans ((hP2 Y Z hY hZ).trans
        (integral_congr_ae ((hag Z hZ').2.symm.mono fun x hx =>
          congrArg (vecDot (Y x)) hx)))
  · intro Y q hY horth ψ
    exact (integral_congr_ae ((hag Y (hmono2 Y hY)).2.mono fun x hx =>
      congrArg (fun f => vecDot (f - q) (ψ.grad x)) hx)).trans (hO1 Y q hY horth ψ)
  · intro Y q hY horth ψ
    exact (integral_congr_ae ((hag Y (hmono2 Y hY)).2.mono fun x hx =>
      congrArg (fun f => vecDot (f - q) (ψ.toH1Function.grad x)) hx)).trans (hO0 Y q hY horth ψ)
  · intro w w' c
    have h := hLin n H F hH hIH Ω hvol hballs w.toFun w'.toFun c w.memL2 w'.memL2
    simp only [hΦ]
    exact h
  · intro Y Y' hY hY' c
    exact hl Y Y' hY hY' c
  · intro x hx u v _ _ huv
    classical
    set C := connectedComponentIn (fillBalls (↑F : Set (Label d)) 9) x with hC
    have hJ : (↑(F.filter fun β => eBall β.center (9 * (cRad d * β.radius)) ⊆ C) :
        Set (Label d)) = labelsInside (↑F : Set (Label d)) 9 C := by
      rw [Finset.coe_filter]
      rfl
    change fillPhi (↑F : Set (Label d)) Ω u =ᵐ[volumeOn C]
      fillPhi (labelsInside (↑F : Set (Label d)) 9 C) Ω v
    rw [← hJ, hΦ u, fillPhi_eq_stage _ Ω (n := n)
      (fun β hβ => hn β (Finset.mem_filter.mp hβ).1)]
    exact hSC n H F hH hIH x _ hJ u v huv
  · intro x hx Y Y' hY hY' hYY
    classical
    set C := connectedComponentIn (fillBalls (↑F : Set (Label d)) 9) x with hC
    have hJ : (↑(F.filter fun β => eBall β.center (9 * (cRad d * β.radius)) ⊆ C) :
        Set (Label d)) = labelsInside (↑F : Set (Label d)) 9 C := by
      rw [Finset.coe_filter]
      rfl
    rw [← hJ]
    exact (hComp n H F hH hIH Ω hΩo hvol hballs x hx _ hJ Y Y' hY hY' hYY).1
  · intro x hx Y Y' hY hY' hYY
    classical
    set C := connectedComponentIn (fillBalls (↑F : Set (Label d)) 9) x with hC
    have hJ : (↑(F.filter fun β => eBall β.center (9 * (cRad d * β.radius)) ⊆ C) :
        Set (Label d)) = labelsInside (↑F : Set (Label d)) 9 C := by
      rw [Finset.coe_filter]
      rfl
    rw [← hJ]
    exact (hComp n H F hH hIH Ω hΩo hvol hballs x hx _ hJ Y Y' hY hY' hYY).2
  · intro O hO z
    refine ⟨?_, ?_⟩
    · intro w
      have himg : Label.act O z '' (↑F : Set (Label d)) =
          ↑(F.map (fillLabelEmbedding hO z)) := by
        rw [Finset.coe_map]
        rfl
      rw [himg, fillPhi_eq_stage _ _ (n := n) (by
        intro β hβ
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hβ
        exact hn γ hγ), hΦ]
      exact EventuallyEq.of_eq (hierarchyScalarFill_act hO z F n w.toFun)
    · intro Y hY
      exact hCov n H F hH hIH Ω hΩo hvol hballs O hO z Y hY

end IsotropicDrift.Construction

end

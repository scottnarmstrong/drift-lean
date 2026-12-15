/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.UpdateCleanCell.Kappa
import IsotropicDrift.Proofs.UpdateCleanCell.Coefficient
import IsotropicDrift.Proofs.UpdateCleanCell.UStar
import IsotropicDrift.Proofs.UpdateCells.Coefficient
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The hypotheses of `t.constitutive` for the cell `2W`

The paper, Section 11.  The theorem `t.constitutive` is applied
with `U = 2W`, `l = h = r_{n-2}`, `H' = H = r_{n-1}`, `σ = σ_n`, `N = n`, `ℋ_n`, `𝐜 = a_n`,
`λ_* = r^{-δ₁}`, `e_* = 14 ε_{n-2}` and `Z = ∅`.  `constitutiveHyp_cleanCell` checks the printed
hypotheses `(H)` clause by clause from the facts supplied by the induction hypothesis and by the
items `(R1)`, `(R6)`, `(R7)` of Step 4.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- Off the removed set `|ρ_n - 1| ≤ c_eff / 2` (the bound of `(H3)` forces the radius bound to be
nonnegative). -/
theorem rho_sub_one_le {p : ConstructionParams d} {n : ℕ} {st : State d} (hd : 0 < d) {x : Vec d}
    (hx : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
      (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) * vecEuclideanNorm ξ) :
    |st.fields.rho x - 1| ≤ p.K.cEff / 2 := by
  have hC0 : 0 ≤ p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1| := by
    have H := (vecEuclideanNorm_nonneg _).trans (hx (basisVec (⟨0, hd⟩ : Fin d)))
    rwa [vecEuclideanNorm_basisVec, mul_one] at H
  have hsize : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ p.K.cEff / 2 :=
    mul_le_of_le_one_right (by linarith only [p.K.cEff_pos]) (sub_le_self _ (by positivity))
  linarith only [hC0, hsize]

/-- `0 < δ₁ ≤ τ / 200` (`δ₁ = τ / (200 n_sub)`, `n_sub = 10 d`). -/
theorem delta1_pos_le {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d) (hτ : 0 < K.tau α) :
    0 < K.delta1 α ∧ K.delta1 α ≤ K.tau α / 200 := by
  have hn : (1 : ℝ) ≤ (nSub d : ℝ) := by
    have : 1 ≤ nSub d := by unfold nSub; omega
    exact_mod_cast this
  unfold DimensionalConstants.delta1
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hn, hτ]

/-- `λ_* = r^{-δ₁}` is positive and at most `1/2` once `δ₁ m_{n-2} ≥ 1`. -/
theorem lamS_facts {p : ConstructionParams d} {n : ℕ}
    (hdata : ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
      (p.S.mShifted (n + 2)))
    (hδ : 1 ≤ p.K.delta1 p.α * (p.S.mShifted n : ℝ)) (hδ0 : 0 < p.K.delta1 p.α) :
    0 < p.S.r n ^ (-p.K.delta1 p.α) ∧ p.S.r n ^ (-p.K.delta1 p.α) ≤ 1 / 2 := by
  have hrpos : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have h2 : 2 ≤ p.S.r n ^ p.K.delta1 p.α := by
    rw [radius_eq_rpow]
    exact two_le_rpow hdata hδ hδ0.le
  refine ⟨Real.rpow_pos_of_pos hrpos _, ?_⟩
  rw [Real.rpow_neg hrpos.le]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  linarith only [this]

/-- **The floor of `a_n` on `U = 2W`**: `ρ_n ≥ λ_*` a.e. on `U` (on the holes meeting `U` by
hypothesis, off them by `(H3)`), hence the symmetric part of `a_n` is at least `λ_*`
(Section 11). -/
theorem cell_coeff_floor {p : ConstructionParams d} {n : ℕ} {st : State d} {ω : Realization d}
    {xW : Vec d} {lamS : ℝ} (hd0 : 0 < d) (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hrem : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels)
    (hhol : ballUnion 1.51 st.labels ⊆ ⋃ D ∈ holeSet st.labels, D.carrier)
    (hfloor : ∀ D ∈ holes p st.labels,
      (D.carrier ∩ cube xW (2 * p.rShifted (n + 1))).Nonempty →
        ∀ x ∈ D.carrier, lamS ≤ st.fields.rho x)
    (hlam_pos : 0 < lamS) (hlam_le : lamS ≤ 1 / 2) :
    ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))), ∀ ξ : Vec d,
      lamS * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (st.coeff ω x)) ξ) := by
  have hE1 := p.K.cEff_le
  have hUo : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hfloorU : ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
      lamS ≤ st.fields.rho x := by
    filter_upwards [ae_restrict_of_ae hH3, ae_restrict_mem hUo.measurableSet] with x hx hxU
    by_cases hxh : ∃ D ∈ holes p st.labels, x ∈ D.carrier
    · obtain ⟨D, hD, hxD⟩ := hxh
      exact hfloor D hD ⟨x, hxD, hxU⟩ x hxD
    · have hxr : x ∉ removedSet p n st.labels := by
        intro hr
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp (hhol (hrem hr))
        exact hxh ⟨D, hD, hxD⟩
      have h1 := rho_sub_one_le (p := p) (n := n) (st := st) hd0 (hx hxr)
      have h3 := (abs_le.mp h1).1
      linarith only [h3, hlam_le, hE1]
  exact coeff_floor_ae hω hΛ1 hskew hlam_pos.le hfloorU

/-- **The hypotheses `(H)` of `t.constitutive` on `U = 2W`** (Section 11), clause by
clause.  The inputs are the exponent facts (`hdata`, `hδ`), the realization, the induction
hypothesis `𝒮(n)` at the state `st` (`hrep`, `hρ`, `hskew`, `hH3`, `hσ`, `hadm`), the geometry
`𝒰_n ⊆ B_{1.51}[ℋ_n] ⊆ ⋃𝒟_n` (Section 7), the floor of `ρ_n` on the holes meeting `U`, and the
excess of the face modification on the cubes of side `h` in `U`. -/
theorem constitutiveHyp_cleanCell {p : ConstructionParams d} {n : ℕ} {σ : ℝ} {st : State d}
    {ω : Realization d} {xW : Vec d} (hd : 3 ≤ d) (hm : 40 ≤ p.S.mBase)
    (hdata : ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
      (p.S.mShifted (n + 2)))
    (hδ : 1 ≤ p.K.delta1 p.α * (p.S.mShifted n : ℝ))
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hrep : st.fields.IsRepresentative)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hΛ : p.Lam ≤ 1 + p.K.c0) (hσ : |σ - 1| ≤ 2 * p.K.cEff)
    (hadm : IsAdmissibleHierarchy p.S n st.labels)
    (hrem : removedSet p n st.labels ⊆ ballUnion 1.51 st.labels)
    (hhol : ballUnion 1.51 st.labels ⊆ ⋃ D ∈ holeSet st.labels, D.carrier)
    (hfloor : ∀ D ∈ holes p st.labels,
      (D.carrier ∩ cube xW (2 * p.rShifted (n + 1))).Nonempty →
        ∀ x ∈ D.carrier, p.S.r n ^ (-p.K.delta1 p.α) ≤ st.fields.rho x)
    (hexc : ∀ y : Fin d → ℤ, cube (latticePoint y) (p.rShifted n) ⊆
        cube xW (2 * p.rShifted (n + 1)) →
      ExcessAtMost (cube (latticePoint y) (p.rShifted n))
        (faceModified p.K st.labels (cube (latticePoint y) (p.rShifted n)) σ (st.coeff ω)) σ
        (p.epsLadder n 2)) :
    ConstitutiveHyp p n st.labels xW (2 * p.rShifted (n + 1)) (p.rShifted n) σ
      (p.S.r n ^ (-p.K.delta1 p.α)) (p.epsLadder n 2) (st.coeff ω) ∅ := by
  have hd0 : 0 < d := by omega
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  have hτ : 0 < p.K.tau p.α := hdata.t_pos
  have hδ0 : 0 < p.K.delta1 p.α := by
    unfold DimensionalConstants.delta1 nSub
    have : (0 : ℝ) < 10 * d := by positivity
    positivity
  have hrpos : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ p.S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have h2 : 2 ≤ p.S.r n ^ p.K.delta1 p.α := by
    rw [radius_eq_rpow]
    exact two_le_rpow hdata hδ hδ0.le
  have hlam_pos : 0 < p.S.r n ^ (-p.K.delta1 p.α) := Real.rpow_pos_of_pos hrpos _
  have hlam_le : p.S.r n ^ (-p.K.delta1 p.α) ≤ 1 / 2 := by
    rw [Real.rpow_neg hrpos.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
    linarith only [this]
  have hhpos : 1 ≤ p.rShifted n := by
    unfold ConstructionParams.rShifted
    exact one_le_pow₀ (by norm_num)
  have heps0 : 0 ≤ p.epsLadder n 2 := by
    rw [epsLadder_two]
    have := Real.rpow_nonneg (by linarith only [hhpos] : (0 : ℝ) ≤ p.rShifted n)
      (-p.K.tau p.α)
    positivity
  have heps1 : p.epsLadder n 2 ≤ 1 := by
    rw [epsLadder_two]
    have : p.rShifted n ^ (-p.K.tau p.α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hhpos (by linarith only [hτ])
    have h0 := Real.rpow_nonneg (by linarith only [hhpos] : (0 : ℝ) ≤ p.rShifted n)
      (-p.K.tau p.α)
    linarith only [this, h0]
  have hLU : 8 * p.rShifted n ≤ 2 * p.rShifted (n + 1) := by
    have := forty_mul_le hdata
    rw [← rShifted_eq_rpow, ← rShifted_eq_rpow] at this
    linarith only [this, hhpos]
  have hUo : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨hAm, μ, M, hμ, hA⟩ := UpdateCells.coeff_isBoundedCoercive hω hΛ1 hrep hρ hskew hUo hUb
  have hcoerc := cell_coeff_floor (xW := xW) hd0 hω hΛ1 hskew hH3 hrem hhol hfloor hlam_pos hlam_le
  have hrem60 : removedSet p n st.labels ⊆ ballUnion 1.60 st.labels := by
    refine hrem.trans fun x hx => ?_
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
    have hr := (hadm.1.1 β hβ).1
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    change vecEuclideanNorm (x - β.center) < 1.60 * β.radius
    change vecEuclideanNorm (x - β.center) < 1.51 * β.radius at hxβ
    linarith only [hxβ, hr]
  have hclose := coeff_close_ae hd0 hω hΛ1 hΛ hρ hskew hH3 hrem60 hUo.measurableSet
    (U := cube xW (2 * p.rShifted (n + 1)))
  unfold ConstitutiveHyp
  refine ⟨⟨p.S.mShifted n, rfl⟩, hLU, ?_, ?_, hlam_pos, hlam_le.trans (by norm_num), heps0, heps1,
    hadm, twentytwo_uStar_lt hm hadm _ hdata, hAm, ⟨M, hA.bound⟩, ⟨μ, hμ, ?_⟩, hclose,
    ⟨∅, isClosed_empty, by simp⟩, ?_⟩
  · linarith only [(abs_le.mp hσ).1, hE1]
  · linarith only [(abs_le.mp hσ).2, hE1]
  · filter_upwards [hA.coercive] with x hx ξ
    rw [vecDot_symmPart_matVecMul]
    exact hx ξ
  · intro y hQ _ _
    exact ⟨ae_restrict_of_ae_restrict_of_subset hQ hcoerc, hexc y hQ⟩

end IsotropicDrift.UpdateCleanCell

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
import IsotropicDrift.Proofs.UpdateLifts.FNext
import IsotropicDrift.Proofs.UpdateNewResidual.CubeNorm
import IsotropicDrift.Proofs.UpdateNewResidual.GroupSum
import IsotropicDrift.Proofs.UpdateNewResidual.Norms

/-!
# The outgoing bound, core (Section 11)

`f_{ν+1} = 1_{E'} (𝐠_ν + Σ_D 𝓔_{ν,D})` on `Q_{R_ν+S}` (the caps pass), the holes with
`𝓔_{ν,D} ≠ 0` on `Q_S(y)` have their carriers in `Q_{2S}(y)`, `l.patch`(a) bounds each error by
`C ‖𝐠_ν‖_{L^{2d}(D)}`, and the errors of one generation have disjoint supports, so
`S ‖f_{ν+1}‖_{L̲^{2d}(Q_S(y))} ≤ G (1 + 2 (n+1) C_p)` when `S |𝐠_ν| ≤ G` on `Q_{R_ν+S}`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The core of the outgoing bound. `Cp` is the constant of `l.patch`(a) for `𝓔_{ν,D}`. -/
theorem newres_outgoing_core (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d} {ω : Realization d}
    {ν : ℕ} {z : Fin d → ℤ} {S G Cp : ℝ} (hSdef : S = substepScale p n (ν + 1))
    (hν : ν < nSub d) (hdat : IsUpdateData p kit dat n σ Pm st ω)
    (hG : UpdResGeom p n st) (gen : Hole d → ℕ)
    (hgle : ∀ D ∈ holes p st.labels, gen D ≤ n)
    (hgdis : ∀ D ∈ holes p st.labels, ∀ D' ∈ holes p st.labels, D' ≠ D → gen D' = gen D →
      Disjoint (eBall D.rootCenter (1.65 * D.rootRadius))
        (eBall D'.rootCenter (1.65 * D'.rootRadius)))
    (hη1 : ∀ x, ∑ᶠ z' : Fin d → ℤ, etaPart st S z' x = 1)
    (hcap : ∀ z' : Fin d → ℤ, (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S) →
      capTheta p dat n σ Pm st ω ν z' = 1)
    (hgloc : ∀ Kc : Set (Vec d), IsCompact Kc →
      VecMemLp (2 * d : ℕ) Kc (gNu p kit dat n σ Pm st ω ν))
    (hCp : 0 ≤ Cp)
    (hE : ∀ D ∈ selectedHoles p n Pm st ω,
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        (dat.lin ν D).E x = 0) ∧
      vecLpNorm (2 * d : ℕ) Set.univ (dat.lin ν D).E ≤
        ENNReal.ofReal Cp * vecLpNorm (2 * d : ℕ) D.carrier (gNu p kit dat n σ Pm st ω ν))
    (hG0 : 0 ≤ G)
    (hgb : ∀ᵐ x ∂volume.restrict (cube (latticePoint z) (workSide p n ν + S)),
      S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ G)
    {y : Vec d} (hy : cube y S ⊆ cube (latticePoint z) (workSide p n ν)) :
    ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (cube y S) (dat.f (ν + 1)) ≤
      ENNReal.ofReal (G * (1 + 2 * ((n : ℝ) + 1) * Cp)) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨hS1, hrS, -⟩ := hG.scale ν
  rw [← hSdef] at hS1 hrS
  have hS : 0 < S := zero_lt_one.trans_le hS1
  set R := workSide p n ν with hR
  set g := gNu p kit dat n σ Pm st ω ν with hg
  have hQm : MeasurableSet (cube y S) :=
    (Foundations.PoincareForms.isOpen_cube y S).measurableSet
  have hcent := fun i => newres_cube_center_le hS hy i
  have hQ2sub : cube y (2 * S) ⊆ cube (latticePoint z) (R + S) := by
    intro x hx i _
    have h1 := hx i (Set.mem_univ i)
    have h2 := hcent i
    simp only [Set.mem_Ioo, latticePoint] at h1 h2 ⊢
    have h3 : |y i - (z i : ℝ)| ≤ R / 2 - S / 2 := by linarith only [h2]
    have h4 := abs_le.mp h3
    constructor <;> linarith only [h1.1, h1.2, h4.1, h4.2]
  have hQQ2 : cube y S ⊆ cube y (2 * S) := newres_cube_mono y (by linarith only [hS])
  have hKc : IsCompact (Metric.closedBall y S) := isCompact_closedBall y S
  have hQ2K : cube y (2 * S) ⊆ Metric.closedBall y S := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hS.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      have h1 := hx i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at h1
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith only [h1.1, h1.2]
  have hQ2m : MeasurableSet (cube y (2 * S)) :=
    (Foundations.PoincareForms.isOpen_cube y (2 * S)).measurableSet
  have hgv : AEStronglyMeasurable g (volume.restrict (cube y (2 * S))) :=
    (AEMeasurable.of_eval fun j => ((hgloc _ hKc) j).aemeasurable.mono_measure
      (Measure.restrict_mono hQ2K le_rfl)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => vecEuclideanNorm (g x))
      (volume.restrict (cube y (2 * S))) :=
    (aesm_vecEuclideanNorm_of_memLp (hgloc _ hKc)).mono_measure
      (Measure.restrict_mono hQ2K le_rfl)
  have hsup2 : ∀ᵐ x ∂volume.restrict (cube y (2 * S)), vecEuclideanNorm (g x) ≤ G / S := by
    have := ae_restrict_of_ae_restrict_of_subset hQ2sub hgb
    filter_upwards [this] with x hx
    rw [le_div_iff₀ hS]
    linarith only [hx]
  have hG2 := newres_cube_plain_of_sup hd0 y (by positivity : 0 < 2 * S)
    (div_nonneg hG0 hS.le) g hgm hsup2
  have hgmQ := hgm.mono_measure (Measure.restrict_mono hQQ2 le_rfl)
  have hsup1 := ae_restrict_of_ae_restrict_of_subset hQQ2 hsup2
  have hG1 := newres_cube_plain_of_sup hd0 y hS (div_nonneg hG0 hS.le) g hgmQ hsup1
  -- the holes near the cube
  set sel := selectedHoles p n Pm st ω with hsel
  have hselh : ∀ D ∈ sel, D ∈ holes p st.labels := fun D hD => hD.1
  have hcount : sel.Countable := (holes_countable hG).mono hselh
  have hfin : {D ∈ sel | (eBall D.rootCenter (1.65 * D.rootRadius) ∩ cube y S).Nonempty}.Finite := by
    refine (hG.finite (Metric.closedBall y (2 * S)) Metric.isBounded_closedBall).subset ?_
    rintro D ⟨hD, w, hwB, hwQ⟩
    refine ⟨hselh D hD, ?_⟩
    obtain ⟨-, -, hR0, hRn, -, -⟩ := hG.hole D (hselh D hD)
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have h1 := abs_apply_le_vecEuclideanNorm (w - D.rootCenter) i
    have h2 : vecEuclideanNorm (w - D.rootCenter) < 1.65 * D.rootRadius := hwB
    have h3 := hwQ i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at h3
    rw [Pi.sub_apply] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2, h3.1, h3.2, hrS, hRn, hS1]
  have hcarr : ∀ D ∈ sel, (eBall D.rootCenter (1.65 * D.rootRadius) ∩ cube y S).Nonempty →
      D.carrier ⊆ cube y (2 * S) := by
    intro D hD ⟨w, hwB, hwQ⟩ u hu i _
    obtain ⟨-, -, hR0, hRn, hsub, -⟩ := hG.hole D (hselh D hD)
    have h1 : vecEuclideanNorm (u - D.rootCenter) < 1.01 * D.rootRadius := hsub hu
    have h2 : vecEuclideanNorm (w - D.rootCenter) < 1.65 * D.rootRadius := hwB
    have h3 := hwQ i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at h3
    have h4 := vecEuclideanNorm_add_le (u - D.rootCenter) (D.rootCenter - w)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm D.rootCenter w] at h4
    have h5 := abs_apply_le_vecEuclideanNorm (u - w) i
    rw [Pi.sub_apply, abs_le] at h5
    simp only [Set.mem_Ioo]
    constructor <;> linarith only [h1, h2, h3.1, h3.2, h4, h5.1, h5.2, hrS, hRn, hS1]
  set T := hfin.toFinset with hT
  have hTmem : ∀ D ∈ T, D ∈ sel ∧
      (eBall D.rootCenter (1.65 * D.rootRadius) ∩ cube y S).Nonempty :=
    fun D hD => hfin.mem_toFinset.mp hD
  have hTh : ∀ D ∈ T, D ∈ holes p st.labels := fun D hD => hselh D (hTmem D hD).1
  have hEae : ∀ᵐ x ∂volume.restrict (cube y S),
      ∑ᶠ D ∈ sel, (dat.lin ν D).E x = ∑ D ∈ T, (dat.lin ν D).E x :=
    finsum_mem_ae_eq_finset_sum sel hcount (fun D => (dat.lin ν D).E)
      (fun D => eBall D.rootCenter (1.65 * D.rootRadius)) (cube y S) hQm
      (fun D hD => (hE D hD).1) hfin
  have hgfin : vecLpNorm (2 * d : ℕ) (cube y (2 * S)) g < ⊤ :=
    lt_of_le_of_lt hG2 ENNReal.ofReal_lt_top
  have hwn : ∀ D ∈ T, AEStronglyMeasurable
      (fun x => vecEuclideanNorm ((dat.lin ν D).E x)) volume := by
    intro D hD
    by_contra hnm
    have h1 := (hE D (hTmem D hD).1).2
    have h2 : vecLpNorm (2 * d : ℕ) D.carrier g ≤ vecLpNorm (2 * d : ℕ) (cube y (2 * S)) g :=
      newres_vecLpNorm_mono_set (hcarr D (hTmem D hD).1 (hTmem D hD).2) g
    have h3 : vecLpNorm (2 * d : ℕ) Set.univ (dat.lin ν D).E = ⊤ := by
      unfold vecLpNorm
      rw [Measure.restrict_univ, eLpNorm_of_not_aestronglyMeasurable hnm]
    rw [h3] at h1
    have h4 : ENNReal.ofReal Cp * vecLpNorm (2 * d : ℕ) D.carrier g < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt h2 hgfin)
    exact absurd (top_le_iff.mp h1) h4.ne
  have hpe : ENNReal.ofReal ((2 * d : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ≥0∞) :=
    ENNReal.ofReal_natCast _
  have hp1 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hgs := newres_group_sum_le (p := ((2 * d : ℕ) : ℝ)) hp1 n (t := T) (gen := gen)
    (A := fun D => D.carrier) (Ap := fun D => eBall D.rootCenter (1.65 * D.rootRadius))
    (w := fun D => (dat.lin ν D).E) (U := cube y (2 * S)) (F := g) (C := ENNReal.ofReal Cp)
    (fun D hD => (hG.hole D (hTh D hD)).1.measurableSet)
    (fun D hD => (Foundations.HarnackCore.isOpen_eBall _
      (by obtain ⟨-, -, h, -⟩ := hG.hole D (hTh D hD); linarith only [h])).measurableSet)
    (fun D hD D' hD' hne _ => hG.disjoint D (hTh D hD) D' (hTh D' hD') hne)
    (fun D hD D' hD' hne heq => hgdis D (hTh D hD) D' (hTh D' hD') (Ne.symm hne) heq.symm)
    (fun D hD => hcarr D (hTmem D hD).1 (hTmem D hD).2)
    hgv hwn (fun D hD => (hE D (hTmem D hD).1).1)
    (fun D hD => by
      rw [hpe]
      exact (newres_vecLpNorm_mono_set (Set.subset_univ _) _).trans (hE D (hTmem D hD).1).2)
  rw [hpe] at hgs
  -- the pointwise identity for `f_{ν+1}`
  have hfK : VecMemLp (2 * d : ℕ) (Metric.closedBall y S) (dat.f (ν + 1)) :=
    hdat.2.1 (ν + 1) (by omega) _ hKc
  have hfm : AEStronglyMeasurable (fun x => vecEuclideanNorm (dat.f (ν + 1) x))
      (volume.restrict (cube y S)) :=
    (aesm_vecEuclideanNorm_of_memLp hfK).mono_measure
      (Measure.restrict_mono (hQQ2.trans hQ2K) le_rfl)
  have hfnext := (hdat.2.2.2.2.1 ν hν).2.2.2.2
  have hpt : ∀ᵐ x ∂volume.restrict (cube y S), vecEuclideanNorm (dat.f (ν + 1) x) ≤
      vecEuclideanNorm (g x) + ∑ k ∈ Finset.range (n + 1),
        vecEuclideanNorm (∑ D ∈ T.filter (fun D => gen D = k), (dat.lin ν D).E x) := by
    filter_upwards [ae_restrict_of_ae hfnext, ae_restrict_mem hQm, hEae] with x hfx hxQ hHx
    have hsW : ∑ᶠ z' : Fin d → ℤ, etaPart st S z' x * capTheta p dat n σ Pm st ω ν z' = 1 := by
      rw [← hη1 x]
      refine finsum_congr fun z' => ?_
      by_cases h0 : etaPart st S z' x = 0
      · rw [h0, zero_mul]
      · have hts := hG.eta_support ν z'
        rw [← hSdef] at hts
        have hmem : x ∈ eBall (latticePoint z') (1.02 * S) := hts (subset_tsupport _ h0)
        have hxz := hy hxQ
        rw [hcap z' (fun i => ?_), mul_one]
        have h1 := abs_apply_le_vecEuclideanNorm (x - latticePoint z') i
        have h2 := hxz i (Set.mem_univ i)
        simp only [Set.mem_Ioo, latticePoint, Pi.sub_apply] at h1 h2
        have h3 : vecEuclideanNorm (x - latticePoint z') < 1.02 * S := hmem
        rw [abs_le] at h1 ⊢
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, hS1]
    rw [← hSdef] at hfx
    rw [hfx]
    simp only [vecIndicator]
    split_ifs with hxU
    · rw [hsW, sub_self, zero_smul, zero_add, hHx]
      refine (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      exact newres_gen_fiber_norm_le T (fun D hD => hgle D (hTh D hD))
        (fun D => (dat.lin ν D).E) x
    · rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact add_nonneg (vecEuclideanNorm_nonneg _)
        (Finset.sum_nonneg fun k _ => vecEuclideanNorm_nonneg _)
  -- the plain bound on `Q_S(y)`
  have hex1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hsq2 : (2 * S) ^ (1 / 2 : ℝ) ≤ 2 * S ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hS.le]
    have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hS.le _)
  have hsqn : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS.le _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hGS : 0 ≤ G / S := div_nonneg hG0 hS.le
  set c : ℝ := G / S + 2 * ((n : ℝ) + 1) * Cp * (G / S) with hc
  have hfQ : vecLpNorm (2 * d : ℕ) (cube y S) (dat.f (ν + 1)) ≤
      ENNReal.ofReal (c * S ^ (1 / 2 : ℝ)) := by
    unfold vecLpNorm
    have hu : eLpNorm (fun x => ∑ k ∈ Finset.range (n + 1), vecEuclideanNorm
        (∑ D ∈ T.filter (fun D => gen D = k), (dat.lin ν D).E x)) (2 * d : ℕ)
        (volume.restrict (cube y S)) ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) * Cp * (G / S) *
          S ^ (1 / 2 : ℝ)) := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans ?_
      refine hgs.trans ?_
      have h2 : ((n : ℝ≥0∞) + 1) * ENNReal.ofReal Cp * vecLpNorm (2 * d : ℕ)
          (cube y (2 * S)) g ≤ ((n : ℝ≥0∞) + 1) * ENNReal.ofReal Cp *
          ENNReal.ofReal (G / S * (2 * S) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl hG2
      refine h2.trans ?_
      have e1 : ((n : ℝ≥0∞) + 1) * ENNReal.ofReal Cp *
          ENNReal.ofReal (G / S * (2 * S) ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (((n : ℝ) + 1) * Cp * (G / S * (2 * S) ^ (1 / 2 : ℝ))) := by
        have hn1 : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [ENNReal.ofReal_add hn0 zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rw [hn1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [e1]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hsq2 hGS
      have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((n : ℝ) + 1) * Cp)
      nlinarith only [h3]
    have hg1 : eLpNorm (fun x => vecEuclideanNorm (g x)) (2 * d : ℕ)
        (volume.restrict (cube y S)) ≤ ENNReal.ofReal (G / S * S ^ (1 / 2 : ℝ)) := hG1
    calc eLpNorm (fun x => vecEuclideanNorm (dat.f (ν + 1) x)) (2 * d : ℕ)
          (volume.restrict (cube y S))
        ≤ eLpNorm (fun x => vecEuclideanNorm (g x) + ∑ k ∈ Finset.range (n + 1),
            vecEuclideanNorm (∑ D ∈ T.filter (fun D => gen D = k), (dat.lin ν D).E x))
            (2 * d : ℕ) (volume.restrict (cube y S)) :=
          eLpNorm_mono_ae_real hfm (hpt.mono fun x hx => by
            rwa [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)])
      _ ≤ eLpNorm (fun x => vecEuclideanNorm (g x)) (2 * d : ℕ) (volume.restrict (cube y S)) +
          eLpNorm (fun x => ∑ k ∈ Finset.range (n + 1), vecEuclideanNorm
            (∑ D ∈ T.filter (fun D => gen D = k), (dat.lin ν D).E x)) (2 * d : ℕ)
            (volume.restrict (cube y S)) := eLpNorm_add_le hex1
      _ ≤ ENNReal.ofReal (G / S * S ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (2 * ((n : ℝ) + 1) * Cp * (G / S) * S ^ (1 / 2 : ℝ)) := add_le_add hg1 hu
      _ = ENNReal.ofReal (c * S ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hc]
          congr 1
          ring
  have hav := newres_cube_avg_of_plain hd0 y hS (dat.f (ν + 1)) (c := c) hfQ
  calc ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (cube y S) (dat.f (ν + 1))
      ≤ ENNReal.ofReal S * ENNReal.ofReal c := mul_le_mul' le_rfl hav
    _ = ENNReal.ofReal (S * c) := (ENNReal.ofReal_mul hS.le).symm
    _ = ENNReal.ofReal (G * (1 + 2 * ((n : ℝ) + 1) * Cp)) := by
        congr 1
        rw [hc]
        field_simp

end IsotropicDrift.Construction

end

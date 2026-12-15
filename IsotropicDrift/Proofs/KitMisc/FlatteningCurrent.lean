/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Foundations.Flattening.Current
import IsotropicDrift.Proofs.KitMisc.CurrentTransport
import IsotropicDrift.Proofs.KitMisc.Partition
import PDEFoundation.Analysis.HilbertDictionary

/-!
# The kit's current representative

The uniform adjoint estimate on finite sampling families yields the kit
operator on native fields, with the same locality and linearity.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Proofs.KitMisc

variable {d : ℕ}

private theorem toHilbertVectorLp_add_smul {Ω : Set (Vec d)} {q q' : Vec d → Vec d} (c : ℝ)
    (hq : GradMemLpOn Ω 2 q) (hq' : GradMemLpOn Ω 2 q')
    (hs : GradMemLpOn Ω 2 (fun x => q x + c • q' x)) :
    hs.toHilbertVectorLp = hq.toHilbertVectorLp + c • hq'.toHilbertVectorLp := by
  apply Lp.ext
  filter_upwards [native_ae hs, native_ae hq, native_ae hq',
    Lp.coeFn_add hq.toHilbertVectorLp (c • hq'.toHilbertVectorLp),
    Lp.coeFn_smul c hq'.toHilbertVectorLp] with x hsx hqx hqx' hadd hsmul
  apply (Internal.toHilbert (d := d)).symm.injective
  change _ = _ at hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, map_add, map_smul,
    Internal.toHilbert_symm_apply, Internal.toHilbert_symm_apply, Internal.toHilbert_symm_apply,
    hsx, hqx, hqx']

private theorem toScalarLp_add_smul {Ω : Set (Vec d)} {f f' : Vec d → ℝ} (c : ℝ)
    (hf : MemLp f 2 (volumeOn Ω)) (hf' : MemLp f' 2 (volumeOn Ω))
    (hs : MemLp (fun x => f x + c * f' x) 2 (volumeOn Ω)) :
    hs.toLp _ = hf.toLp f + c • hf'.toLp f' := by
  apply Lp.ext
  filter_upwards [hs.coeFn_toLp, hf.coeFn_toLp, hf'.coeFn_toLp,
    Lp.coeFn_add (hf.toLp f) (c • hf'.toLp f'), Lp.coeFn_smul c (hf'.toLp f')] with
    x hsx hfx hfx' hadd hsmul
  rw [hsx, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hfx, hfx', smul_eq_mul]

private theorem native_map_add_smul {Ω : Set (Vec d)}
    (Q : HilbertVectorLp Ω 2 × ScalarLp Ω 2 →ₗ[ℝ] HilbertVectorLp Ω 2)
    {q q' : Vec d → Vec d} {f f' : Vec d → ℝ} (c : ℝ)
    (hq : GradMemLpOn Ω 2 q) (hq' : GradMemLpOn Ω 2 q')
    (hf : MemLp f 2 (volumeOn Ω)) (hf' : MemLp f' 2 (volumeOn Ω))
    (hqs : GradMemLpOn Ω 2 (fun x => q x + c • q' x))
    (hfs : MemLp (fun x => f x + c * f' x) 2 (volumeOn Ω)) :
    (fun x => (Q (hqs.toHilbertVectorLp, hfs.toLp _) x).toVec) =ᵐ[volumeOn Ω]
      fun x => (Q (hq.toHilbertVectorLp, hf.toLp f) x).toVec +
        c • (Q (hq'.toHilbertVectorLp, hf'.toLp f') x).toVec := by
  have hp : (hqs.toHilbertVectorLp, hfs.toLp _) =
      (hq.toHilbertVectorLp, hf.toLp f) + c • (hq'.toHilbertVectorLp, hf'.toLp f') :=
    Prod.ext (toHilbertVectorLp_add_smul c hq hq' hqs) (toScalarLp_add_smul c hf hf' hfs)
  rw [hp, map_add, map_smul]
  let J := Q (hq.toHilbertVectorLp, hf.toLp f)
  let J' := Q (hq'.toHilbertVectorLp, hf'.toLp f')
  filter_upwards [Lp.coeFn_add J (c • J'), Lp.coeFn_smul c J'] with x hx hx'
  change (Internal.toHilbert (d := d)).symm ((J + c • J') x) = _
  rw [hx, Pi.add_apply, hx', Pi.smul_apply, map_add, map_smul, Internal.toHilbert_symm_apply,
    Internal.toHilbert_symm_apply]

private theorem hilbert_ae_of_native_ae {Ω E : Set (Vec d)} (hE : E ⊆ Ω)
    {q q' : Vec d → Vec d}
    (hq : GradMemLpOn Ω 2 q) (hq' : GradMemLpOn Ω 2 q')
    (he : q =ᵐ[volumeOn E] q') :
    ⇑hq.toHilbertVectorLp =ᵐ[volumeOn E] ⇑hq'.toHilbertVectorLp := by
  have hμ : volumeOn E ≤ volumeOn Ω := Measure.restrict_mono_set _ hE
  filter_upwards [ae_mono hμ hq.coeFn_toHilbertVectorLp, ae_mono hμ hq'.coeFn_toHilbertVectorLp, he]
    with x hx hx' heq
  rw [hx, hx', toHilbertVecField, toHilbertVecField, heq]

/-- **Lemma `l.flattening`(ii)** (Section 8), `C₁ = 3`. -/
theorem l_flattening_current (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∃ qhat : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
      (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d, FlatSpec κ qhat := by
  classical
  obtain ⟨C, hC, hflat⟩ := flattening_ii d hd 3
  obtain ⟨Φ, hΦ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := exists_partitionProfile d
  let κ : KitConstants d :=
    { mollifier := Φ
      mollifier_spec := hΦ
      partition := π
      partition_spec := hπ
      C := max 1 C
      one_le_C := le_max_left _ _
      cStar := 1
      cStar_pos := one_pos
      RStar := 1
      RStar_pos := one_pos
      gStar := 1
      gStar_pos := one_pos
      vStar := 1
      vStar_pos := one_pos
      mThr := fun _ _ => 0 }
  let qhat (Ω : Set (Vec d)) (Ls : Set (Label d)) (ζ : Label d → Vec d → ℝ)
      (q : Vec d → Vec d) (f : Vec d → ℝ) : Vec d → Vec d :=
    if h : FlatHyp Ω Ls ζ then
      if hq : GradMemLpOn Ω 2 q then
        if hf : MemLp f 2 (volumeOn Ω) then
          letI : Fintype Ls := h.2.1.fintype
          let Q := (hflat h.1 (samplingFamily h)).choose
          fun x => (Q (hq.toHilbertVectorLp, hf.toLp f) x).toVec
        else q
      else q
    else q
  refine ⟨κ, qhat, ?_⟩
  intro Ω Ls ζ h
  let _ : Fintype Ls := h.2.1.fintype
  let Q := (hflat h.1 (samplingFamily h)).choose
  have hQ := (hflat h.1 (samplingFamily h)).choose_spec
  have hread (q : Vec d → Vec d) (f : Vec d → ℝ)
      (hq : GradMemLpOn Ω 2 q) (hf : MemLp f 2 (volumeOn Ω)) :
      qhat Ω Ls ζ q f = fun x => (Q (hq.toHilbertVectorLp, hf.toLp f) x).toVec := by
    simp only [qhat, dite_eq_left h, dite_eq_left hq, dite_eq_left hf, Q]
  refine ⟨?_, ?_, ?_⟩
  · intro q f ⟨hq, hf, hw⟩
    rw [hread q f hq hf]
    obtain ⟨⟨r, hr, hR⟩, hest⟩ := hQ.2 _ _ (satisfiesCurrentEquation hq hf hw)
    exact ⟨vecMemLp_native _, currentDecomposition h hq _ r hr hR,
      currentEstimate h hq hf _ hC (le_max_right 1 C) hest⟩
  · intro q f q' f' c ⟨hq, hf, _⟩ ⟨hq', hf', _⟩
    have hqs : GradMemLpOn Ω 2 (fun x => q x + c • q' x) :=
      fun j => (hq j).add ((hq' j).const_smul c)
    have hfs : MemLp (fun x => f x + c * f' x) 2 (volumeOn Ω) :=
      hf.add (hf'.const_smul c)
    rw [hread _ _ hqs hfs, hread q f hq hf, hread q' f' hq' hf']
    exact native_map_add_smul Q c hq hq' hf hf' hqs hfs
  · intro q f q' f' ⟨hq, hf, _⟩ ⟨hq', hf', _⟩ hef heq
    have hff' : hf.toLp f = hf'.toLp f' :=
      Lp.ext (hf.coeFn_toLp.trans (hef.trans hf'.coeFn_toLp.symm))
    have hqq' := hilbert_ae_of_native_ae sdiff_subset hq hq' heq
    rw [← samplingFamily_coreUnion h] at hqq'
    rw [hread q f hq hf, hread q' f' hq' hf', ← hff', hQ.1 _ _ _ hqq']

end IsotropicDrift.Construction

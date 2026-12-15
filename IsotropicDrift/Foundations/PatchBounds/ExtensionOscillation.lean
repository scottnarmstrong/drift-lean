/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Foundations.PatchBounds.Cover
import IsotropicDrift.Foundations.PatchBounds.Oscillation
import IsotropicDrift.Foundations.PatchCore.CoverNorm
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Oscillation off a fixed obstacle through the extension operator

The estimate of Section 11 for a global `W^{1,2d}` function `u`: with the extension `T`
of p.extension, the locality clause (ii) on the balls `B_{R/200}(y)`, `y ∈ A`, and the
oscillation inequality on `A` give `‖u - (u)_{A∖K}‖_{L^{2d}(A∖K)} ≤ C R ‖∇u‖_{L^{2d}(A⁺∖K)}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

variable {d : ℕ}

/-- Weak gradients in `L^q`, `q ≥ 1`, of one function on `ℝ^d` agree a.e. -/
theorem patch_weakGradient_ae_eq {q : ℝ≥0∞} (hq : 1 ≤ q) {u : Vec d → ℝ}
    {D D' : Vec d → Vec d} (h : HasWeakGradientOn univ u D) (h' : HasWeakGradientOn univ u D')
    (hD : VecMemLp q univ D) (hD' : VecMemLp q univ D') : D =ᵐ[volume] D' := by
  have hi (i : Fin d) : (fun x => D x i) =ᵐ[volume] fun x => D' x i := by
    have hl : LocallyIntegrableOn (fun x => D x i) univ volume := by
      refine ((?_ : MemLp (fun x => D x i) q volume).locallyIntegrable hq).locallyIntegrableOn _
      simpa only [Measure.restrict_univ] using hD i
    have hl' : LocallyIntegrableOn (fun x => D' x i) univ volume := by
      refine ((?_ : MemLp (fun x => D' x i) q volume).locallyIntegrable hq).locallyIntegrableOn _
      simpa only [Measure.restrict_univ] using hD' i
    have := HasWeakPartialDerivOn.ae_eq isOpen_univ hl hl' (h i) (h' i)
    simpa only [volumeOn, Measure.restrict_univ] using this
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact funext hx

/-- **The extension step of Section 11.** For a fixed obstacle `K` whose balls meeting
`A⁺` have radius at most `η_ext R/200`, every `u ∈ W^{1,2d}(ℝ^d)` satisfies
`‖u - (u)_{A∖K}‖_{L^{2d}(A∖K)} ≤ C R ‖∇u‖_{L^{2d}(A⁺∖K)}`. -/
theorem patch_extension_oscillation (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d)
      (ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ),
      ExtSpec κ p ext → κ.Standing p →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (x : Vec d) (R : ℝ), 0 < R →
        (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ clearAplus x R).Nonempty →
          β.radius ≤ etaExt d * (R / 200)) →
        ∀ u : W1pFunction (univ : Set (Vec d)) (2 * d : ℕ),
          eLpNorm (fun y => u.toFun y - ⨍ z in clearA x R \ obstacleSet Bs, u.toFun z)
              (2 * d : ℕ) (volume.restrict (clearA x R \ obstacleSet Bs)) ≤
            ENNReal.ofReal (C * R) *
              vecLpNorm (2 * d : ℕ) (clearAplus x R \ obstacleSet Bs) u.grad := by
  obtain ⟨N, hcover⟩ := patch_annulus_cover d
  obtain ⟨C, hC, hosc⟩ := patch_annulus_oscillation hd
  have hκ0 : 0 < κ.C := zero_lt_one.trans_le κ.one_le_C
  refine ⟨C * ((N + 1) * κ.C), by positivity, ?_⟩
  intro p ext hExt hκ n Bs hBs x R hR hrad u
  let q : ℝ≥0∞ := (2 * d : ℕ)
  have hq : 1 ≤ q := by
    dsimp only [q]; exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hqm : q ∈ extExponents d := Or.inr (Or.inl rfl)
  let K := obstacleSet Bs
  have hKo : IsOpen Kᶜ := isClosed_closure.isOpen_compl
  let v : W1pFunction Kᶜ q :=
    ⟨u.toFun, u.grad, u.memLp.mono_measure (Measure.restrict_mono_set _ (subset_univ _)),
      fun i => (u.gradMemLp i).mono_measure (Measure.restrict_mono_set _ (subset_univ _)),
      u.hasWeakGradient.restrict hKo (subset_univ _)⟩
  obtain ⟨hid, _, _, _, _, h_i, _, h_ii, _⟩ := hExt hκ n Bs hBs
  obtain ⟨DT, hTm, hDTm, hDTw, _, _⟩ := h_i q hqm v
  let T : Vec d → ℝ := ext Bs u.toFun
  let W : W1pFunction (univ : Set (Vec d)) q :=
    ⟨T, DT, by
        change MemLp T q (volume.restrict univ)
        rw [Measure.restrict_univ]
        exact hTm, hDTm, hDTw⟩
  obtain ⟨z, hz, hzp⟩ := hcover x R hR
  have hρ : 0 < R / 200 := by positivity
  let M := vecLpNorm q (clearAplus x R \ K) u.grad
  -- the locality estimate on each ball of the cover
  have hball (j : Fin N) :
      vecLpNorm q (eBall (z j) (R / 200)) DT ≤ ENNReal.ofReal κ.C * M := by
    have hsub : eBall (z j) (R / 200) ⊆ clearAplus x R :=
      (eBall_mono_radius _ (by linarith only [hρ])).trans (hzp j)
    have hradius : ∀ β ∈ Bs,
        (closure (eBall β.center β.radius) ∩ eBall (z j) (R / 200)).Nonempty →
          β.radius ≤ etaExt d * (R / 200) := fun β hβ hm =>
      hrad β hβ (hm.mono (inter_subset_inter_right _ hsub))
    obtain ⟨Dj, hDjw, _, hDjm, hDj, _⟩ := (h_ii (z j) (R / 200) hρ hradius).2 q hqm v
    have he : Dj =ᵐ[volume] DT := patch_weakGradient_ae_eq hq hDjw hDTw hDjm hDTm
    have heq : vecLpNorm q (eBall (z j) (R / 200)) DT =
        vecLpNorm q (eBall (z j) (R / 200)) Dj := by
      refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [he] with y hy
      rw [hy]
    rw [heq]
    refine hDj.trans (mul_le_mul_right ?_ _)
    exact eLpNorm_mono_measure _
      (Measure.restrict_mono_set _ (sdiff_subset_sdiff_left (hzp j)))
  -- the cover of the annulus
  have hgm : AEStronglyMeasurable (fun y => vecEuclideanNorm (DT y)) volume := by
    have : AEMeasurable DT volume := aemeasurable_pi_iff.mpr fun i => by
      have h := (hDTm i).aestronglyMeasurable.aemeasurable
      rwa [Measure.restrict_univ] at h
    exact (continuous_vecEuclideanNorm.measurable.comp_aemeasurable this).aestronglyMeasurable
  have hAm : MeasurableSet (clearA x R) := by
    have hc : Continuous (fun y : Vec d => vecEuclideanNorm (y - x)) :=
      continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
  have hA : vecLpNorm q (clearA x R) DT ≤ ENNReal.ofReal ((N + 1) * κ.C) * M := by
    have h := PatchCore.patch_eLpNorm_le_sum_of_cover hq hAm
      (fun j : Fin N => (eBall_isOpen (z j) (R / 200)).measurableSet) hz
      (f := fun y => vecEuclideanNorm (DT y)) hgm.restrict (fun _ => hgm.restrict)
    refine h.trans ((Finset.sum_le_sum fun j _ => hball j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only) hκ0.le)) _
  have h := hosc x R hR W (clearA x R \ K) sdiff_subset
  have hEm : MeasurableSet (clearA x R \ K) := hAm.diff isClosed_closure.measurableSet
  have hTu : EqOn T u.toFun (clearA x R \ K) := fun y hy => hid v.toFun y hy.2
  have hmean : (⨍ z in clearA x R \ K, W.toFun z) = ⨍ z in clearA x R \ K, u.toFun z :=
    average_congr ((ae_restrict_iff' hEm).mpr (ae_of_all _ hTu))
  have hlhs : eLpNorm (fun y => W.toFun y - ⨍ z in clearA x R \ K, W.toFun z) q
        (volume.restrict (clearA x R \ K)) =
      eLpNorm (fun y => u.toFun y - ⨍ z in clearA x R \ K, u.toFun z) q
        (volume.restrict (clearA x R \ K)) := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' hEm).mpr (ae_of_all _ fun y hy => ?_))
    rw [hmean]
    exact congrArg (fun t => t - _) (hTu hy)
  change eLpNorm (fun y => u.toFun y - ⨍ z in clearA x R \ K, u.toFun z) q
    (volume.restrict (clearA x R \ K)) ≤ _
  rw [← hlhs]
  refine h.trans ((mul_le_mul_right hA _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end IsotropicDrift.Foundations.PatchBounds

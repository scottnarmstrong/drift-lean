/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.Cutoffs
import IsotropicDrift.Foundations.PatchA.Datum
import IsotropicDrift.Foundations.PatchA.Gradient
import IsotropicDrift.Foundations.PatchA.Flux
import IsotropicDrift.Proofs.UpdateMeasPatch.ActiveUnion
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchDatum
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchE
import IsotropicDrift.Proofs.UpdateMeasPatch.PatchSplit

/-!
# Support and integrability of one compact correction

The output `(w, P, 𝓔)` of `l.patch` vanishes almost everywhere off `B_{1.65}`, `𝓔` lies in
`L^{2d}`, and `w` is bounded if `v` is (Section 11).  These facts make the
locally finite sums and products over all selected holes locally integrable.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasPatch

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d} {F Dv ξ : Vec d → Vec d}
  {v : Vec d → ℝ} {out : PatchOut d}

/-- The cutoff of a neighbour vanishes off `B_{1.65}`. -/
private theorem cutoff_eq_zero_off (G : PatchGeom κ p n H tr D) {j : Hole d}
    (hj : j ∈ insert D (patchI p H D)) {x : Vec d}
    (hx : x ∉ eBall D.rootCenter (1.65 * D.rootRadius)) : holeCutoff p H j x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (G.tsupport_subset hj h)

/-- **The output vanishes off `B_{1.65}`.** -/
theorem patchOut_ae_zero_off (X : PatchCtx κ p kit n H tr D c)
    (hout : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
      out.w x = 0 ∧ out.P x = 0 ∧ out.E x = 0 := by
  have G := X.geom
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp hout
  have hI : (patchI p H D).Finite := G.finite
  have hmem : ∀ j ∈ patchI p H D, j ∈ insert D (patchI p H D) := fun j hj =>
    mem_insert_of_mem _ hj
  have hv : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → v x = 0 := by
    obtain ⟨-, -, -, -, -, ⟨T, -, hTD, hT⟩, -⟩ := hdata
    filter_upwards [hT] with x hx hxB
    refine (hx fun hxT => hxB ?_).1
    exact patch_ball165_of_mem G (hTD hxT)
  have hDχ := G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1
  have hDω : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ hI.toFinset, Dω j x =
      patchCoef p H D j • classicalGradient (holeCutoff p H j) x :=
    (Finset.eventually_all _).mpr fun j hj => by
      have hj' := hI.mem_toFinset.1 hj
      exact G.ae_eq_omegaGradient hj' (W.2.2.2 j hj').1 (W.2.2.2 j hj').2
  have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
      x ∉ eBall D.rootCenter (1.65 * D.rootRadius) →
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x = 0 :=
    (Finset.eventually_all _).mpr fun j hj =>
      X.patcha_ae_zero_off hdata W (G.finite_insert.mem_toFinset.mp hj)
  filter_upwards [hw, hP, hE, hv, hDχ, hDω, ha] with x hw hP hE hv hDχ hDω ha hxB
  have hgrad : ∀ j ∈ insert D (patchI p H D),
      classicalGradient (holeCutoff p H j) x = 0 := fun j hj =>
    G.gradient_off_clearA (G.mem_of_mem_insert hj)
      (fun h => hxB (G.clearA_subset hj h))
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]
    unfold patchW
    rw [hv hxB, G.mask_eq_zero_off hxB, zero_mul, zero_add, zero_add]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun j hj => ?_
    have h0 : patchOmega p H D j x = 0 := by
      unfold patchOmega
      rw [cutoff_eq_zero_off G (hmem j hj) hxB, zero_mul]
    rw [h0, mul_zero, zero_mul]
  · rw [hP, indicator_of_notMem hxB]
  · rw [hE]
    unfold patchE
    have h1 : matTVec (c x) (Dχ x) = 0 := by
      rw [hDχ, hgrad D (mem_insert _ _), matTVec_zero']
    have h2 : ∑ᶠ D' ∈ patchI p H D, (holeCutoff p H D D'.rootCenter *
        (dF x - patchMean p H dF D')) • matTVec (c x) (Dω D' x) = 0 := by
      refine finsum_mem_eq_zero_of_forall_eq_zero fun j hj => ?_
      rw [hDω j (hI.mem_toFinset.2 hj), hgrad j (hmem j hj), smul_zero, matTVec_zero',
        smul_zero]
    have h3 : ∑ᶠ D' ∈ insert D (patchI p H D),
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) D' x = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun j hj =>
        ha j (G.finite_insert.mem_toFinset.2 hj) hxB
    rw [h1, h2, h3, smul_zero, sub_zero, add_zero]

/-- **The error `𝓔` is in `L^{2d}`.** -/
theorem memLp_patchOut_E (X : PatchCtx κ p kit n H tr D c)
    (hout : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    VecMemLp (2 * d : ℕ) univ out.E := by
  have G := X.geom
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, -, -, hE⟩ := (isPatchOut_iff ..).mp hout
  have hI : (patchI p H D).Finite := G.finite
  have hdFtop := (X.regular F hdata.1 dF DdF W.1).2
  set B := eBall D.rootCenter (1.8 * D.rootRadius) with hB
  have hBm : MeasurableSet B := (actEBall_isOpen _ _).measurableSet
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 (isBounded_eBall _ _).measure_lt_top.ne
  -- a term `𝐜ᵗ(g ∇ζ_j)` with `g` bounded on `B`
  have hterm : ∀ j ∈ insert D (patchI p H D), ∀ g : Vec d → ℝ, MemLp g ⊤ (volume.restrict B) →
      ∀ t : ℝ, VecMemLp (2 * d : ℕ) univ
        (fun x => matTVec (c x) (g x • t • classicalGradient (holeCutoff p H j) x)) := by
    intro j hj g hg t i
    have hGi : VecMemLp (2 * d : ℕ) B
        (fun x => g x • t • classicalGradient (holeCutoff p H j) x) := by
      intro m
      have h1 : MemLp (fun x => classicalGradient (holeCutoff p H j) x m) ⊤
          (volume.restrict B) :=
        (G.memLp_gradient (G.mem_of_mem_insert hj) m).mono_measure Measure.restrict_le_self
      have h2 : MemLp (fun x => g x * (t * classicalGradient (holeCutoff p H j) x m)) ⊤
          (volume.restrict B) := hg.fun_mul (h1.const_mul t)
      exact h2.mono_exponent le_top
    have h := X.memLp_matTVec Subset.rfl hGi i
    have h0 : ∀ x, x ∉ B → matTVec (c x)
        (g x • t • classicalGradient (holeCutoff p H j) x) i = 0 := by
      intro x hx
      rw [gradient_zero_off_eqBall G hj hx, smul_zero, smul_zero, matTVec_zero']
      rfl
    have h' := (memLp_indicator_iff_restrict hBm).mpr h
    have he : B.indicator (fun x => matTVec (c x)
        (g x • t • classicalGradient (holeCutoff p H j) x) i) =
        fun x => matTVec (c x) (g x • t • classicalGradient (holeCutoff p H j) x) i := by
      funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, h0 x hx]
    rw [he] at h'
    exact h'.restrict _
  have hsmul : ∀ (x : Vec d) (a b : ℝ) (u : Vec d),
      (a * b) • matTVec (c x) u = matTVec (c x) ((a * b) • u) := by
    intro x a b u
    unfold matTVec
    funext i
    simp only [matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsmul' : ∀ (x : Vec d) (a : ℝ) (u : Vec d),
      a • matTVec (c x) u = matTVec (c x) (a • u) := by
    intro x a u
    simpa only [mul_one] using hsmul x a 1 u
  have hT1 : VecMemLp (2 * d : ℕ) univ (fun x =>
      matTVec (c x) (dF x • (1 : ℝ) • classicalGradient (holeCutoff p H D) x)) :=
    hterm D (mem_insert _ _) dF hdFtop 1
  have hT2 : ∀ j ∈ patchI p H D, VecMemLp (2 * d : ℕ) univ (fun x =>
      matTVec (c x) ((holeCutoff p H D j.rootCenter * (dF x - patchMean p H dF j)) •
        patchCoef p H D j • classicalGradient (holeCutoff p H j) x)) := by
    intro j hj
    have hg : MemLp (fun x => holeCutoff p H D j.rootCenter * (dF x - patchMean p H dF j)) ⊤
        (volume.restrict B) :=
      (hdFtop.sub (memLp_top_const (patchMean p H dF j))).const_mul _
    exact hterm j (mem_insert_of_mem _ hj) _ hg (patchCoef p H D j)
  have ha : ∀ j ∈ insert D (patchI p H D), VecMemLp (2 * d : ℕ) univ
      (patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j) := by
    intro j hj i
    have h := X.patcha_memLp hdata W hj (q := (2 * d : ℕ))
      (by exact_mod_cast (show 2 * d ≤ 4 * d by omega)) i
    exact h.restrict _
  intro i
  have hsum : MemLp (fun x =>
      matTVec (c x) (dF x • (1 : ℝ) • classicalGradient (holeCutoff p H D) x) i -
      (∑ j ∈ hI.toFinset, matTVec (c x)
        ((holeCutoff p H D j.rootCenter * (dF x - patchMean p H dF j)) •
          patchCoef p H D j • classicalGradient (holeCutoff p H j) x) i) +
      ∑ j ∈ G.finite_insert.toFinset,
        patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x i)
      (2 * d : ℕ) (volume.restrict univ) :=
    ((hT1 i).sub (memLp_finsetSum _ fun j hj => hT2 j (hI.mem_toFinset.1 hj) i)).add
      (memLp_finsetSum _ fun j hj => ha j (G.finite_insert.mem_toFinset.1 hj) i)
  refine hsum.ae_eq (ae_restrict_of_ae ?_)
  have hDχ := G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1
  have hDω : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ hI.toFinset, Dω j x =
      patchCoef p H D j • classicalGradient (holeCutoff p H j) x :=
    (Finset.eventually_all _).mpr fun j hj => by
      have hj' := hI.mem_toFinset.1 hj
      exact G.ae_eq_omegaGradient hj' (W.2.2.2 j hj').1 (W.2.2.2 j hj').2
  filter_upwards [hE, hDχ, hDω] with x hE hDχ hDω
  rw [hE]
  unfold patchE
  rw [finsum_mem_eq_finite_toFinset_sum _ hI,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_insert]
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  congr 2
  · rw [one_smul, hDχ, hsmul']
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [hDω j hj, hsmul']

/-- **`w` is bounded if `v` is.** -/
theorem memLp_top_patchOut_w (X : PatchCtx κ p kit n H tr D c)
    (hout : IsPatchOut p kit n H tr D c F v Dv ξ out) (hv : MemLp v ⊤ volume) :
    MemLp out.w ⊤ volume := by
  have G := X.geom
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, hw, -, -⟩ := (isPatchOut_iff ..).mp hout
  have hI : (patchI p H D).Finite := G.finite
  have hdFtop := (X.regular F hdata.1 dF DdF W.1).2
  set B := eBall D.rootCenter (1.8 * D.rootRadius) with hB
  have hBm : MeasurableSet B := (actEBall_isOpen _ _).measurableSet
  have hmask : MemLp (fun x => patchPi p H D x * holeCutoff p H D x *
      B.indicator dF x) ⊤ volume := by
    have h1 : MemLp (fun x => patchPi p H D x * holeCutoff p H D x) ⊤ volume :=
      memLp_top_of_bound
        ((G.continuous_pi.mul (G.continuous_cutoff G.mem)).aestronglyMeasurable) 1
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact G.abs_mask_le_one x)
    exact h1.fun_mul ((memLp_indicator_iff_restrict hBm).mpr hdFtop)
  have hsum : MemLp (fun x => ∑ j ∈ hI.toFinset, holeCutoff p H D j.rootCenter *
      patchOmega p H D j x * patchMean p H dF j) ⊤ volume := by
    refine memLp_finsetSum _ fun j hj => ?_
    have hj' := hI.mem_toFinset.1 hj
    have h1 : MemLp (patchOmega p H D j) ⊤ volume := by
      have h2 : MemLp (fun x => holeCutoff p H j x) ⊤ volume :=
        memLp_top_of_bound (G.continuous_cutoff hj'.1).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            exact abs_holeCutoff_le_one j x)
      have he : patchOmega p H D j = fun x => patchCoef p H D j * holeCutoff p H j x := by
        funext x
        rw [G.omega_eq hj']
      rw [he]
      exact h2.const_mul _
    exact (h1.const_mul _).mul_const _
  have h := (hv.add hmask).add hsum
  refine h.ae_eq ?_
  filter_upwards [hw] with x hx
  rw [hx]
  unfold patchW
  rw [finsum_mem_eq_finite_toFinset_sum _ hI]
  change v x + _ + _ = _
  congr 2
  beta_reduce
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB]
  · have h0 : patchPi p H D x * holeCutoff p H D x = 0 :=
      G.mask_eq_zero_off fun h => hxB (G.ball165_subset h)
    rw [h0, zero_mul, zero_mul]

end IsotropicDrift.Proofs.UpdateMeasPatch

end

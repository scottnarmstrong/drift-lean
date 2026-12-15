/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Foundations.PatchA.DataLinear
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# Linearity of the compact correction

The compact correction `e.patch` (Section 11) and its error `e.patch.err` (Section 11) are
linear in `(F, v, ξ)` (the linearity clause of `l.patch`(a), Section 11).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c : Vec d → Mat d}
  {F F' Dv Dv' ξ ξ' DdF DdF' Dχ Dχ' : Vec d → Vec d}
  {v v' dF dF' : Vec d → ℝ} {Dω Dω' : Hole d → Vec d → Vec d} {j : Hole d}

/-- The current `Y` is linear in `(F, v, ξ, d_F)`. -/
theorem patchY_add_smul (t : ℝ) (x : Vec d) :
    patchY c D (fun y => F y + t • F' y) (fun y => Dv y + t • Dv' y)
        (fun y => ξ y + t • ξ' y) (fun y => DdF y + t • DdF' y) x =
      patchY c D F Dv ξ DdF x + t • patchY c D F' Dv' ξ' DdF' x := by
  have h : (DdF x + t • DdF' x) + (Dv x + t • Dv' x) =
      (DdF x + Dv x) + t • (DdF' x + Dv' x) := by
    rw [smul_add]
    abel
  unfold patchY
  rw [h, matTVec_add_smul, vecIndicator_add_smul]
  simp only [smul_add]
  abel

/-- The datum `f_j` is linear in the current. -/
theorem patchf_add_smul {Y Y' : Vec d → Vec d} (t : ℝ) (j : Hole d) (x : Vec d) :
    patchf p H D Dχ Dω (fun y => Y y + t • Y' y) j x =
      patchf p H D Dχ Dω Y j x + t * patchf p H D Dχ Dω Y' j x := by
  have h (G : Vec d) : vecDot G (Y x + t • Y' x) =
      vecDot G (Y x) + t * vecDot G (Y' x) := by
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold patchf
  split_ifs
  · rw [h]
  · rw [h]
    ring

/-- The datum computed with one choice of cutoff gradients agrees almost everywhere with the one
computed with another. -/
theorem PatchGeom.patchf_ae_congr (G : PatchGeom κ p n H tr D)
    (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (W' : PatchWitness p H D c F' dF' DdF' Dχ' Dω') (Y : Vec d → Vec d)
    (hj : j ∈ insert D (patchI p H D)) :
    patchf p H D Dχ Dω Y j =ᵐ[volume] patchf p H D Dχ' Dω' Y j :=
  (G.patchf_ae W Y hj).trans (G.patchf_ae W' Y hj).symm

/-- The annular means are linear in `d_F`. -/
theorem PatchGeom.patchMean_add_smul (G : PatchGeom κ p n H tr D)
    (hdF : MemLp dF 2 (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))))
    (hdF' : MemLp dF' 2 (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius))))
    (t : ℝ) (hj : j ∈ insert D (patchI p H D)) :
    patchMean p H (fun x => dF x + t * dF' x) j =
      patchMean p H dF j + t * patchMean p H dF' j := by
  have := isFiniteMeasure_eBall D.rootCenter (1.8 * D.rootRadius)
  have hsub : clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H) ⊆
      eBall D.rootCenter (1.8 * D.rootRadius) :=
    sdiff_subset.trans ((G.clearA_subset hj).trans G.ball165_subset)
  have hi {u : Vec d → ℝ}
      (hu : MemLp u 2 (volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)))) :
      Integrable u (volume.restrict
        (clearA j.rootCenter j.rootRadius \ obstacleSet (holeBalls p H))) :=
    IntegrableOn.mono_set (hu.integrable (by norm_num)) hsub
  unfold patchMean
  rw [setAverage_eq, setAverage_eq, setAverage_eq,
    integral_add (hi hdF) ((hi hdF').const_mul t), integral_const_mul]
  simp only [smul_eq_mul]
  ring

/-- The lifts are linear in the data. -/
theorem PatchCtx.patcha_add_smul (X : PatchCtx κ p kit n H tr D c)
    (hdata : PatchData D c F v Dv ξ) (hdata' : PatchData D c F' v' Dv' ξ')
    (W : PatchWitness p H D c F dF DdF Dχ Dω)
    (W' : PatchWitness p H D c F' dF' DdF' Dχ' Dω') (t : ℝ)
    {f'' : Hole d → Vec d → ℝ}
    (hdom : ClearDomain (obstacleSet (holeBalls p H)) j.rootCenter j.rootRadius
      (fun x => -(f'' j x)))
    (hj : j ∈ insert D (patchI p H D))
    (hf : f'' j =ᵐ[volume] fun x =>
      patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x +
        t * patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF') j x) :
    patcha p kit H f'' j =ᵐ[volume] fun x =>
      patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF)) j x +
        t • patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF')) j x := by
  have G := X.geom
  have hL := X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
    (holeGen p H j) (G.clear j (G.mem_of_mem_insert hj))
  have h1 := X.clearDomain hdata W hj
  have h2 := X.clearDomain hdata' W' hj
  have hsum : (fun x => -(f'' j x)) =ᵐ[volume] fun x =>
      -(patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x) +
        t * -(patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF') j x) := by
    filter_upwards [hf] with x hx
    rw [hx]
    ring
  have h3 : ClearDomain (obstacleSet (holeBalls p H)) j.rootCenter j.rootRadius
      (fun x => -(patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) j x) +
        t * -(patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF') j x)) := by
    refine ⟨hdom.1.ae_eq (ae_restrict_of_ae hsum), ?_⟩
    rw [← integral_congr_ae (ae_restrict_of_ae hsum)]
    exact hdom.2
  exact (hL.2.2.1 _ _ hdom h3 (ae_restrict_of_ae hsum)).trans (hL.2.1 _ _ t h1 h2)

/-- The compact correction is linear in `(F, v, ξ)` (Section 11). -/
theorem PatchCtx.isPatchOut_add_smul (X : PatchCtx κ p kit n H tr D c)
    {out out' : PatchOut d} (t : ℝ)
    (hdata : PatchData D c F v Dv ξ) (hdata' : PatchData D c F' v' Dv' ξ')
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out)
    (h' : IsPatchOut p kit n H tr D c F' v' Dv' ξ' out') :
    IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
      (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
      ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
        fun x => out.E x + t • out'.E x⟩ := by
  have G := X.geom
  obtain ⟨_, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp h
  obtain ⟨_, dF', DdF', Dχ', Dω', W', hw', hP', hE'⟩ := (isPatchOut_iff ..).mp h'
  have hdataC := patchData_add_smul G.standing.1 hdata hdata' t
  have hind : (fun x => vecIndicator D.carrier F x + t • vecIndicator D.carrier F' x) =
      vecIndicator D.carrier (fun x => F x + t • F' x) := by
    funext x
    rw [vecIndicator_add_smul]
  have hsolC := isDirichletSolution_add_smul W.1 W'.1 t
  rw [hind] at hsolC
  have WC : PatchWitness p H D c (fun x => F x + t • F' x) (fun x => dF x + t * dF' x)
      (fun x => DdF x + t • DdF' x) Dχ Dω := ⟨hsolC, W.2⟩
  refine (isPatchOut_iff ..).mpr ⟨hdataC, _, _, Dχ, Dω, WC, ?_⟩
  have hmean (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :=
    G.patchMean_add_smul W.1.2.2.2.1 W'.1.2.2.2.1 t hj
  have hY : patchY c D (fun x => F x + t • F' x) (fun x => Dv x + t • Dv' x)
        (fun x => ξ x + t • ξ' x) (fun x => DdF x + t • DdF' x) =
      fun x => patchY c D F Dv ξ DdF x + t • patchY c D F' Dv' ξ' DdF' x :=
    funext fun x => patchY_add_smul t x
  let a := patcha p kit H (patchf p H D Dχ Dω (patchY c D F Dv ξ DdF))
  let a' := patcha p kit H (patchf p H D Dχ' Dω' (patchY c D F' Dv' ξ' DdF'))
  let aC := patcha p kit H (patchf p H D Dχ Dω (patchY c D (fun x => F x + t • F' x)
    (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
    (fun x => DdF x + t • DdF' x)))
  have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j ∈ G.finite_insert.toFinset,
      aC j x = a j x + t • a' j x := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    have hj0 := G.finite_insert.mem_toFinset.mp hj
    refine X.patcha_add_smul hdata hdata' W W' t (X.clearDomain hdataC WC hj0) hj0 ?_
    filter_upwards [G.patchf_ae_congr W W' (patchY c D F' Dv' ξ' DdF') hj0] with x hx
    rw [hY, patchf_add_smul, hx]
  have hJ : ∀ᵐ x ∂(volume : Measure (Vec d)),
      patchJ p H D (patchY c D (fun x => F x + t • F' x) (fun x => Dv x + t • Dv' x)
          (fun x => ξ x + t • ξ' x) (fun x => DdF x + t • DdF' x)) aC x =
        patchJ p H D (patchY c D F Dv ξ DdF) a x +
          t • patchJ p H D (patchY c D F' Dv' ξ' DdF') a' x := by
    filter_upwards [ha] with x hx
    rw [G.patchJ_eq, G.patchJ_eq, G.patchJ_eq, patchY_add_smul,
      Finset.sum_congr rfl hx, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
      smul_sub, smul_comm t]
    abel
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hw, hw'] with x hx hx'
    rw [hx, hx']
    unfold patchW
    have hs : ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H (fun x => dF x + t * dF' x) D' =
        (∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF D') +
        t * ∑ᶠ D' ∈ patchI p H D, holeCutoff p H D D'.rootCenter *
          patchOmega p H D D' x * patchMean p H dF' D' := by
      simp only [finsum_mem_eq_finite_toFinset_sum _ G.finite, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmean i (mem_insert_of_mem D (G.finite.mem_toFinset.mp hi))]
      ring
    rw [hs]
    ring
  · have hsweep := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
      SweepDomain.outward (patchVA p n H tr D)
    have hin := X.sweepInput hdata W
    have hin' := X.sweepInput hdata' W'
    have hinC := X.sweepInput hdataC WC
    have hlin := (hsweep.2.1 _ _ t hin hin').2
    have hdet := (hsweep.2.2.1 _ _ G.pairs rfl rfl _
      (fun x => patchJ p H D (patchY c D F Dv ξ DdF) a x +
        t • patchJ p H D (patchY c D F' Dv' ξ' DdF') a' x) hinC
      (ae_restrict_of_ae hJ)).2
    have hT := (ae_restrict_iff' (eBall_isOpen D.rootCenter
      (1.65 * D.rootRadius)).measurableSet).mp (hdet.trans hlin)
    filter_upwards [hP, hP', hT] with x hx hx' hxT
    rw [hx, hx']
    by_cases hxB : x ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · simp only [indicator_of_mem hxB]
      exact (hxT hxB).symm
    · simp only [indicator_of_notMem hxB, smul_zero, add_zero]
  · have hgrad : ∀ᵐ x ∂(volume : Measure (Vec d)), Dχ x = Dχ' x :=
      (G.ae_eq_classicalGradient G.mem W.2.1 W.2.2.1).trans
        (G.ae_eq_classicalGradient G.mem W'.2.1 W'.2.2.1).symm
    have homega : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i ∈ G.finite.toFinset,
        Dω i x = Dω' i x := by
      refine (Finset.eventually_all _).mpr fun i hi => ?_
      have hi' := G.finite.mem_toFinset.mp hi
      exact (G.ae_eq_omegaGradient hi' (W.2.2.2 i hi').1 (W.2.2.2 i hi').2).trans
        (G.ae_eq_omegaGradient hi' (W'.2.2.2 i hi').1 (W'.2.2.2 i hi').2).symm
    filter_upwards [hE, hE', ha, hgrad, homega] with x hx hx' hxa hxg hxo
    rw [hx, hx']
    unfold patchE
    simp only [finsum_mem_eq_finite_toFinset_sum _ G.finite,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_insert]
    have hsa : ∑ j ∈ G.finite_insert.toFinset, aC j x =
        (∑ j ∈ G.finite_insert.toFinset, a j x) +
          t • ∑ j ∈ G.finite_insert.toFinset, a' j x := by
      rw [Finset.sum_congr rfl hxa, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hsm : ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
          ((dF x + t * dF' x) - patchMean p H (fun x => dF x + t * dF' x) i)) •
          matTVec (c x) (Dω i x) =
        (∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
          (dF x - patchMean p H dF i)) • matTVec (c x) (Dω i x)) +
        t • ∑ i ∈ G.finite.toFinset, (holeCutoff p H D i.rootCenter *
          (dF' x - patchMean p H dF' i)) • matTVec (c x) (Dω' i x) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hmean i (mem_insert_of_mem D (G.finite.mem_toFinset.mp hi)), ← hxo i hi,
        smul_smul, ← add_smul]
      congr 1
      ring
    change _ = _ - _ + ∑ j ∈ G.finite_insert.toFinset, aC j x
    rw [hsm, hsa, ← hxg, smul_add, smul_sub, add_smul, mul_smul]
    abel

end IsotropicDrift.Foundations.PatchA

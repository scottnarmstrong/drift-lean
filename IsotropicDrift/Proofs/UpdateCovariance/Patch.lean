/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Cutoffs
public import IsotropicDrift.Proofs.UpdateCovariance.Sobolev
public import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Current
import IsotropicDrift.Proofs.Holes.ComponentTopology

/-!
# The compact correction commutes with the motions (Section 11, Lemma `l.patch`)

The relation `IsPatchOut` is moved by `x ↦ O x + z`: the data of Lemma `l.patch`, the Dirichlet
solution and the bounded cutoff gradients move pointwise; the lifts and the sweep potential move
by the covariance clauses of Propositions `p.clearing`(i) and `p.sweep`(iv), which apply to data
in the domains of these operators. Membership in the domains is supplied by the setting
`PatchCtx` of the original hole.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.PatchA PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-! ### Domains of the operators -/

/-- The domain of the lift commutes with the motion and respects a.e. classes. -/
theorem clearDomain_move {K : Set (Vec d)} {xs : Vec d} {R : ℝ} {f f' : Vec d → ℝ}
    (hf : ∀ᵐ y ∂(volume : Measure (Vec d)), f' (g.T y) = f y) (h : ClearDomain K xs R f) :
    ClearDomain (g.T '' K) (g.T xs) R f' := by
  have hset : clearA (g.T xs) R \ g.T '' K = g.T '' (clearA xs R \ K) := by
    rw [image_sdiff g.T.injective]
    unfold clearA
    rw [g.image_eAnnulus]
  unfold ClearDomain at h ⊢
  rw [hset]
  have hr : ∀ᵐ y ∂volume.restrict (clearA xs R \ K), f' (g.T y) = f y := ae_restrict_of_ae hf
  refine ⟨?_, ?_⟩
  · rw [g.memLp_image]
    exact h.1.ae_eq (hr.mono fun y hy => hy.symm)
  · rw [g.setIntegral_image, integral_congr_ae hr]
    exact h.2

/-- `∇·J = 0` respects a.e. classes of the current. -/
theorem isDivFreeOn_ae_congr {S : Set (Vec d)} {J J' : Vec d → Vec d}
    (h : J =ᵐ[volume] J') (hJ : IsDivFreeOn S J) : IsDivFreeOn S J' := by
  refine ⟨fun x hx => ?_, fun φ hφ hc hs => ?_⟩
  · obtain ⟨V, hV, hi⟩ := hJ.1 x hx
    exact ⟨V, hV, hi.congr (ae_restrict_of_ae h)⟩
  · rw [← hJ.2 φ hφ hc hs]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with y hy
    rw [hy]

/-- The admissible inputs of `p.sweep` (outward case) commute with the motion. -/
theorem sweepInput_move {Us Vs : Set (Label d)} {x₀ : Vec d} {ρ : ℝ} {VA : Set (Vec d)}
    {J J' : Vec d → Vec d} (hJ : ∀ y, J' (g.T y) = matVecMul g.O (J y))
    (h : SweepInput Us Vs x₀ ρ SweepDomain.outward VA J) :
    SweepInput (g.lab '' Us) (g.lab '' Vs) (g.T x₀) ρ SweepDomain.outward (g.T '' VA) J' := by
  obtain ⟨⟨hρ, hLp, hdiv, hoff⟩, ⟨F, hF1, hF2, hF3⟩, hcl⟩ := h
  have hball : closure (eBall (g.T x₀) ρ) = g.T '' closure (eBall x₀ ρ) := by
    rw [g.image_closure, g.image_eBall]
  have huniv : sweepBprime (g.T x₀) SweepDomain.outward =
      g.T '' sweepBprime x₀ SweepDomain.outward := g.image_univ.symm
  have hcomp {x : Vec d} (hx : x ∈ ballsSet Vs) :
      connectedComponentIn (ballsSet (g.lab '' Vs)) (g.T x) =
        g.T '' connectedComponentIn (ballsSet Vs) x := by
    rw [g.ballsSet_lab, g.image_connectedComponentIn _ hx]
  have hmem {x : Vec d} :
      g.T x ∈ ballsSet (g.lab '' Vs) ∩ closure (eBall (g.T x₀) ρ) ↔
        x ∈ ballsSet Vs ∩ closure (eBall x₀ ρ) := by
    rw [g.ballsSet_lab, hball, mem_inter_iff, mem_inter_iff, g.mem_image_T, g.mem_image_T]
  refine ⟨⟨hρ, ?_, ?_, ?_⟩, ⟨(fun C => g.T '' C) '' F, ?_, ?_, ?_⟩, fun _ => ?_⟩
  · rw [huniv]
    exact g.vecMemLp_move hJ hLp
  · rw [huniv]
    exact g.isDivFreeOn_move hJ hdiv
  · change ∀ᵐ x ∂volume, x ∉ eBall (g.T x₀) ρ → J' x = 0
    rw [g.ae_iff]
    filter_upwards [hoff] with y hy hy'
    rw [hJ, hy (fun h => hy' (g.mem_eBall_T.mpr h)), g.matVecMul_O_zero]
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hF1 C hC
    exact ⟨g.T x, hmem.mpr hx, (hcomp hx.1).symm⟩
  · intro y hy hact
    obtain ⟨x, rfl⟩ := g.T.surjective y
    have hx := hmem.mp hy
    rw [hcomp hx.1]
    refine mem_image_of_mem _ (hF2 x hx ?_)
    obtain ⟨u', hu', hsub, hpos⟩ := hact
    obtain ⟨u, rfl⟩ := g.T.surjective u'
    rw [g.ballsSet_lab, g.mem_image_T] at hu'
    have hcompU : connectedComponentIn (ballsSet (g.lab '' Us)) (g.T u) =
        g.T '' connectedComponentIn (ballsSet Us) u := by
      rw [g.ballsSet_lab, g.image_connectedComponentIn _ hu']
    rw [hcompU, hcomp hx.1, image_subset_image_iff g.T.injective] at hsub
    refine ⟨u, hu', hsub, ?_⟩
    have hset : {w | w ∈ connectedComponentIn (ballsSet (g.lab '' Us)) (g.T u) ∧ J' w ≠ 0} =
        g.T '' {w | w ∈ connectedComponentIn (ballsSet Us) u ∧ J w ≠ 0} := by
      ext w
      obtain ⟨w, rfl⟩ := g.T.surjective w
      rw [g.mem_image_T]
      simp only [mem_ofPred_eq, hcompU, g.mem_image_T, hJ]
      refine and_congr_right fun _ => not_congr ?_
      constructor
      · intro h0
        exact g.matVecMul_O_injective (h0.trans g.matVecMul_O_zero.symm)
      · intro h0
        rw [h0, g.matVecMul_O_zero]
    rwa [hset, g.volume_image] at hpos
  · rw [hF3, image_sUnion]
  · rw [← g.image_closure, ← g.image_eBall, image_subset_image_iff g.T.injective]
    exact hcl rfl

/-! ### The compact correction -/

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d} {n tr : ℕ}
  {H : Set (Label d)} {D : Hole d} {c c' : Vec d → Mat d}
  {F F' Dv Dv' ξ ξ' : Vec d → Vec d} {v v' : Vec d → ℝ}
  (hn : ∀ β ∈ H, β.generation ≤ n)
  (hc : ∀ y, c' (g.T y) = g.O * c y * g.O.transpose)
  (hF : ∀ y, F' (g.T y) = matVecMul g.O (F y))
  (hv : ∀ y, v' (g.T y) = v y)
  (hDv : ∀ y, Dv' (g.T y) = matVecMul g.O (Dv y))
  (hξ : ∀ᵐ y ∂(volume : Measure (Vec d)), ξ' (g.T y) = matVecMul g.O (ξ y))

include hc hF hv hDv hξ

/-- The data of `l.patch` commute with the motion. -/
theorem patchData_move (h : PatchData D c F v Dv ξ) :
    PatchData (g.hole D) c' F' v' Dv' ξ' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨S, hS, hSD, h6⟩, h7⟩ := h
  let ξ₀ : Vec d → Vec d := actVec g.O g.z ξ
  have hξ₀ (y : Vec d) : ξ₀ (g.T y) = matVecMul g.O (ξ y) := g.actVec_T _ _
  have hξe : ξ₀ =ᵐ[volume] ξ' := g.ae_eq_of_T (by
    filter_upwards [hξ] with y hy
    rw [hξ₀, hy])
  have huniv : g.T '' (univ : Set (Vec d)) = univ := g.image_univ
  refine ⟨g.vecMemLp_move hF h1, ?_, ?_, ?_, ?_, ⟨g.T '' S, hS.image g.T.continuous,
    image_mono hSD, ?_⟩, ?_⟩
  · have h := g.memLp_move (U := univ) hv (by rwa [Measure.restrict_univ])
    rwa [huniv, Measure.restrict_univ] at h
  · have h := g.hasWeakGradientOn_move hv hDv h3
    rwa [huniv] at h
  · have h := g.vecMemLp_move hDv h4
    rwa [huniv] at h
  · have h := g.vecMemLp_move hξ₀ h5
    rw [huniv] at h
    intro i
    exact (h i).ae_eq (ae_restrict_of_ae (hξe.mono fun x hx => by rw [hx]))
  · rw [g.ae_iff]
    filter_upwards [h6, hξ] with y hy hy' hnot
    obtain ⟨e1, e2, e3⟩ := hy (fun h => hnot (g.mem_image_T.mpr h))
    exact ⟨by rw [hv, e1], by rw [hDv, e2, g.matVecMul_O_zero],
      by rw [hy', e3, g.matVecMul_O_zero]⟩
  · have hflux (y : Vec d) :
        (fun x => matTVec (c' x) (Dv' x) + ξ₀ x) (g.T y) =
          matVecMul g.O (matTVec (c y) (Dv y) + ξ y) := by
      change matTVec (c' (g.T y)) (Dv' (g.T y)) + ξ₀ (g.T y) = _
      rw [hc, hDv, hξ₀, g.matVecMul_O_add]
      unfold matTVec
      rw [g.transpose_conj, g.matVecMul_conj]
    have h := g.isDivFreeOn_move (J := fun y => matTVec (c y) (Dv y) + ξ y)
      (J' := fun x => matTVec (c' x) (Dv' x) + ξ₀ x) hflux h7
    rw [huniv] at h
    refine isDivFreeOn_ae_congr ?_ h
    filter_upwards [hξe] with x hx
    rw [hx]

include hn

/-- **The compact correction commutes with the motion** (Section 11): if `(w, P, 𝓔F)` is the
compact correction of `(F, v, ξ)` on `D`, the moved triple is the compact correction of the moved
data on the moved hole. -/
theorem isPatchOut_move (X : PatchCtx κ p kit n H tr D c)
    (G' : PatchGeom κ p n (g.lab '' H) tr (g.hole D)) {out : PatchOut d}
    (h : IsPatchOut p kit n H tr D c F v Dv ξ out) :
    IsPatchOut p kit n (g.lab '' H) tr (g.hole D) c' F' v' Dv' ξ' (g.patch out) := by
  obtain ⟨hdata, dF, DdF, Dχ, Dω, W, hw, hP, hE⟩ := (isPatchOut_iff ..).mp h
  have G := X.geom
  have huniv : g.T '' (univ : Set (Vec d)) = univ := g.image_univ
  let dF' : Vec d → ℝ := actScalar g.O g.z dF
  let DdF' : Vec d → Vec d := actVec g.O g.z DdF
  let Dχ' : Vec d → Vec d := actVec g.O g.z Dχ
  let Dω' : Hole d → Vec d → Vec d := fun E => actVec g.O g.z (Dω (g.hole.symm E))
  have hdF (y : Vec d) : dF' (g.T y) = dF y := g.actScalar_T _ _
  have hDdF (y : Vec d) : DdF' (g.T y) = matVecMul g.O (DdF y) := g.actVec_T _ _
  have hDχ (y : Vec d) : Dχ' (g.T y) = matVecMul g.O (Dχ y) := g.actVec_T _ _
  have hDω (E : Hole d) (y : Vec d) : Dω' (g.hole E) (g.T y) = matVecMul g.O (Dω E y) := by
    change actVec g.O g.z (Dω (g.hole.symm (g.hole E))) (g.T y) = _
    rw [g.hole.symm_apply_apply, g.actVec_T]
  have hind (y : Vec d) : vecIndicator (g.hole D).carrier F' (g.T y) =
      matVecMul g.O (vecIndicator D.carrier F y) := by
    classical
    unfold vecIndicator
    by_cases hy : y ∈ D.carrier
    · rw [ite_eq_left (show g.T y ∈ (g.hole D).carrier from g.mem_image_T.mpr hy), ite_eq_left hy,
        hF]
    · rw [ite_eq_right (show g.T y ∉ (g.hole D).carrier from fun h => hy (g.mem_image_T.mp h)),
        ite_eq_right hy, g.matVecMul_O_zero]
  have hI : patchI p (g.lab '' H) (g.hole D) = g.hole '' patchI p H D := g.patchI_move hn D
  have hI0 : insert (g.hole D) (patchI p (g.lab '' H) (g.hole D)) =
      g.hole '' insert D (patchI p H D) := by rw [hI, image_insert_eq]
  have W' : PatchWitness p (g.lab '' H) (g.hole D) c' F' dF' DdF' Dχ' Dω' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hB : eBall (g.hole D).rootCenter (1.8 * (g.hole D).rootRadius) =
          g.T '' eBall D.rootCenter (1.8 * D.rootRadius) := by
        rw [g.image_eBall]
        rfl
      rw [hB]
      refine g.isDirichletSolution_move (fun y => ?_) hind (fun _ => rfl) (fun _ => rfl)
        (fun _ => g.matVecMul_O_zero.symm) hdF hDdF W.1
      rw [hc, g.transpose_conj]
    · have h := g.vecMemLp_move hDχ W.2.1
      rwa [huniv] at h
    · have h := g.hasWeakGradientOn_move (fun y => g.holeCutoff_move hn D y) hDχ W.2.2.1
      rwa [huniv] at h
    · intro E' hE'
      rw [hI] at hE'
      obtain ⟨E, hE, rfl⟩ := hE'
      have h1 := g.vecMemLp_move (hDω E) (W.2.2.2 E hE).1
      have h2 := g.hasWeakGradientOn_move (fun y => g.patchOmega_move hn D E y) (hDω E)
        (W.2.2.2 E hE).2
      rw [huniv] at h1 h2
      exact ⟨h1, h2⟩
  have hY : ∀ᵐ y ∂(volume : Measure (Vec d)),
      patchY c' (g.hole D) F' Dv' ξ' DdF' (g.T y) =
        matVecMul g.O (patchY c D F Dv ξ DdF y) := by
    filter_upwards [hξ] with y hy
    unfold patchY matTVec
    rw [hc, hDdF, hDv, hind, hy, g.transpose_conj, ← g.matVecMul_O_add, g.matVecMul_conj,
      ← g.matVecMul_O_add, ← g.matVecMul_O_add]
  set f := patchf p H D Dχ Dω (patchY c D F Dv ξ DdF) with hfdef
  set f' := patchf p (g.lab '' H) (g.hole D) Dχ' Dω'
    (patchY c' (g.hole D) F' Dv' ξ' DdF') with hf'def
  have hf (j : Hole d) : ∀ᵐ y ∂(volume : Measure (Vec d)), f' (g.hole j) (g.T y) = f j y := by
    classical
    filter_upwards [hY] with y hy
    rw [hfdef, hf'def]
    unfold patchf
    by_cases hj : j = D
    · rw [ite_eq_left (congrArg g.hole hj), ite_eq_left hj, hDχ, hy, g.dot_O]
    · rw [ite_eq_right (fun h => hj (g.hole.injective h)), ite_eq_right hj, hDω, hy, g.dot_O,
        g.hole_rootCenter, g.holeCutoff_move hn]
  set a := patcha p kit H f with hadef
  set a' := patcha p kit (g.lab '' H) f' with ha'def
  have ha (j : Hole d) (hj : j ∈ insert D (patchI p H D)) :
      ∀ᵐ y ∂(volume : Measure (Vec d)), a' (g.hole j) (g.T y) = matVecMul g.O (a j y) := by
    have hjH : j ∈ holes p H := G.mem_of_mem_insert hj
    have hclear := G.clear j hjH
    have hdom := X.clearDomain hdata W hj
    rw [← hfdef] at hdom
    have hL := X.lift G.standing n (holeBalls p H) G.fixed j.rootCenter j.rootRadius
      (holeGen p H j) hclear
    have hcov := hL.2.2.2.1 g.O g.signed g.z _ hdom
    rw [← g.lab_eq_act, ← g.T_apply, ← g.holeBalls_lab p hn] at hcov
    set m := actScalar g.O g.z (fun x => -(f j x)) with hm
    have hmT (y : Vec d) : m (g.T y) = -(f j y) := g.actScalar_T _ _
    have hjH' : g.hole j ∈ holes p (g.lab '' H) := (g.hole_mem_holes hn).mpr hjH
    have hclear' := G'.clear (g.hole j) hjH'
    have hL' := X.lift G'.standing n (holeBalls p (g.lab '' H)) G'.fixed (g.hole j).rootCenter
      (g.hole j).rootRadius (holeGen p (g.lab '' H) (g.hole j)) hclear'
    have hobs : obstacleSet (holeBalls p (g.lab '' H)) =
        g.T '' obstacleSet (holeBalls p H) := by
      rw [g.holeBalls_lab p hn, g.obstacleSet_lab]
    have hmdom : ClearDomain (obstacleSet (holeBalls p (g.lab '' H))) (g.hole j).rootCenter
        (g.hole j).rootRadius m := by
      rw [hobs]
      exact g.clearDomain_move (Filter.Eventually.of_forall hmT) hdom
    have hfdom : ClearDomain (obstacleSet (holeBalls p (g.lab '' H))) (g.hole j).rootCenter
        (g.hole j).rootRadius (fun x => -(f' (g.hole j) x)) := by
      rw [hobs]
      refine g.clearDomain_move ?_ hdom
      filter_upwards [hf j] with y hy
      rw [hy]
    have hmf : m =ᵐ[volume] fun x => -(f' (g.hole j) x) := g.ae_eq_of_T (by
      filter_upwards [hf j] with y hy
      rw [hmT, hy])
    have hcongr := hL'.2.2.1 m (fun x => -(f' (g.hole j) x)) hmdom hfdom (ae_restrict_of_ae hmf)
    have hgen : holeGen p (g.lab '' H) (g.hole j) = holeGen p H j := g.holeGen_hole p hn j
    have hcov' : kit.lift (holeBalls p (g.lab '' H)) (g.hole j).rootCenter (g.hole j).rootRadius
        (holeGen p (g.lab '' H) (g.hole j)) m =ᵐ[volume] actVec g.O g.z (a j) := by
      rw [hgen]
      exact hcov
    have hfinal := hcongr.symm.trans hcov'
    filter_upwards [(g.ae_iff _).mp hfinal] with y hy
    rw [g.actVec_T] at hy
    exact hy
  have haall : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ j ∈ insert D (patchI p H D),
      a' (g.hole j) (g.T y) = matVecMul g.O (a j y) :=
    (ae_ball_iff G.finite_insert.countable).mpr ha
  set J := patchJ p H D (patchY c D F Dv ξ DdF) a with hJdef
  set J' := patchJ p (g.lab '' H) (g.hole D) (patchY c' (g.hole D) F' Dv' ξ' DdF') a'
    with hJ'def
  have hJ : ∀ᵐ y ∂(volume : Measure (Vec d)), J' (g.T y) = matVecMul g.O (J y) := by
    filter_upwards [haall, hY] with y hay hy
    rw [hJdef, hJ'def]
    unfold patchJ
    rw [g.patchPi_move hn, g.holeCutoff_move hn, hy, hI0,
      finsum_mem_image g.hole.injective.injOn, finsum_mem_congr rfl hay, g.matVecMul_O_sub,
      g.matVecMul_O_smul, g.matVecMul_O_finsum]
    refine congrArg _ (finsum_congr fun j => ?_)
    rw [g.matVecMul_O_finsum]
  refine (isPatchOut_iff ..).mpr ⟨g.patchData_move hc hF hv hDv hξ hdata, dF', DdF', Dχ', Dω',
    W', ?_, ?_, ?_⟩
  · refine g.ae_eq_of_T ?_
    filter_upwards [hw] with y hy
    rw [g.patch_w, hy]
    unfold patchW
    rw [hv, g.patchPi_move hn, g.holeCutoff_move hn, hdF, hI,
      finsum_mem_image g.hole.injective.injOn]
    refine congrArg _ (finsum_mem_congr rfl fun E _ => ?_)
    rw [g.hole_rootCenter, g.holeCutoff_move hn, g.patchOmega_move hn,
      g.patchMean_move hn E hdF]
  · have hin := X.sweepInput hdata W
    rw [← hfdef, ← hadef, ← hJdef] at hin
    have hspec := (X.sweep G.standing n).1 _ _ G.pairs D.rootCenter (1.65 * D.rootRadius)
      SweepDomain.outward (patchVA p n H tr D)
    have hcov := (hspec.2.2.2 g.O g.signed g.z J hin).2
    have hpt : actPoint g.O g.z '' patchVA p n H tr D = g.T '' patchVA p n H tr D :=
      image_congr fun x _ => (g.T_apply x).symm
    rw [← g.lab_eq_act, ← g.T_apply, hpt, ← g.dilatedBalls_lab, ← g.dilatedBalls_lab,
      ← g.patchVA_move] at hcov
    set J₀ : Vec d → Vec d := actVec g.O g.z J with hJ₀def
    have hJ₀ (y : Vec d) : J₀ (g.T y) = matVecMul g.O (J y) := g.actVec_T _ _
    have hin₀ := g.sweepInput_move hJ₀ hin
    rw [← g.dilatedBalls_lab, ← g.dilatedBalls_lab, ← g.patchVA_move] at hin₀
    have hspec' := (X.sweep G'.standing n).1 _ _ G'.pairs (g.T D.rootCenter)
      (1.65 * D.rootRadius) SweepDomain.outward (patchVA p n (g.lab '' H) tr (g.hole D))
    have hJe : J₀ =ᵐ[volume] J' := g.ae_eq_of_T (by
      filter_upwards [hJ] with y hy
      rw [hJ₀, hy])
    have hdet := (hspec'.2.2.1 _ _ G'.pairs rfl rfl J₀ J' hin₀ (ae_restrict_of_ae hJe)).2
    have hTheta := hdet.symm.trans hcov
    have hball : eBall (g.T D.rootCenter) (1.65 * D.rootRadius) =
        g.T '' eBall D.rootCenter (1.65 * D.rootRadius) := (g.image_eBall _ _).symm
    rw [hball] at hTheta
    have hTheta' := (g.ae_restrict_iff _ _).mp hTheta
    rw [ae_restrict_iff' (eBall_isOpen _ _).measurableSet] at hTheta'
    refine g.ae_eq_of_T ?_
    filter_upwards [hP, hTheta'] with y hy hth
    rw [g.patch_P, hy]
    have hb : (g.hole D).rootCenter = g.T D.rootCenter := rfl
    have hr : (g.hole D).rootRadius = D.rootRadius := rfl
    rw [hb, hr]
    by_cases hmem : y ∈ eBall D.rootCenter (1.65 * D.rootRadius)
    · rw [indicator_of_mem hmem, indicator_of_mem (g.mem_eBall_T.mpr hmem)]
      have e := hth hmem
      rw [g.actMat_T] at e
      exact e.symm
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (fun h => hmem (g.mem_eBall_T.mp h)), g.conj_zero]
  · refine g.ae_eq_of_T ?_
    filter_upwards [hE, haall] with y hy hay
    rw [g.patch_E, hy]
    unfold patchE
    rw [g.matVecMul_O_add, g.matVecMul_O_sub, hI0, hI, finsum_mem_image g.hole.injective.injOn,
      finsum_mem_image g.hole.injective.injOn, finsum_mem_congr rfl hay]
    have hmat (w : Vec d) : matTVec (c' (g.T y)) (matVecMul g.O w) =
        matVecMul g.O (matTVec (c y) w) := by
      unfold matTVec
      rw [hc, g.transpose_conj, g.matVecMul_conj]
    congr 1
    · congr 1
      · rw [hdF, hDχ, hmat, g.matVecMul_O_smul]
      · rw [g.matVecMul_O_finsum]
        refine finsum_congr fun E => ?_
        rw [g.matVecMul_O_finsum]
        refine finsum_congr fun _ => ?_
        rw [g.hole_rootCenter, g.holeCutoff_move hn, hdF, g.patchMean_move hn E hdF, hDω, hmat,
          g.matVecMul_O_smul]
    · rw [g.matVecMul_O_finsum]
      refine finsum_congr fun j => ?_
      rw [g.matVecMul_O_finsum]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

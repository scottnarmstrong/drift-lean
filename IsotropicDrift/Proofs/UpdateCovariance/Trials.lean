/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Cutoffs
public import IsotropicDrift.Proofs.UpdateCovariance.Sobolev

/-!
# The trial coefficient, the capped trials and the annular objects under a motion (Section 11)

The coefficient `a_n^Z`, the cap `ϑ_z`, `φ_z`, `𝐪_z`, the annular means `c_{zi}`, `𝒲φ_z`, `ψ_ν`
and the data `v`, `∇v` of the linear corrections commute with the motion pointwise.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

theorem matTVec_conj (A : Mat d) (v : Vec d) :
    matTVec (g.O * A * g.O.transpose) (matVecMul g.O v) = matVecMul g.O (matTVec A v) := by
  unfold matTVec
  rw [g.transpose_conj, g.matVecMul_conj]

theorem vecIndicator_move {U : Set (Vec d)} {F F' : Vec d → Vec d} {x : Vec d}
    (h : x ∈ U → F' (g.T x) = matVecMul g.O (F x)) :
    vecIndicator (g.T '' U) F' (g.T x) = matVecMul g.O (vecIndicator U F x) := by
  unfold vecIndicator
  by_cases hx : x ∈ U
  · rw [ite_eq_left (g.mem_image_T.mpr hx), ite_eq_left hx, h hx]
  · rw [ite_eq_right (fun h' => hx (g.mem_image_T.mp h')), ite_eq_right hx, g.matVecMul_O_zero]

variable {st st' : State d} {ω ω' : Realization d} (hM : g.Moved st st' ω ω')

include hM

theorem coeff_move (x : Vec d) :
    st'.coeff ω' (g.T x) = g.O * st.coeff ω x * g.O.transpose := by
  unfold State.coeff gaugedCoeff
  rw [hM.a, hM.rho, hM.h, g.conj_sub, g.conj_smul]

theorem trialCoeff_move (σ : ℝ) (Pm : Set (Vec d)) (x : Vec d) :
    trialCoeff σ (g.T '' Pm) st' ω' (g.T x) =
      g.O * trialCoeff σ Pm st ω x * g.O.transpose := by
  unfold trialCoeff
  by_cases hx : x ∈ Pm
  · rw [ite_eq_left (g.mem_image_T.mpr hx), ite_eq_left hx, g.conj_smul, g.conj_one]
  · rw [ite_eq_right (fun h => hx (g.mem_image_T.mp h)), ite_eq_right hx, g.coeff_move hM]

omit hM

theorem deltaB_move (p : ConstructionParams d) (hb : ∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y))
    (n : ℕ) (x : Vec d) : deltaB p n ω' (g.T x) = matVecMul g.O (deltaB p n ω x) := by
  unfold deltaB
  rw [hb, hb, g.matVecMul_O_sub]

include hM

variable {p : ConstructionParams d} {n : ℕ} (hn : ∀ β ∈ st.labels, β.generation ≤ n)
  (σ : ℝ) (Pm : Set (Vec d)) (dat : UpdateData d)

include hn

theorem capTheta_move (ν : ℕ) (z : Fin d → ℤ) :
    capTheta p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) =
      capTheta p dat n σ Pm st ω ν z := by
  have h1 (r : ℝ) :
      eLpNorm ((g.data dat).phi ν (g.lat z)) ⊤
        (volume.restrict (eBall (latticePoint (g.lat z)) r)) =
      eLpNorm (dat.phi ν z) ⊤ (volume.restrict (eBall (latticePoint z) r)) := by
    rw [g.latticePoint_lat, ← g.image_eBall, g.eLpNorm_image]
    simp only [g.data_phi]
  have h2 (r : ℝ) :
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint (g.lat z)) r)
        (vecIndicator (Vext p st'.labels) (fun x =>
          (g.data dat).f ν x +
            matTVec (trialCoeff σ (g.T '' Pm) st' ω' x) ((g.data dat).dphi ν (g.lat z) x))) =
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) r)
        (vecIndicator (Vext p st.labels) (fun x =>
          dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))) := by
    rw [g.latticePoint_lat, ← g.image_eBall]
    unfold vecAvgLpNorm
    rw [g.avgLpNorm_image]
    refine congrArg _ (funext fun y => ?_)
    rw [hM.labels, g.Vext_lab p hn, g.vecIndicator_move (F := fun x =>
      dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x)) (fun _ => by
        rw [g.data_f, g.data_dphi, g.trialCoeff_move hM, g.matTVec_conj, g.matVecMul_O_add]),
      g.norm_O]
  have h3 (r : ℝ) :
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint (g.lat z)) r) ((g.data dat).f ν) =
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) r) (dat.f ν) := by
    rw [g.latticePoint_lat, ← g.image_eBall]
    exact g.vecAvgLpNorm_image _ _ _
  unfold capTheta
  simp only [h1, h2, h3]

theorem trialPhi_move (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    trialPhi p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
      trialPhi p dat n σ Pm st ω ν z x := by
  unfold trialPhi
  rw [g.capTheta_move hM hn, g.data_phi]

theorem trialDPhi_move (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    trialDPhi p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
      matVecMul g.O (trialDPhi p dat n σ Pm st ω ν z x) := by
  unfold trialDPhi
  rw [g.capTheta_move hM hn, g.data_dphi, g.matVecMul_O_smul]

theorem trialQ_move (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    trialQ p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
      matVecMul g.O (trialQ p dat n σ Pm st ω ν z x) := by
  unfold trialQ
  rw [g.capTheta_move hM hn, g.data_f, g.data_dphi, g.trialCoeff_move hM, g.matTVec_conj,
    ← g.matVecMul_O_add, g.matVecMul_O_smul]

theorem meanPhiAnn_move (ν : ℕ) (z : Fin d → ℤ) (i : Label d) :
    meanPhiAnn p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.lab i) =
      meanPhiAnn p dat n σ Pm st ω ν z i := by
  unfold meanPhiAnn
  have hset : clearA (g.lab i).center (g.lab i).radius ∩ Vext p st'.labels =
      g.T '' (clearA i.center i.radius ∩ Vext p st.labels) := by
    rw [image_inter g.T.injective, hM.labels, g.Vext_lab p hn]
    unfold clearA
    rw [g.image_eAnnulus]
    rfl
  rw [hset, g.setAverage_image]
  simp only [g.trialPhi_move hM hn]

theorem wPhi_move (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    wPhi p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x) =
      wPhi p dat n σ Pm st ω ν z x := by
  unfold wPhi
  rw [g.piAnn_move hM.labels hn, g.trialPhi_move hM hn, g.annIndex_move hM.labels hn,
    finsum_mem_image g.lab.injective.injOn]
  refine congrArg _ (finsum_mem_congr rfl fun i _ => ?_)
  rw [g.lamAnn_move hM.labels hn, g.meanPhiAnn_move hM hn]

theorem psiNu_move (ν : ℕ) (x : Vec d) :
    psiNu p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.T x) = psiNu p dat n σ Pm st ω ν x := by
  unfold psiNu
  rw [← finsum_comp_equiv g.lat]
  refine finsum_congr fun z => ?_
  rw [g.etaPart_move hM.labels, g.wPhi_move hM hn]

theorem vLin_move (ν : ℕ) (D : Hole d) (x : Vec d) :
    vLin p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D) (g.T x) =
      vLin p dat n σ Pm st ω ν D x := by
  unfold vLin
  rw [← finsum_comp_equiv g.lat]
  refine finsum_congr fun z => ?_
  rw [g.hole_rootCenter, g.etaPart_move hM.labels, g.annInHole_move hM.labels hn,
    finsum_mem_image g.lab.injective.injOn]
  refine congrArg _ (finsum_mem_congr rfl fun i _ => ?_)
  rw [g.lamAnn_move hM.labels hn, g.trialPhi_move hM hn, g.meanPhiAnn_move hM hn]

theorem dvLin_move (ν : ℕ) (D : Hole d) (x : Vec d) :
    dvLin p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.hole D) (g.T x) =
      matVecMul g.O (dvLin p dat n σ Pm st ω ν D x) := by
  unfold dvLin
  rw [g.matVecMul_O_finsum, ← finsum_comp_equiv g.lat]
  refine finsum_congr fun z => ?_
  rw [g.matVecMul_O_smul, g.hole_rootCenter, g.etaPart_move hM.labels,
    g.annInHole_move hM.labels hn, finsum_mem_image g.lab.injective.injOn,
    g.matVecMul_O_finsum]
  refine congrArg _ (finsum_congr fun i => ?_)
  rw [g.matVecMul_O_finsum]
  refine finsum_congr fun _ => ?_
  rw [g.trialPhi_move hM hn, g.meanPhiAnn_move hM hn, g.data_dlam, g.lamAnn_move hM.labels hn,
    g.trialDPhi_move hM hn, g.matVecMul_O_add, g.matVecMul_O_smul, g.matVecMul_O_smul]

/-- The datum `∇λ_i · 𝐪_z` of the lift is moved pointwise. -/
theorem liftDatum_move (ν : ℕ) (z : Fin d → ℤ) (i : Label d) (x : Vec d) :
    vecDot ((g.data dat).dlam (g.lab i) (g.T x))
        (trialQ p (g.data dat) n σ (g.T '' Pm) st' ω' ν (g.lat z) (g.T x)) =
      vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x) := by
  rw [g.data_dlam, g.trialQ_move hM hn, g.dot_O]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

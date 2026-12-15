/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Motion
public import IsotropicDrift.Construction.UpdateObjects

/-!
# The moved witnesses of `d.update` (Section 11)

If a stage state and a realization are moved by `x ↦ O x + z`, the witnesses of one run of
`d.update` move with them: scalars by composition, vectors by `O F(Oᵗ(· - z))`, matrices by
conjugation, the families indexed by sites, components and holes by the action on the index.
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-- The stage state `st'` and the realization `ω'` are the state `st` and the realization `ω`
moved by `g`: the values of the coefficient, the drifts and the fields, and the labels. -/
structure Moved (st st' : State d) (ω ω' : Realization d) : Prop where
  a : ∀ y, ω'.a (g.T y) = g.O * ω.a y * g.O.transpose
  b : ∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y)
  labels : st'.labels = g.lab '' st.labels
  rho : ∀ y, st'.fields.rho (g.T y) = st.fields.rho y
  h : ∀ y, st'.fields.h (g.T y) = g.O * st.fields.h y * g.O.transpose

/-- The moved output of a compact correction. -/
noncomputable def patch (out : PatchOut d) : PatchOut d :=
  ⟨actScalar g.O g.z out.w, actMat g.O g.z out.P, actVec g.O g.z out.E⟩

/-- The moved witnesses of one run of `d.update`. -/
noncomputable def data (dat : UpdateData d) : UpdateData d where
  f ν := actVec g.O g.z (dat.f ν)
  phi ν w := actScalar g.O g.z (dat.phi ν (g.lat.symm w))
  dphi ν w := actVec g.O g.z (dat.dphi ν (g.lat.symm w))
  dlam i := actVec g.O g.z (dat.dlam (g.lab.symm i))
  deta ν w := actVec g.O g.z (dat.deta ν (g.lat.symm w))
  divJ ν := actScalar g.O g.z (dat.divJ ν)
  lin ν D := g.patch (dat.lin ν (g.hole.symm D))
  rhoSeq k := actScalar g.O g.z (dat.rhoSeq k)
  hSeq k := actMat g.O g.z (dat.hSeq k)
  nl k D := g.patch (dat.nl k (g.hole.symm D))

variable (dat : UpdateData d)

theorem data_f (ν : ℕ) (x : Vec d) : (g.data dat).f ν (g.T x) = matVecMul g.O (dat.f ν x) :=
  g.actVec_T _ _

theorem data_phi (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    (g.data dat).phi ν (g.lat z) (g.T x) = dat.phi ν z x := by
  change actScalar g.O g.z (dat.phi ν (g.lat.symm (g.lat z))) (g.T x) = _
  rw [g.lat.symm_apply_apply, g.actScalar_T]

theorem data_dphi (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    (g.data dat).dphi ν (g.lat z) (g.T x) = matVecMul g.O (dat.dphi ν z x) := by
  change actVec g.O g.z (dat.dphi ν (g.lat.symm (g.lat z))) (g.T x) = _
  rw [g.lat.symm_apply_apply, g.actVec_T]

theorem data_dlam (i : Label d) (x : Vec d) :
    (g.data dat).dlam (g.lab i) (g.T x) = matVecMul g.O (dat.dlam i x) := by
  change actVec g.O g.z (dat.dlam (g.lab.symm (g.lab i))) (g.T x) = _
  rw [g.lab.symm_apply_apply, g.actVec_T]

theorem data_deta (ν : ℕ) (z : Fin d → ℤ) (x : Vec d) :
    (g.data dat).deta ν (g.lat z) (g.T x) = matVecMul g.O (dat.deta ν z x) := by
  change actVec g.O g.z (dat.deta ν (g.lat.symm (g.lat z))) (g.T x) = _
  rw [g.lat.symm_apply_apply, g.actVec_T]

theorem data_divJ (ν : ℕ) (x : Vec d) : (g.data dat).divJ ν (g.T x) = dat.divJ ν x :=
  g.actScalar_T _ _

theorem data_lin (ν : ℕ) (D : Hole d) : (g.data dat).lin ν (g.hole D) = g.patch (dat.lin ν D) := by
  change g.patch (dat.lin ν (g.hole.symm (g.hole D))) = _
  rw [g.hole.symm_apply_apply]

theorem data_nl (k : ℕ) (D : Hole d) : (g.data dat).nl k (g.hole D) = g.patch (dat.nl k D) := by
  change g.patch (dat.nl k (g.hole.symm (g.hole D))) = _
  rw [g.hole.symm_apply_apply]

theorem data_rhoSeq (k : ℕ) (x : Vec d) : (g.data dat).rhoSeq k (g.T x) = dat.rhoSeq k x :=
  g.actScalar_T _ _

theorem data_hSeq (k : ℕ) (x : Vec d) :
    (g.data dat).hSeq k (g.T x) = g.O * dat.hSeq k x * g.O.transpose :=
  g.actMat_T _ _

theorem patch_w (out : PatchOut d) (x : Vec d) : (g.patch out).w (g.T x) = out.w x :=
  g.actScalar_T _ _

theorem patch_P (out : PatchOut d) (x : Vec d) :
    (g.patch out).P (g.T x) = g.O * out.P x * g.O.transpose :=
  g.actMat_T _ _

theorem patch_E (out : PatchOut d) (x : Vec d) :
    (g.patch out).E (g.T x) = matVecMul g.O (out.E x) :=
  g.actVec_T _ _

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Foundations.PatchA.Geometry
import IsotropicDrift.Proofs.UpdateExistsNl.ZeroDatum
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The linear block of `IsUpdateData` read at the flattened realization

The library bounds and the library regularity of the linear pair (`e.upd.linbd`, Section 11) are
stated for data satisfying all of `IsUpdateData`, the nonlinear block included, while the
construction of the nonlinear block needs them for a datum which so far satisfies only the linear
block. The linear block reads the realization only through `a` and `b_{m_n}`. Replacing
`b_{m_{n+1}}` by `b_{m_n}` (the *flattened* realization) makes `Δb_n = 0`; there the nonlinear
block is satisfied by `u = 1` and the corrections of the zero datum, so the whole of
`IsUpdateData` holds for a datum with the same linear fields.

* `nlxFlat`: the flattened realization;
* `nlx_flat_isUpdateData`: the linear block at `ω` gives `IsUpdateData` at `nlxFlat p n ω`;
* `nlx_flat_*`: the linear objects at the two realizations agree.
-/

@[expose] public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations.PatchA

variable {d : ℕ} {p : ConstructionParams d} {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- The realization with `b_{m_{n+1}}` replaced by `b_{m_n}`. -/
noncomputable def nlxFlat (p : ConstructionParams d) (n : ℕ) (ω : Realization d) : Realization d :=
  ⟨ω.a, fun m => if m = p.S.m (n + 1) then ω.b (p.S.m n) else ω.b m⟩

theorem nlxFlat_b_self : (nlxFlat p n ω).b (p.S.m n) = ω.b (p.S.m n) := by
  show (if _ then ω.b (p.S.m n) else ω.b (p.S.m n)) = _
  split_ifs <;> rfl

theorem nlxFlat_deltaB : deltaB p n (nlxFlat p n ω) = fun _ => 0 := by
  funext x
  have h : (nlxFlat p n ω).b (p.S.m (n + 1)) = ω.b (p.S.m n) := by
    show (if _ then ω.b (p.S.m n) else _) = _
    rw [ite_eq_left rfl]
  unfold deltaB
  rw [h, nlxFlat_b_self, sub_self]

theorem nlxFlat_mem {Λ : ℝ} (hω : InRealizationSpace Λ ω) :
    InRealizationSpace Λ (nlxFlat p n ω) := by
  refine ⟨hω.1, hω.2.1, fun m K hK i => ?_⟩
  show MemLp (fun x => (if m = p.S.m (n + 1) then ω.b (p.S.m n) else ω.b m) x i) _ _
  split_ifs
  · exact hω.2.2 _ K hK i
  · exact hω.2.2 _ K hK i

theorem nlx_flat_residual :
    st.residual (nlxFlat p n ω) (p.S.m n) = st.residual ω (p.S.m n) := by
  unfold State.residual
  rw [nlxFlat_b_self]
  rfl

theorem nlx_flat_selectedHoles :
    selectedHoles p n Pm st (nlxFlat p n ω) = selectedHoles p n Pm st ω := by
  unfold selectedHoles IsSelectedHole
  rw [nlx_flat_residual]

theorem nlx_flat_chiLin :
    chiLin p dat n σ Pm st (nlxFlat p n ω) = chiLin p dat n σ Pm st ω := by
  funext x
  unfold chiLin
  rw [nlx_flat_selectedHoles]
  rfl

theorem nlx_flat_rhoLin :
    rhoLin p dat n σ Pm st (nlxFlat p n ω) = rhoLin p dat n σ Pm st ω := by
  funext x
  unfold rhoLin
  rw [nlx_flat_chiLin]

theorem nlx_flat_hLin :
    hLin p kit dat n σ Pm st (nlxFlat p n ω) = hLin p kit dat n σ Pm st ω := by
  funext x
  unfold hLin
  rw [nlx_flat_chiLin, nlx_flat_selectedHoles]
  rfl

/-- **The linear block at `ω` gives `IsUpdateData` at the flattened realization**, for a datum with
the same linear fields (and for any geometry of the holes at the second triple). -/
theorem nlx_flat_isUpdateData {κ : KitConstants d}
    (hG : ∀ D ∈ holes p st.labels, PatchGeom κ p n st.labels 2 D)
    (h1 : dat.f 0 =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (st.residual ω (p.S.m n)))
    (h2 : ∀ ν ≤ nSub d, ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (dat.f ν))
    (h3 : ∀ i ∈ oldRoots p st, VecMemLp ⊤ Set.univ (dat.dlam i) ∧
      HasWeakGradientOn Set.univ (lamAnn p st i) (dat.dlam i))
    (h4 : ∀ ν < (nSub d), ∀ z : Fin d → ℤ, VecMemLp ⊤ Set.univ (dat.deta ν z) ∧
      HasWeakGradientOn Set.univ (etaPart st (substepScale p n (ν + 1)) z) (dat.deta ν z))
    (h5 : ∀ ν < (nSub d),
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose)
          (dat.f ν) (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ B → VecMemLp (2 * d : ℕ) K (dat.dphi ν z)) ∧
      IsWeakDivergence (jNu p kit dat n σ Pm st ω ν) (dat.divJ ν) ∧
      (∀ K : Set (Vec d), IsCompact K →
        VecMemLp (2 * d : ℕ) K (jNu p kit dat n σ Pm st ω ν) ∧
        MemLp (dat.divJ ν) (2 * d : ℕ) (volume.restrict K)) ∧
      (∀ D ∈ selectedHoles p n Pm st ω, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
        (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
        (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) (dat.lin ν D)) ∧
      (dat.f (ν + 1) =ᵐ[volume] vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
        (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (ν + 1)) z x *
            capTheta p dat n σ Pm st ω ν z) • dat.f ν x + gNu p kit dat n σ Pm st ω ν x +
          ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat.lin ν D).E x)))
    (hball : ∀ D ∈ holes p st.labels,
      volume (eBall D.rootCenter (1.8 * D.rootRadius)) ≠ ⊤) :
    ∃ (R : ℕ → Vec d → ℝ) (H : ℕ → Vec d → Mat d) (N : ℕ → Hole d → PatchOut d),
      IsUpdateData p kit { dat with rhoSeq := R, hSeq := H, nl := N } n σ Pm st
        (nlxFlat p n ω) := by
  classical
  -- the zero datum at the flattened realization
  have hzero : ∀ (r : Vec d → ℝ) (x : Vec d),
      (fun x => (fun _ : Vec d => (1 : ℝ)) x • (r x • deltaB p n (nlxFlat p n ω) x)) x = 0 := by
    intro r x
    simp only [nlxFlat_deltaB, smul_zero]
  -- the corrections of one generation
  have hout : ∀ (c : Vec d → Mat d) (r : Vec d → ℝ), ∀ D ∈ holes p st.labels,
      ∃ out : PatchOut d, IsPatchOut p kit n st.labels 2 D c
        (fun x => (fun _ : Vec d => (1 : ℝ)) x • (r x • deltaB p n (nlxFlat p n ω) x))
        (fun _ => 0) (fun _ => 0) (fun _ => 0) out := by
    intro c r D hD
    exact nlx_exists_patchOut_zero (hG D hD) c (hzero r) (hball D hD)
  let zeroOut : PatchOut d := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  let pick : (Vec d → Mat d) → (Vec d → ℝ) → Hole d → PatchOut d := fun c r D =>
    if h : D ∈ holes p st.labels then (hout c r D h).choose else zeroOut
  have hpick : ∀ (c : Vec d → Mat d) (r : Vec d → ℝ), ∀ D ∈ holes p st.labels,
      IsPatchOut p kit n st.labels 2 D c
        (fun x => (fun _ : Vec d => (1 : ℝ)) x • (r x • deltaB p n (nlxFlat p n ω) x))
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (pick c r D) := by
    intro c r D hD
    simp only [pick, dite_eq_left hD]
    exact (hout c r D hD).choose_spec
  let PG : ℕ → Set (Hole d) := fun g =>
    {D | IsPassingHole p n Pm st (nlxFlat p n ω) D ∧ holeGen p st.labels D = n - g}
  let next : ℕ → (Vec d → ℝ) × (Vec d → Mat d) → (Vec d → ℝ) × (Vec d → Mat d) := fun g q =>
    let N := pick (gaugedCoeff ω.a q.1 q.2) q.1
    (fun x => (∏ᶠ D ∈ PG g, (1 + (N D).w x)) * q.1 x,
      fun x => (∏ᶠ D ∈ PG g, (1 + (N D).w x)) • q.2 x + ∑ᶠ D ∈ PG g, (N D).P x)
  let q : ℕ → (Vec d → ℝ) × (Vec d → Mat d) := fun g =>
    Nat.rec (rhoLin p dat n σ Pm st ω, hLin p kit dat n σ Pm st ω) next g
  have hq : ∀ g, q (g + 1) = next g (q g) := fun _ => rfl
  refine ⟨fun g => (q g).1, fun g => (q g).2,
    fun g => pick (gaugedCoeff ω.a (q g).1 (q g).2) (q g).1, ?_⟩
  refine ⟨?_, h2, h3, h4, ?_, ?_, ?_, fun g _ => ⟨?_, ?_, ?_⟩⟩
  · rw [nlx_flat_residual]
    exact h1
  · intro ν hν
    obtain ⟨a, b, c, e, f⟩ := h5 ν hν
    refine ⟨a, b, c, ?_, ?_⟩
    · rw [nlx_flat_selectedHoles]
      exact e
    · rw [nlx_flat_selectedHoles]
      exact f
  · rw [nlx_flat_rhoLin]
    rfl
  · rw [nlx_flat_hLin]
    rfl
  · intro D hD
    have hDh : D ∈ holes p st.labels := hD.1.1.1
    refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
    · have hv : ∀ x, vecIndicator D.carrier
          (fun x => (fun _ : Vec d => (1 : ℝ)) x • ((q g).1 x • deltaB p n (nlxFlat p n ω) x))
          x = 0 := by
        intro x
        unfold vecIndicator
        split_ifs
        · exact hzero _ x
        · rfl
      exact nlx_isDirichletSolution_const (hball D hDh) _ hv 1
    · exact hpick (gaugedCoeff ω.a (q g).1 (q g).2) (q g).1 D hDh
  · rfl
  · rfl

end IsotropicDrift.Construction

end

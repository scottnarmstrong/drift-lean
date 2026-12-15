/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Agree
import IsotropicDrift.Proofs.UpdateExists.Trial
import IsotropicDrift.Proofs.UpdateCutoffs.CurrentWeakDivergence
import IsotropicDrift.Proofs.UpdateLifts.FNext
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.UpdateLinear.Main
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# One substep of `d.update` exists (Section 11)

Given `f_N ∈ L^{2d}_loc` (vanishing a.e. on `𝒫_n^- ∪ ⋃𝒟_n`) and the cutoffs, there are the trials
`φ*_z` (Dirichlet problems on `B_{6 s_{N+1}}(z)`, continuous values), the weak divergence of `𝐉_N`,
the linear corrections `(w, P, 𝓔)_{N,D}` on the selected holes (`l.patch`(a)) and the residual
`f_{N+1} ∈ L^{2d}_loc`. The data are modified in the slice `N` only.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The statement of one substep of `d.update` (Section 11), at the constants `K`, `α` and the
scales `T`: given the cutoffs, `f_N ∈ L^{2d}_loc` vanishing on `𝒫_n^- ∪ ⋃𝒟_n`, the trials,
`∇·𝐉_N`, the linear corrections on the selected holes and `f_{N+1}` exist, changing the data in the
slice `N` only. -/
def UpdateStepSpec (κ : KitConstants d) (K : DimensionalConstants d) (α : ℝ)
    (T : ScaleParameters K α) : Prop :=
  ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (dat : UpdateData d) (N : ℕ),
    let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
    KitSpec κ p kit → IsAdmissibleHierarchy T n st.labels →
    InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
    |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
    st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
    (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
    (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ) →
    (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
    LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
    (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
      z ∉ closure D.carrier) →
    (∀ D ∈ selectedHoles p n Pm st ω, ∀ (F : Vec d → Vec d) (v : Vec d → ℝ)
      (Dv ξ : Vec d → Vec d), PatchData D (st.coeff ω) F v Dv ξ →
      ∃ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out ∧
        VecMemLp (2 * d : ℕ) univ out.E ∧
        ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.E x = 0) →
    (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
      HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
    (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta N z) ∧
      HasWeakGradientOn univ (etaPart st (substepScale p n (N + 1)) z) (dat.deta N z)) →
    (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f N)) →
    (∀ᵐ x ∂volume, x ∈ Pm ∪ holeUnion p st → dat.f N x = 0) →
    ∃ dat' : UpdateData d, OffSlice dat dat' N ∧ SubstepClause p kit dat' n σ Pm st ω N ∧
      (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat'.f (N + 1))) ∧
      (∀ x, x ∈ Pm ∪ holeUnion p st → dat'.f (N + 1) x = 0) 

/-- **One substep of `d.update` exists** (Section 11). -/
theorem update_step_exists (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
    ForHierarchyScales d fun K α T => 4 * K.cEff ≤ c₂ → UpdateStepSpec κ K α T := by
  classical
  obtain ⟨c₂, h0, H2⟩ := update_trial_exists hd
  refine ⟨c₂, h0, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
    (ForHierarchyScales.and H2 (ForHierarchyScales.and (jNu_memLp_and_weakDiv hd κ)
    (ForHierarchyScales.and (patchData_linear hd κ) (fNext_memLp hd)))))
  intro K α T ⟨hstand, htrial, hJ, hPD, hF⟩ hcE
  unfold UpdateStepSpec
  intro E η Λ kit n σ Pm st ω dat N
  dsimp only
  intro hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 hlin hdlam hdeta hfN hf0N
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  -- the trials
  have htr := htrial hcE E η Λ n σ Pm st ω hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3
    (dat.f N) hfN N
  choose φ dφ hsol hloc hcont using htr
  obtain ⟨dat₁, h1f, h1phi, h1dphi, h1dlam, h1deta, h1divJ, h1lin, h1off⟩ :
      ∃ dat₁ : UpdateData d, dat₁.f = dat.f ∧ dat₁.phi N = φ ∧ dat₁.dphi N = dφ ∧
        dat₁.dlam = dat.dlam ∧ dat₁.deta = dat.deta ∧ dat₁.divJ = dat.divJ ∧
        dat₁.lin = dat.lin ∧ (∀ ν, ν ≠ N → dat₁.phi ν = dat.phi ν ∧ dat₁.dphi ν = dat.dphi ν) :=
    ⟨{ dat with phi := Function.update dat.phi N φ, dphi := Function.update dat.dphi N dφ },
      rfl, by simp, by simp, rfl, rfl, rfl, rfl, fun ν hν => by simp [hν]⟩
  -- the weak divergence of `𝐉_N`
  have hdeta1 : ∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat₁.deta N z) ∧
      HasWeakGradientOn univ (etaPart st (substepScale p n (N + 1)) z) (dat₁.deta N z) := by
    rw [h1deta]; exact hdeta
  have hdlam1 : ∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat₁.dlam i) ∧
      HasWeakGradientOn univ (lamAnn p st i) (dat₁.dlam i) := by
    rw [h1dlam]; exact hdlam
  have hf1 : ∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat₁.f N) := by
    rw [h1f]; exact hfN
  have htrial1 : ∀ z : Fin d → ℤ,
      IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (N + 1)))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat₁.f N)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat₁.phi N z) (dat₁.dphi N z) ∧
      ∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ eBall (latticePoint z) (6 * substepScale p n (N + 1)) →
        VecMemLp (2 * d : ℕ) Kc (dat₁.dphi N z) := by
    intro z
    rw [h1f, h1phi, h1dphi]
    exact ⟨hsol z, hloc z⟩
  obtain ⟨hmeas, hbdd⟩ := trialCoeff_measurable_locBdd (p := p) hω hΛ1 hσpos hPm hrep hρ hskew
  obtain ⟨hJloc, divJ, hdivLp, hdivW, -⟩ := hJ E η Λ kit dat₁ n σ Pm st ω N hκ.1
    (hstand E η Λ) hH hdlam1 hdeta1 hf1 hmeas hbdd htrial1
  obtain ⟨dat₂, e2f, e2phi, e2dphi, e2dlam, e2deta, h2divJ, h2divJoff, h2lin⟩ :
      ∃ dat₂ : UpdateData d, dat₂.f = dat₁.f ∧ dat₂.phi = dat₁.phi ∧ dat₂.dphi = dat₁.dphi ∧
        dat₂.dlam = dat₁.dlam ∧ dat₂.deta = dat₁.deta ∧ dat₂.divJ N = divJ ∧
        (∀ ν, ν ≠ N → dat₂.divJ ν = dat₁.divJ ν) ∧ dat₂.lin = dat₁.lin :=
    ⟨{ dat₁ with divJ := Function.update dat₁.divJ N divJ }, rfl, rfl, rfl, rfl, rfl,
      by simp, fun ν hν => by simp [hν], rfl⟩
  have hta12 : TrialAgree dat₁ dat₂ N :=
    ⟨by rw [e2f], by rw [e2phi], by rw [e2dphi], by rw [e2dlam], by rw [e2deta]⟩
  have hj2 : jNu p kit dat₂ n σ Pm st ω N = jNu p kit dat₁ n σ Pm st ω N := hta12.jNu.symm
  have hdiv2 : IsWeakDivergence (jNu p kit dat₂ n σ Pm st ω N) (dat₂.divJ N) := by
    rw [hj2, h2divJ]; exact hdivW
  have hJloc2 : ∀ Kc : Set (Vec d), IsCompact Kc →
      VecMemLp (2 * d : ℕ) Kc (jNu p kit dat₂ n σ Pm st ω N) ∧
        MemLp (dat₂.divJ N) (2 * d : ℕ) (volume.restrict Kc) := by
    intro Kc hKc
    rw [hj2, h2divJ]
    exact ⟨hJloc Kc hKc, hdivLp Kc hKc⟩
  have hf2 : dat₂.f N = dat.f N := by rw [← hta12.f, h1f]
  have hdlam2 : dat₂.dlam = dat.dlam := by rw [← hta12.dlam, h1dlam]
  have hdeta2 : dat₂.deta N = dat.deta N := by rw [← hta12.deta, h1deta]
  have hphi2 : dat₂.phi N = φ := by rw [← hta12.phi, h1phi]
  have hdphi2 : dat₂.dphi N = dφ := by rw [← hta12.dphi, h1dphi]
  have hq2 : ∀ z : Fin d → ℤ, VecMemLp (2 * d : ℕ)
      (eBall (latticePoint z) (4 * substepScale p n (N + 1))) (trialQ p dat₂ n σ Pm st ω N z) := by
    intro z
    refine trialQ_vecMemLp_ball (p := p) hω hΛ1 hσpos hPm hrep hρ hskew dat₂ n N z ?_ ?_
    · rw [hf2]; exact hfN
    · rw [hdphi2]; exact hloc z
  have hpd : ∀ D ∈ selectedHoles p n Pm st ω, PatchData D (st.coeff ω)
      (gNu p kit dat₂ n σ Pm st ω N) (vLin p dat₂ n σ Pm st ω N D)
      (dvLin p dat₂ n σ Pm st ω N D) (xiLin p kit dat₂ n σ Pm st ω N D) := by
    intro D hD
    refine hPD E η Λ kit dat₂ n σ Pm st ω N D hκ (hstand E η Λ) hH hΛ1 hω hrep hD ?_ ?_ ?_ ?_ ?_
      hq2 hdiv2 hJloc2
    · rw [hf2]; exact hf0N
    · rw [hdlam2]; exact hdlam
    · rw [hdeta2]; exact hdeta
    · intro z
      rw [hf2, hphi2, hdphi2]
      exact ⟨hsol z, hloc z⟩
    · intro z
      rw [hphi2]
      exact hcont z
  -- the linear corrections
  have hexists : ∀ D : Hole d, ∃ out : PatchOut d, D ∈ selectedHoles p n Pm st ω →
      (IsPatchOut p kit n st.labels 0 D (st.coeff ω) (gNu p kit dat₂ n σ Pm st ω N)
        (vLin p dat₂ n σ Pm st ω N D) (dvLin p dat₂ n σ Pm st ω N D)
        (xiLin p kit dat₂ n σ Pm st ω N D) out ∧ VecMemLp (2 * d : ℕ) univ out.E ∧
        ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → out.E x = 0) := by
    intro D
    by_cases hD : D ∈ selectedHoles p n Pm st ω
    · obtain ⟨out, h⟩ := hlin D hD _ _ _ _ (hpd D hD)
      exact ⟨out, fun _ => h⟩
    · exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, fun h => absurd h hD⟩
  choose linOut hlinOut using hexists
  obtain ⟨dat₃, e3f, e3phi, e3dphi, e3dlam, e3deta, h3divJ, h3lin, h3linoff⟩ :
      ∃ dat₃ : UpdateData d, dat₃.f = dat₂.f ∧ dat₃.phi = dat₂.phi ∧ dat₃.dphi = dat₂.dphi ∧
        dat₃.dlam = dat₂.dlam ∧ dat₃.deta = dat₂.deta ∧ dat₃.divJ = dat₂.divJ ∧
        dat₃.lin N = linOut ∧ (∀ ν, ν ≠ N → dat₃.lin ν = dat₂.lin ν) :=
    ⟨{ dat₂ with lin := Function.update dat₂.lin N linOut }, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp, fun ν hν => by simp [hν]⟩
  have hta23 : TrialAgree dat₂ dat₃ N :=
    ⟨by rw [e3f], by rw [e3phi], by rw [e3dphi], by rw [e3dlam], by rw [e3deta]⟩
  have hta13 : TrialAgree dat₁ dat₃ N := ⟨hta12.f.trans hta23.f, hta12.phi.trans hta23.phi,
    hta12.dphi.trans hta23.dphi, hta12.dlam.trans hta23.dlam, hta12.deta.trans hta23.deta⟩
  have hg3 : gNu p kit dat₃ n σ Pm st ω N = gNu p kit dat₂ n σ Pm st ω N :=
    (hta23.gNu (congrFun h3divJ N).symm).symm
  have hj3 : jNu p kit dat₃ n σ Pm st ω N = jNu p kit dat₂ n σ Pm st ω N := hta23.jNu.symm
  have hv3 : vLin p dat₃ n σ Pm st ω N = vLin p dat₂ n σ Pm st ω N := hta23.vLin.symm
  have hdv3 : dvLin p dat₃ n σ Pm st ω N = dvLin p dat₂ n σ Pm st ω N := hta23.dvLin.symm
  have hxi3 : xiLin p kit dat₃ n σ Pm st ω N = xiLin p kit dat₂ n σ Pm st ω N := hta23.xiLin.symm
  have hcap3 : ∀ z, capTheta p dat₃ n σ Pm st ω N z = capTheta p dat₂ n σ Pm st ω N z :=
    fun z => hta23.capTheta z |>.symm
  have hf3 : dat₃.f N = dat.f N := by rw [← hta23.f, hf2]
  have hphi3 : dat₃.phi N = φ := by rw [← hta23.phi, hphi2]
  have hdphi3 : dat₃.dphi N = dφ := by rw [← hta23.dphi, hdphi2]
  have hdivN3 : dat₃.divJ N = divJ := by rw [h3divJ, h2divJ]
  -- the residual `f_{N+1}`
  let fnext : Vec d → Vec d := vecIndicator (Pm ∪ holeUnion p st)ᶜ (fun x =>
      (1 - ∑ᶠ z : Fin d → ℤ, etaPart st (substepScale p n (N + 1)) z x *
          capTheta p dat₃ n σ Pm st ω N z) • dat₃.f N x + gNu p kit dat₃ n σ Pm st ω N x +
        ∑ᶠ D ∈ selectedHoles p n Pm st ω, (dat₃.lin N D).E x)
  have hΦ : MollifierSpec kit.mollifier := by
    rw [hκ.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  have hsol3 : ∀ z : Fin d → ℤ,
      IsDirichletSolution (eBall (latticePoint z) (6 * substepScale p n (N + 1)))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat₃.f N)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat₃.phi N z) (dat₃.dphi N z) := by
    intro z
    rw [hf3, hphi3, hdphi3]
    exact (hsol z)
  have hdiv3 : IsWeakDivergence (jNu p kit dat₃ n σ Pm st ω N) (dat₃.divJ N) := by
    rw [hj3, hdivN3, ← h2divJ]; exact hdiv2
  have hJloc3 : ∀ Kc : Set (Vec d), IsCompact Kc →
      VecMemLp (2 * d : ℕ) Kc (jNu p kit dat₃ n σ Pm st ω N) ∧
        MemLp (dat₃.divJ N) (2 * d : ℕ) (volume.restrict Kc) := by
    intro Kc hKc
    rw [hj3, h3divJ]
    exact hJloc2 Kc hKc
  have hlinE : ∀ D ∈ selectedHoles p n Pm st ω, VecMemLp (2 * d : ℕ) univ (dat₃.lin N D).E ∧
      ∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat₃.lin N D).E x = 0 := by
    intro D hD
    rw [h3lin]
    exact (hlinOut D hD).2
  have hfnextLp := hF E η Λ kit dat₃ n σ Pm st ω N hΦ hH hΛ1 hω hσ hPm hrep hρ hskew
    (by rw [← hta23.deta, ← hta12.deta, h1deta]; exact hdeta) hsol3 hdiv3 hJloc3
    (by rw [hf3]; exact hfN) hlinE
  obtain ⟨dat₄, h4f, h4fN, h4fo, h4phi, h4dphi, h4divJ, h4lin, h4dlam, h4deta⟩ : ∃ dat₄ : UpdateData d, dat₄.f (N + 1) = fnext ∧
      dat₄.f N = dat₃.f N ∧ (∀ ν, ν ≠ N + 1 → dat₄.f ν = dat₃.f ν) ∧ dat₄.phi = dat₃.phi ∧
        dat₄.dphi = dat₃.dphi ∧ dat₄.divJ = dat₃.divJ ∧ dat₄.lin = dat₃.lin ∧
        dat₄.dlam = dat₃.dlam ∧ dat₄.deta = dat₃.deta :=
    ⟨{ dat₃ with f := Function.update dat₃.f (N + 1) fnext }, by simp, by simp,
      fun ν hν => by simp [hν], rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hta34 : TrialAgree dat₃ dat₄ N :=
    ⟨h4fN.symm, by rw [h4phi], by rw [h4dphi], by rw [h4dlam], by rw [h4deta]⟩
  have hsa34 : SliceAgree dat₃ dat₄ N :=
    { toTrialAgree := hta34, divJ := by rw [h4divJ], lin := by rw [h4lin] }
  have hhead3 : SubstepHead p kit dat₃ n σ Pm st ω N := by
    refine ⟨fun z => ?_, hdiv3, hJloc3, fun D hD => ?_⟩
    · exact ⟨hsol3 z, by rw [hdphi3]; exact hloc z⟩
    · rw [hg3, hv3, hdv3, hxi3, h3lin]
      exact (hlinOut D hD).1
  refine ⟨dat₄, ?_, ⟨hsa34.substepHead.mp hhead3, ?_⟩, ?_, ?_⟩
  · refine ⟨fun ν hν => ?_, fun ν hν => ?_, fun ν hν => ?_, fun ν hν => ?_, fun ν hν => ?_, ?_, ?_⟩
    · rw [h4fo ν hν, e3f, e2f, h1f]
    · rw [h4phi, e3phi, e2phi, (h1off ν hν).1]
    · rw [h4dphi, e3dphi, e2dphi, (h1off ν hν).2]
    · rw [h4divJ, h3divJ, h2divJoff ν hν, h1divJ]
    · rw [h4lin, h3linoff ν hν, h2lin, h1lin]
    · rw [h4dlam, e3dlam, e2dlam, h1dlam]
    · rw [h4deta, e3deta, e2deta, h1deta]
  · unfold SubstepNext
    rw [h4f, h4fN, hta34.gNu (congrFun h4divJ N).symm |>.symm, h4lin]
    have hcap4 : ∀ z, capTheta (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) dat₄ n σ Pm st ω N z =
        capTheta (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) dat₃ n σ Pm st ω N z :=
      fun z => (hta34.capTheta z).symm
    simp only [hcap4]
    exact Filter.EventuallyEq.rfl
  · intro Kc hKc
    rw [h4f]
    exact hfnextLp Kc hKc
  · intro x hx
    rw [h4f]
    have : x ∉ (Pm ∪ holeUnion p st)ᶜ := fun h => h hx
    show vecIndicator _ _ x = 0
    unfold vecIndicator
    rw [ite_eq_right this]

end IsotropicDrift.Construction

end

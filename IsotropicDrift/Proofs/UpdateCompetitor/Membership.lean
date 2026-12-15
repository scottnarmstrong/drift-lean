/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Annular
public import IsotropicDrift.Proofs.UpdateCompetitor.Indices
public import IsotropicDrift.Proofs.UpdateCompetitor.Tools
public import PDEFoundation.Sobolev.Ch4.H10
public import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.Sobolev.Ch4.Compact
import IsotropicDrift.Proofs.UpdateCompetitor.Cutoff
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# `Ψ⁰ ∈ H¹₀(U)` (Section 11) and its weak gradient

For `U = B_{6S}(z₀)` and a `K`-Lipschitz `g = Ψ̄` vanishing off `U`, `Φ = η_∂ g`:

* `𝒲Φ = Φ - Σ_i λ_i (Φ - c_i)`, a Lipschitz function supported in `B̄_{6S-2H}(z₀)`;
* each `π_W t_W` with `W ∈ 𝒮'` lies in `H¹₀(2W) ⊆ H¹₀(U)` when `u_W ∈ H¹(2W)`;
* `∇Ψ⁰ = Π∇Φ - Σ_i (Φ - c_i)∇λ_i + Σ_W [π_W ∇t_W + t_W ∇π_W]` with
  `∇t_W = ∇u_W - p_W + Σ_i [λ_i p_W + (p_W · (y - x̄_i)) ∇λ_i]`.

Here `i` runs over the finitely many root balls whose `1.62`-ball meets `U`.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

/-! ### The `𝒲`-term -/

section Competitor

variable {p : ConstructionParams d} {st : State d} {H S : ℝ} {z0 : Vec d}

/-- `𝒲Φ` is Lipschitz and supported in `B̄_{6S-2H}(z₀)`, and
`𝒲Φ = Φ - Σ_i (λ_i Φ - λ_i c_i)`. -/
theorem cmpW_facts (G : CmpRootGeometry p st H) (hH : 0 < H) {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st (eBall z0 (6 * S)))
    {Φ : Vec d → ℝ} (hΦ : CmpBLip univ Φ)
    (hΦ0 : ∀ y, 6 * S - 3 * H < vecEuclideanNorm (y - z0) → Φ y = 0) :
    (cmpW p st Φ = fun y => Φ y - ∑ i ∈ I, (lamAnn p st i y * Φ y -
        lamAnn p st i y * cmpAnnMean p st i Φ)) ∧
      CmpBLip univ (cmpW p st Φ) ∧
      ∀ y, 6 * S - 2 * H < vecEuclideanNorm (y - z0) → cmpW p st Φ y = 0 := by
  -- the weights `λ_i c_i` vanish far out
  have hfar : ∀ i ∈ oldRoots p st, ∀ y, 6 * S - 2 * H < vecEuclideanNorm (y - z0) →
      lamAnn p st i y * cmpAnnMean p st i Φ = 0 := by
    intro i hi y hy
    by_contra hne
    obtain ⟨hlam, hc⟩ := mul_ne_zero_iff.mp hne
    have hx : ∃ x ∈ clearA i.center i.radius ∩ Vext p st.labels, Φ x ≠ 0 := by
      by_contra h
      push Not at h
      refine hc ?_
      unfold cmpAnnMean
      rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero h, smul_zero]
    obtain ⟨x, hx, hΦx⟩ := hx
    have h1 : vecEuclideanNorm (x - z0) ≤ 6 * S - 3 * H :=
      not_lt.mp fun h => hΦx (hΦ0 x h)
    have h2 : vecEuclideanNorm (x - i.center) < 1.60 * i.radius := hx.1.2
    have h3 := G.mem_ball_of_lam_ne hi hlam
    have h4 := vecEuclideanNorm_add_le (y - i.center) (i.center - x)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm i.center x] at h4
    have h5 := vecEuclideanNorm_add_le (y - x) (x - z0)
    rw [sub_add_sub_cancel] at h5
    have hr := G.radius i hi
    linarith only [hy, h1, h2, h3, h4, h5, hr.1, hr.2, hH]
  have hformula : cmpW p st Φ = fun y => Φ y - ∑ i ∈ I, (lamAnn p st i y * Φ y -
        lamAnn p st i y * cmpAnnMean p st i Φ) := by
    funext y
    unfold cmpW
    by_cases hy : y ∈ eBall z0 (6 * S)
    · rw [cmp_piAnn_eq G hI hy, cmp_finsum_lam_eq G hI hy, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      ring
    · have hy' : 6 * S ≤ vecEuclideanNorm (y - z0) := not_lt.mp hy
      have hfy : 6 * S - 2 * H < vecEuclideanNorm (y - z0) := by linarith only [hy', hH]
      have hΦy : Φ y = 0 := hΦ0 y (by linarith only [hy', hH])
      have h1 : ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * cmpAnnMean p st i Φ = 0 :=
        finsum_mem_of_eqOn_zero fun i hi => hfar i hi y hfy
      have h2 : ∑ i ∈ I, (lamAnn p st i y * Φ y -
          lamAnn p st i y * cmpAnnMean p st i Φ) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hΦy, mul_zero, hfar i ((hI i).mp hi).1 y hfy, sub_zero]
      rw [h1, h2, hΦy, mul_zero, add_zero, sub_zero]
  refine ⟨hformula, ?_, fun y hy => ?_⟩
  · rw [hformula]
    refine hΦ.sub (CmpBLip.sum _ fun i hi => ?_)
    have hi' := ((hI i).mp hi).1
    have hr := (G.radius i hi').1
    have hlam : CmpBLip univ (lamAnn p st i) := by
      refine cmpBLip_of_eucLip (G.lam_lip hi') (div_nonneg (by norm_num) hr.le) (M := 1)
        (fun x => ?_) univ
      have h := cmp_lamAnn_mem_Icc p st i x
      rw [abs_of_nonneg h.1]
      exact h.2
    exact (hlam.mul hΦ).sub (hlam.mul (CmpBLip.const _ _))
  · have hΦy : Φ y = 0 := hΦ0 y (by linarith only [hy, hH])
    rw [hformula]
    dsimp only
    rw [hΦy, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i hi => by
      rw [mul_zero, hfar i ((hI i).mp hi).1 y hy, sub_zero]

/-- The gradient of `𝒲Φ` at almost every point of `U`:
`∇(𝒲Φ) = Π∇Φ - Σ_i (Φ - c_i)∇λ_i`. -/
theorem cmpW_gradient (G : CmpRootGeometry p st H) {U : Set (Vec d)} {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U) {Φ : Vec d → ℝ}
    (hformula : cmpW p st Φ = fun y => Φ y - ∑ i ∈ I, (lamAnn p st i y * Φ y -
      lamAnn p st i y * cmpAnnMean p st i Φ))
    {y : Vec d} (hy : y ∈ U) (hΦ : DifferentiableAt ℝ Φ y)
    (hlam : ∀ i ∈ I, DifferentiableAt ℝ (lamAnn p st i) y) :
    classicalGradient (cmpW p st Φ) y = piAnn p st y • classicalGradient Φ y -
      ∑ i ∈ I, (Φ y - cmpAnnMean p st i Φ) • classicalGradient (lamAnn p st i) y := by
  have hterm : ∀ i ∈ I, DifferentiableAt ℝ (fun x => lamAnn p st i x * Φ x -
      lamAnn p st i x * cmpAnnMean p st i Φ) y := fun i hi =>
    ((hlam i hi).mul hΦ).sub ((hlam i hi).mul_const _)
  have hval : ∀ i ∈ I, classicalGradient (fun x => lamAnn p st i x * Φ x -
        lamAnn p st i x * cmpAnnMean p st i Φ) y =
      lamAnn p st i y • classicalGradient Φ y +
        (Φ y - cmpAnnMean p st i Φ) • classicalGradient (lamAnn p st i) y := by
    intro i hi
    have h0 : classicalGradient (fun _ : Vec d => cmpAnnMean p st i Φ) y = 0 := by
      funext j
      change fderiv ℝ (fun _ : Vec d => cmpAnnMean p st i Φ) y (basisVec j) = 0
      rw [fderiv_fun_const]
      rfl
    have h1 : DifferentiableAt ℝ (fun x => lamAnn p st i x * Φ x) y := (hlam i hi).mul hΦ
    have h2 : DifferentiableAt ℝ
        (fun x => lamAnn p st i x * cmpAnnMean p st i Φ) y := (hlam i hi).mul_const _
    rw [cmp_cgrad_sub h1 h2, cmp_cgrad_mul (hlam i hi) hΦ,
      cmp_cgrad_mul (g := fun _ => cmpAnnMean p st i Φ) (hlam i hi)
        (differentiableAt_const _), h0]
    module
  have h3 : DifferentiableAt ℝ (fun x => ∑ i ∈ I, (lamAnn p st i x * Φ x -
      lamAnn p st i x * cmpAnnMean p st i Φ)) y := DifferentiableAt.fun_sum hterm
  rw [hformula, cmp_cgrad_sub hΦ h3, cmp_cgrad_sum I hterm, Finset.sum_congr rfl hval,
    Finset.sum_add_distrib, ← Finset.sum_smul, cmp_piAnn_eq G hI hy]
  module

/-! ### The cell terms -/

/-- `Σ_{i ∈ I} λ_i q · (y - x̄_i)`, which is `B_q` on `U`. -/
private theorem cmp_sum_lam_dot_bLip (G : CmpRootGeometry p st H) {I : Finset (Label d)}
    (hI : ∀ i ∈ I, i ∈ oldRoots p st) {s : Set (Vec d)} (hs : Bornology.IsBounded s)
    (q : Vec d) :
    CmpBLip s fun y => ∑ i ∈ I, lamAnn p st i y * vecDot q (y - cmpAnnBar p st i) := by
  refine CmpBLip.sum _ fun i hi => ?_
  have hi' := hI i hi
  have hr := (G.radius i hi').1
  refine (cmpBLip_of_eucLip (G.lam_lip hi') (div_nonneg (by norm_num) hr.le) (M := 1)
    (fun x => ?_) s).mul (cmpBLip_dot hs q _)
  have h := cmp_lamAnn_mem_Icc p st i x
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The piece `π_W t_W` as an element of `H¹(U)` which vanishes off `supp π_W`, with its
gradient. -/
theorem exists_cmp_cell_piece (G : CmpRootGeometry p st H) {U : Set (Vec d)} (hU : IsOpen U)
    {I : Finset (Label d)} (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st U)
    {Q : Set (Vec d)} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (hQU : Q ⊆ U)
    {w : Vec d → ℝ} {L M : ℝ} (hw : EucLip L w) (hL : 0 ≤ L) (hM : ∀ x, |w x| ≤ M)
    (hwc : HasCompactSupport w) (hwQ : tsupport w ⊆ Q) (u : H1Function Q) (q : Vec d) :
    ∃ h : H1Function U, (∀ y, h.toFun y = w y * cmpT p st u.toFun q y) ∧
      ∀ᵐ y ∂volume.restrict U, h.grad y =
        w y • (Q.indicator u.grad y - q + ∑ i ∈ I, (lamAnn p st i y • q +
          vecDot q (y - cmpAnnBar p st i) • classicalGradient (lamAnn p st i) y)) +
        cmpT p st u.toFun q y • classicalGradient w y := by
  have hIr : ∀ i ∈ I, i ∈ oldRoots p st := fun i hi => ((hI i).mp hi).1
  have hlin : CmpBLip Q fun y => vecDot q (y - 0) := cmpBLip_dot hQb q 0
  have hB := cmp_sum_lam_dot_bLip G hIr hQb q
  let t : H1Function Q := u - cmpH1 hQ hQb hlin + cmpH1 hQ hQb hB
  have htf (y : Vec d) : t.toFun y = u.toFun y - vecDot q (y - 0) +
      ∑ i ∈ I, lamAnn p st i y * vecDot q (y - cmpAnnBar p st i) := by
    change (u - cmpH1 hQ hQb hlin + cmpH1 hQ hQb hB).toFun y = _
    simp only [H1Function.add_toFun, H1Function.sub_toFun, cmpH1_toFun]
  have htg (y : Vec d) : t.grad y = u.grad y - classicalGradient (fun x => vecDot q (x - 0)) y +
      classicalGradient (fun x => ∑ i ∈ I,
        lamAnn p st i x * vecDot q (x - cmpAnnBar p st i)) y := by
    change (u - cmpH1 hQ hQb hlin + cmpH1 hQ hQb hB).grad y = _
    simp only [H1Function.add_grad, H1Function.sub_grad, cmpH1_grad]
  have htT : ∀ y ∈ Q, t.toFun y = cmpT p st u.toFun q y := by
    intro y hy
    rw [htf, sub_zero, cmpT, cmpBp, cmp_finsum_lam_eq G hI (hQU hy)]
  let h10 := mulLipH10 hQ t hw hL hM hwc hwQ
  let e := h10.zeroExtend hU hQ hQU
  have hef (y : Vec d) : e.toH1Function.toFun y =
      Q.indicator (fun x => w x * t.toFun x) y := rfl
  have heg (y : Vec d) : e.toH1Function.grad y =
      Q.indicator (fun x => w x • t.grad x + t.toFun x • classicalGradient w x) y := rfl
  have hw0 : ∀ y ∉ Q, w y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hwQ h)
  have hw0' : ∀ y ∉ Q, classicalGradient w y = 0 := by
    intro y hy
    funext j
    change fderiv ℝ w y (basisVec j) = 0
    rw [fderiv_of_notMem_tsupport ℝ fun h => hy (hwQ h), zero_apply]
  refine ⟨e.toH1Function, fun y => ?_, ?_⟩
  · rw [hef]
    by_cases hy : y ∈ Q
    · rw [indicator_of_mem hy, htT y hy]
    · rw [indicator_of_notMem hy, hw0 y hy, zero_mul]
  · have hdiff : ∀ᵐ y ∂volume, ∀ i ∈ I, DifferentiableAt ℝ (lamAnn p st i) y :=
      (eventually_all_finset I).mpr fun i hi =>
        (G.lam_lip (hIr i hi)).ae_differentiableAt
          (div_nonneg (by norm_num) (G.radius i (hIr i hi)).1.le)
    filter_upwards [ae_restrict_of_ae hdiff] with y hdy
    rw [heg]
    by_cases hy : y ∈ Q
    · rw [indicator_of_mem hy, indicator_of_mem hy, htT y hy, htg, cmp_cgrad_dot]
      have hterm : ∀ i ∈ I, DifferentiableAt ℝ
          (fun x => lamAnn p st i x * vecDot q (x - cmpAnnBar p st i)) y := fun i hi =>
        (hdy i hi).mul (cmp_differentiableAt_dot _ _ _)
      rw [cmp_cgrad_sum I hterm]
      congr 3
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [cmp_cgrad_mul (hdy i hi) (cmp_differentiableAt_dot _ _ _), cmp_cgrad_dot]
    · rw [indicator_of_notMem hy, hw0 y hy, hw0' y hy, zero_smul, smul_zero, add_zero]

/-- **`Ψ⁰ ∈ H¹₀(U)`** (Section 11), with its weak gradient. -/
theorem exists_competitor_h10 (G : CmpRootGeometry p st H)
    {π : Vec d → ℝ} (hπ : PartitionSpec π) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d))
    (hHdef : H = p.rShifted (n + 1)) (hSdef : S = substepScale p n (ν + 1))
    (hH : 0 < H) {I : Finset (Label d)}
    (hI : ∀ i, i ∈ I ↔ i ∈ cmpRootsIn p st (eBall (latticePoint z0) (6 * S)))
    {J : Finset (Fin d → ℤ)} (hJ : ∀ k, k ∈ J ↔ k ∈ cmpCells p n ν z z0 Pm)
    {g : Vec d → ℝ} (F : Vec d → Vec d)
    (hΦ : CmpBLip univ fun x => cmpEta H S (latticePoint z0) x * g x)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d)
    (hu : ∀ k ∈ cmpCells p n ν z z0 Pm,
      MemLp (u k) 2 (volume.restrict (cube (cellCenter p n z k) (2 * H))) ∧
      VecMemLp 2 (cube (cellCenter p n z k) (2 * H)) (Du k) ∧
      HasWeakGradientOn (cube (cellCenter p n z k) (2 * H)) (u k) (Du k)) :
    ∃ Ψ0 : H10Function (eBall (latticePoint z0) (6 * S)),
      Ψ0.toH1Function.toFun = competitorPsi p st π n ν z z0 Pm g F u ∧
      ∀ᵐ y ∂volume.restrict (eBall (latticePoint z0) (6 * S)),
        Ψ0.toH1Function.grad y =
          classicalGradient (cmpW p st fun x => cmpEta H S (latticePoint z0) x * g x) y +
          ∑ k ∈ J,
            (cmpCellWeight π H (cellCenter p n z k) y •
              (Du k y - cmpSlope H F (cellCenter p n z k) +
                ∑ i ∈ I, (lamAnn p st i y • cmpSlope H F (cellCenter p n z k) +
                  vecDot (cmpSlope H F (cellCenter p n z k)) (y - cmpAnnBar p st i) •
                    classicalGradient (lamAnn p st i) y)) +
              cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y •
                classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y) := by
  set U := eBall (latticePoint z0) (6 * S) with hUdef
  set Φ : Vec d → ℝ := fun x => cmpEta H S (latticePoint z0) x * g x with hΦdef
  have hUo : IsOpen U := Foundations.ConstitutiveCore.isOpen_eBall _ _
  have hUb : Bornology.IsBounded U := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (latticePoint z0) (6 * S))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans (le_of_lt hy)
  have hΦ0 : ∀ y, 6 * S - 3 * H < vecEuclideanNorm (y - latticePoint z0) → Φ y = 0 := by
    intro y hy
    simp only [hΦdef, cmpEta_eq_zero hH hy.le, zero_mul]
  obtain ⟨-, hWB, hW0⟩ := cmpW_facts G hH hI hΦ hΦ0
  obtain ⟨Cπ, hCπ, hπlip⟩ := exists_cmpCellWeight_eucLip hπ
  -- the cell pieces
  have hpiece : ∀ k : Fin d → ℤ, ∃ h : H1Function U, k ∈ J →
      (∀ y, h.toFun y = cmpCellWeight π H (cellCenter p n z k) y *
        cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y) ∧
      ∀ᵐ y ∂volume.restrict U, h.grad y =
        cmpCellWeight π H (cellCenter p n z k) y •
          (Du k y - cmpSlope H F (cellCenter p n z k) +
            ∑ i ∈ I, (lamAnn p st i y • cmpSlope H F (cellCenter p n z k) +
              vecDot (cmpSlope H F (cellCenter p n z k)) (y - cmpAnnBar p st i) •
                classicalGradient (lamAnn p st i) y)) +
        cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y •
          classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y := by
    intro k
    by_cases hk : k ∈ J
    swap
    · exact ⟨0, fun h => absurd h hk⟩
    have hkc := (hJ k).mp hk
    set xW := cellCenter p n z k with hxW
    set Q := cube xW (2 * H) with hQ
    have hQo : IsOpen Q := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hQb : Bornology.IsBounded Q :=
      Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
    have hQU : Q ⊆ U := by
      intro y hy
      have h : cube xW (2 * H) ⊆ eBall (latticePoint z0) (6 * S - 4 * H) := by
        rw [hHdef, hSdef, hxW]
        exact hkc.1
      have h' : vecEuclideanNorm (y - latticePoint z0) < 6 * S - 4 * H := h hy
      change vecEuclideanNorm (y - latticePoint z0) < 6 * S
      linarith only [h', hH]
    obtain ⟨hu1, hu2, hu3⟩ := hu k hkc
    let uk : H1Function Q := ⟨u k, Du k, hu1, hu2, hu3⟩
    obtain ⟨hlip, hbd⟩ := hπlip H hH xW
    have hsupp : tsupport (cmpCellWeight π H xW) ⊆ Q := by
      refine (tsupport_cmpCellWeight_subset hπ hH xW).trans fun y hy => ?_
      exact cmp_mem_cube.mpr fun i =>
        (cmp_mem_cube.mp hy i).trans_le (by linarith only [hH])
    obtain ⟨h, hf, hg⟩ := exists_cmp_cell_piece G hUo hI hQo hQb hQU hlip
      (div_nonneg hCπ hH.le) hbd (hasCompactSupport_cmpCellWeight hπ hH xW) hsupp uk
      (cmpSlope H F xW)
    refine ⟨h, fun _ => ⟨hf, ?_⟩⟩
    filter_upwards [hg] with y hy
    rw [hy]
    by_cases hyQ : y ∈ Q
    · rw [indicator_of_mem hyQ]
    · have h0 : cmpCellWeight π H xW y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hyQ (hsupp h)
      simp only [h0, zero_smul]
      rfl
  choose piece hpiece using hpiece
  let W : H1Function U := cmpH1 hUo hUb (hWB.mono (subset_univ U))
  let total : H1Function U := W + ∑ k ∈ J, piece k
  have htf : total.toFun = competitorPsi p st π n ν z z0 Pm g F u := by
    funext y
    change (W + ∑ k ∈ J, piece k).toFun y = _
    simp only [H1Function.add_toFun, cmp_H1_sum_toFun, W, cmpH1_toFun]
    unfold competitorPsi
    rw [← hHdef, ← hSdef]
    congr 1
    rw [finsum_mem_eq_sum_of_inter_support_eq _
      (t := J) (by
        ext k
        exact ⟨fun h => ⟨(hJ k).mpr h.1, h.2⟩, fun h => ⟨(hJ k).mp h.1, h.2⟩⟩)]
    exact Finset.sum_congr rfl fun k hk => (hpiece k hk).1 y
  -- compact support
  set C : Set (Vec d) := closedEBall (latticePoint z0) (6 * S - 2 * H) ∪
    ⋃ k ∈ J, tsupport (cmpCellWeight π H (cellCenter p n z k)) with hC
  have hCc : IsCompact C := by
    refine IsCompact.union ?_ (J.isCompact_biUnion fun k _ =>
      hasCompactSupport_cmpCellWeight hπ hH _)
    refine (isCompact_closedBall (latticePoint z0) (6 * S - 2 * H)).of_isClosed_subset
      (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_vecEuclideanNorm _).trans hy
  have hCU : C ⊆ U := by
    refine union_subset (fun y hy => ?_) ?_
    · have h' : vecEuclideanNorm (y - latticePoint z0) ≤ 6 * S - 2 * H := hy
      change vecEuclideanNorm (y - latticePoint z0) < 6 * S
      linarith only [h', hH]
    refine iUnion₂_subset fun k hk y hy => ?_
    have h := tsupport_cmpCellWeight_subset hπ hH (cellCenter p n z k) hy
    have h' : y ∈ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) := by
      rw [← hHdef]
      exact cmp_mem_cube.mpr fun i =>
        (cmp_mem_cube.mp h i).trans_le (by linarith only [hH])
    have h2 := ((hJ k).mp hk).1 h'
    rw [← hHdef, ← hSdef] at h2
    have h3 : vecEuclideanNorm (y - latticePoint z0) < 6 * S - 4 * H := h2
    change vecEuclideanNorm (y - latticePoint z0) < 6 * S
    linarith only [h3, hH]
  have hvan : ∀ y ∈ U, y ∉ C → total.toFun y = 0 := by
    intro y _ hy
    change (W + ∑ k ∈ J, piece k).toFun y = 0
    simp only [H1Function.add_toFun, cmp_H1_sum_toFun, W, cmpH1_toFun]
    have h1 : cmpW p st Φ y = 0 := hW0 y (not_le.mp fun h => hy (Or.inl h))
    have h2 : ∑ k ∈ J, (piece k).toFun y = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [(hpiece k hk).1 y, image_eq_zero_of_notMem_tsupport (f := cmpCellWeight π H
        (cellCenter p n z k)) (fun h => hy (Or.inr (mem_iUnion₂.mpr ⟨k, hk, h⟩))), zero_mul]
    rw [h1, h2, add_zero]
  refine ⟨toH10OfCompact hUo total hCU hCc hvan, htf, ?_⟩
  have hall : ∀ᵐ y ∂volume.restrict U, ∀ k ∈ J, (piece k).grad y =
      cmpCellWeight π H (cellCenter p n z k) y •
        (Du k y - cmpSlope H F (cellCenter p n z k) +
          ∑ i ∈ I, (lamAnn p st i y • cmpSlope H F (cellCenter p n z k) +
            vecDot (cmpSlope H F (cellCenter p n z k)) (y - cmpAnnBar p st i) •
              classicalGradient (lamAnn p st i) y)) +
      cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y •
        classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y :=
    (eventually_all_finset J).mpr fun k hk => (hpiece k hk).2
  filter_upwards [hall] with y hy
  change (W + ∑ k ∈ J, piece k).grad y = _
  simp only [H1Function.add_grad, cmp_H1_sum_grad, W, cmpH1_grad]
  rw [Finset.sum_congr rfl hy]

end Competitor

end IsotropicDrift.UpdateCompetitor

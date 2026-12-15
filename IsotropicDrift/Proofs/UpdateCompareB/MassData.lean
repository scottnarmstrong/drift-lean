/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateCells.Theorems
public import IsotropicDrift.Proofs.UpdateCompareB.Prefix
public import IsotropicDrift.Proofs.UpdateCompetitor.Cells
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Proofs.GaugeSensClose.FillFixes
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell masses as pairings with the cell gradients (Section 11)

The cell mass `Y_W` of `IsCellMass` is `(Y_W)_j = ∫ π_W ∇u_{W,j} · f_ν` on a cell that passes its test
and `0` otherwise.  `stage3_mass_identity` needs, for the cell gradient `Du` of the slope `p`
(`IsCellSolutionFor`, or `∇(p·y) = p` on a cell inside `𝒫_n^-`), gradients `Duj j` with

* `Du = Σ_j p_j Duj j` a.e. on `2W` (`cmpb_cell_mass_data`: linearity in `p`, `cell_solution_linear`,
  and uniqueness of the solution, `cell_solution_for_exists_unique`);
* `Y_j = ∫ π_W Duj j · f` (`IsCellMass` on the clean cells; `f = 0` on `𝒫_n^-` on the others);
* `π_W Duj j · f` integrable.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The cell weight `π((y - x_W)/H)` vanishes off `2W`, when `supp π ⊆ 1.4 □₀`. -/
theorem cmpb_weight_eq_zero {π : Vec d → ℝ} (hπ : tsupport π ⊆ cube 0 1.4) {xW : Vec d}
    {H : ℝ} (hH : 0 < H) {x : Vec d} (hx : x ∉ cube xW (2 * H)) :
    π (H⁻¹ • (x - xW)) = 0 := by
  by_contra h
  apply hx
  have h1 : H⁻¹ • (x - xW) ∈ tsupport π := subset_tsupport _ h
  have h2 := hπ h1
  intro i _
  have h3 := h2 i (mem_univ i)
  simp only [Pi.zero_apply] at h3
  change x i ∈ Ioo (xW i - 2 * H / 2) (xW i + 2 * H / 2)
  have e : (H⁻¹ • (x - xW)) i = H⁻¹ * (x i - xW i) := by simp
  rw [e] at h3
  obtain ⟨h4, h5⟩ := h3
  have h6 : -(1.4 / 2) < H⁻¹ * (x i - xW i) := by linarith only [h4]
  have h7 : H⁻¹ * (x i - xW i) < 1.4 / 2 := by linarith only [h5]
  have h8 := mul_lt_mul_of_pos_left h6 hH
  have h9 := mul_lt_mul_of_pos_left h7 hH
  rw [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul] at h8 h9
  constructor <;> linarith only [h8, h9, hH]

/-- `hφ0` of `stage3_mass_identity`: the cell weight `π_W` vanishes off `2W`. -/
theorem cmpb_cellWeight_eq_zero {π : Vec d → ℝ} (hπ : PartitionSpec π) {H : ℝ} (hH : 0 < H)
    {xW x : Vec d} (hx : x ∉ cube xW (2 * H)) : UpdateCompetitor.cmpCellWeight π H xW x = 0 :=
  cmpb_weight_eq_zero hπ.2.2.1 hH hx

/-- The weighted pairing of two `L²(S)` fields with a bounded weight vanishing off `S` is
integrable. -/
theorem cmpb_integrable_weight_dot {S : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ x, x ∉ S → φ x = 0)
    {A B : Vec d → Vec d} (hA : VecMemLp 2 S A) (hB : VecMemLp 2 S B) :
    Integrable (fun x => φ x * vecDot (A x) (B x)) := by
  have h1 : Integrable (fun x => vecDot (A x) (B x)) (volume.restrict S) :=
    Construction.integrable_vecDot_of_two hA hB
  have h2 : Integrable (fun x => φ x * vecDot (A x) (B x)) (volume.restrict S) := by
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
    refine h1.bdd_mul (c := M) (hφ.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hM x
  have h3 : (fun x => φ x * vecDot (A x) (B x)).support ⊆ S := by
    intro x hx
    by_contra hxS
    exact hx (by simp [hφ0 x hxS])
  rwa [← integrableOn_iff_integrable_of_support_subset h3]

/-- The cell centre lies in its cube. -/
theorem cmpb_mem_cube_self (x : Vec d) {R : ℝ} (hR : 0 < R) : x ∈ cube x R :=
  fun i _ => ⟨by linarith only [hR], by linarith only [hR]⟩

/-- A vector is the combination of the coordinate vectors with its coordinates. -/
theorem cmpb_sum_smul_basisVec (pp : Vec d) : ∑ j, pp j • (basisVec j : Vec d) = pp := by
  funext i
  simp [basisVec, Pi.single_apply]

/-- **A cell inside `𝒫_n^-`** (Section 11): the mass of the cell is `0`, and it is the pairing
of `π_W` with the coordinate vectors against `f_ν`, which vanishes on `𝒫_n^-`. -/
theorem cmpb_mass_data_masked {p : ConstructionParams d} {kit : Kit d} {n ν : ℕ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} {f : Vec d → Vec d} {xW : Vec d}
    {pp Y : Vec d} {Du : Vec d → Vec d} (hπ : tsupport kit.partition ⊆ cube 0 1.4)
    (hY : IsCellMass p kit n ν Pm st ω f xW Y)
    (hmask : cube xW (2 * p.rShifted (n + 1)) ⊆ Pm)
    (hDu : ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))), Du x = pp)
    (hf0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm → f x = 0) :
    (∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
      Du x = ∑ j, pp j • (basisVec j : Vec d)) ∧
    ∀ j, Y j = ∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) *
      vecDot (basisVec j : Vec d) (f x) := by
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  refine ⟨hDu.mono fun x hx => by rw [hx, cmpb_sum_smul_basisVec], fun j => ?_⟩
  have hY0 : Y = 0 := by
    refine hY.1 fun hc => ?_
    have h := hc.1
    exact (Set.disjoint_left.mp h) (cmpb_mem_cube_self xW (by linarith only [hH]))
      (hmask (cmpb_mem_cube_self xW (by linarith only [hH])))
  rw [hY0]
  symm
  refine (integral_eq_zero_of_ae ?_)
  filter_upwards [hf0] with x hx
  by_cases hxc : x ∈ cube xW (2 * p.rShifted (n + 1))
  · simp [hx (hmask hxc), vecDot]
  · simp [cmpb_weight_eq_zero hπ hH hxc]

/-- **The cell masses and the cell gradients** (Section 11).  For a cell `W` of the update,
either clean, with the gradient `Du` of its solution for the slope `pp` and passing its test, or
inside `𝒫_n^-`, with `Du = pp`, there are gradients `Duj j` such that `Du = Σ_j pp_j Duj j` a.e. on
`2W`, `(Y_W)_j = ∫ π_W Duj j · f_ν` and the integrand is integrable.  The test of the clean cell is
the second clause of `IsCellMass` (its first is `2W ∩ 𝒫_n^- = ∅`); `f_ν = 0` on `𝒫_n^-`. -/
theorem cmpb_cell_mass_data (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (Pm : Set (Vec d))
      (f : Vec d → Vec d) (xW pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d) (Y : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      IsCellMass p kit n ν Pm st ω f xW Y →
      VecMemLp 2 (cube xW (2 * p.rShifted (n + 1))) f →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm → f x = 0) →
      ((Disjoint (cube xW (2 * p.rShifted (n + 1))) Pm ∧
          UpdateCells.IsCellSolutionFor p kit n st ω xW pp u Du ∧
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
            ENNReal.ofReal (7 ^ d * substepD p n ν)) ∨
        (cube xW (2 * p.rShifted (n + 1)) ⊆ Pm ∧
          ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))), Du x = pp)) →
      ∃ Duj : Fin d → Vec d → Vec d,
        (∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
          Du x = ∑ j, pp j • Duj j x) ∧
        ∀ j, Y j = ∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) *
            vecDot (Duj j x) (f x) ∧
          Integrable (fun x => kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) *
            vecDot (Duj j x) (f x)) := by
  refine cmpb_forParamsK_mono (cmpb_forParamsK_and (UpdateCells.cell_solution_for_exists_unique hd)
    (UpdateCells.cell_solution_linear hd)) ?_
  rintro κ C p kit hspec ⟨hEU, hLin⟩ n ν st ω Pm f xW pp u Du Y hadm hω hrep hρ hskew hY hf2 hf0 hcase
  have hpart : kit.partition = κ.partition := hspec.2.2.2.2.2.2.2.2
  have hπs := κ.partition_spec
  have hπ : tsupport kit.partition ⊆ cube 0 1.4 := by rw [hpart]; exact hπs.2.2.1
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hUo : IsOpen (cube xW (2 * p.rShifted (n + 1))) := Foundations.PoincareForms.isOpen_cube _ _
  have hUb := (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
    (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  -- the weight
  have hφc : Continuous fun x : Vec d => kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) := by
    rw [hpart]
    exact hπs.1.continuous.comp (by fun_prop)
  have hφ0 : ∀ x, x ∉ cube xW (2 * p.rShifted (n + 1)) →
      kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) = 0 := fun x hx =>
    cmpb_weight_eq_zero hπ hH hx
  have hφk : HasCompactSupport fun x : Vec d => kit.partition ((p.rShifted (n + 1))⁻¹ • (x - xW)) :=
    HasCompactSupport.intro hUb.isCompact_closure fun x hx =>
      hφ0 x fun h => hx (subset_closure h)
  rcases hcase with ⟨hclean, hsol, htest⟩ | ⟨hmask, hDu⟩
  · -- a clean cell
    have hM := hY.2 ⟨hclean, htest⟩
    choose uj Dj hsolj hYj using hM
    have hlin := hLin n st ω xW hadm uj Dj hsolj pp
    have huniq := ((hEU n st ω xW hadm hω hrep hρ hskew pp).2 u Du _ _ hsol hlin).2
    refine ⟨Dj, huniq, fun j => ⟨hYj j, ?_⟩⟩
    obtain ⟨DG, hD⟩ := hsolj j
    exact cmpb_integrable_weight_dot hφc hφk hφ0 hD.2.2.2.2.1 hf2
  · -- a cell inside the mask
    obtain ⟨hlin, hYj⟩ := cmpb_mass_data_masked hπ hY hmask hDu hf0
    refine ⟨fun j _ => basisVec j, hlin, fun j => ⟨hYj j, ?_⟩⟩
    have : IsFiniteMeasure (volume.restrict (cube xW (2 * p.rShifted (n + 1)))) :=
      isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    have hb : VecMemLp 2 (cube xW (2 * p.rShifted (n + 1))) (fun _ : Vec d => (basisVec j : Vec d)) :=
      fun i => memLp_const _
    exact cmpb_integrable_weight_dot hφc hφk hφ0 hb hf2

/-- **The cell masses of the cells of `𝒮'`, in the form of `stage3_mass_identity`** (Section 11).
For a finite set `s` of cells of `𝒮'` with the masses `Y_W` of `IsCellMass`, the cell data
`(u k, Du k)` (the cell solution for the slope `pk k` on the clean cells, `pk k · y` inside `𝒫_n^-`),
`f_ν ∈ L²` on the cells, `f_ν = 0` on `𝒫_n^-` and the cell test on the clean cells, there are the
gradients `Duj k j` of `u_{W,j}` with `Du k = Σ_j pk_j Duj k j` a.e. on `2W`,
`(Y_W)_j = ∫ π_W Duj k j · f_ν` and `π_W Duj k j · f_ν` integrable; `π_W = cmpCellWeight`. -/
theorem cmpb_mass_data_cmpCells (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n ν : ℕ) (st : State d) (ω : Realization d) (Pm : Set (Vec d))
      (f : Vec d → Vec d) (z z0 : Fin d → ℤ) (s : Finset (Fin d → ℤ))
      (pk : (Fin d → ℤ) → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
      (Du : (Fin d → ℤ) → Vec d → Vec d) (Y : (Fin d → ℤ) → Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ k ∈ s, k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm) →
      (∀ k ∈ s, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k)) →
      (∀ k ∈ s, VecMemLp 2 (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) f) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Pm → f x = 0) →
      (∀ k ∈ s,
        (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
          UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) (pk k) (u k) (Du k)) ∧
        (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm →
          u k = vecDot (pk k) ∧ Du k = fun _ => pk k)) →
      (∀ k ∈ s, Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
          ENNReal.ofReal (7 ^ d * substepD p n ν)) →
      ∃ Duj : (Fin d → ℤ) → Fin d → Vec d → Vec d,
        (∀ k ∈ s, ∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
          Du k x = ∑ j, pk k j • Duj k j x) ∧
        (∀ k ∈ s, ∀ j, Y k j = ∫ x, UpdateCompetitor.cmpCellWeight kit.partition
            (p.rShifted (n + 1)) (cellCenter p n z k) x * vecDot (Duj k j x) (f x)) ∧
        (∀ k ∈ s, ∀ j, Integrable (fun x => UpdateCompetitor.cmpCellWeight kit.partition
            (p.rShifted (n + 1)) (cellCenter p n z k) x * vecDot (Duj k j x) (f x))) := by
  refine cmpb_forParamsK_mono (cmpb_cell_mass_data hd) ?_
  rintro κ C p kit - hcell n ν st ω Pm f z z0 s pk u Du Y hadm hω hrep hρ hskew hs hY hf2 hf0 hu
    htest
  classical
  have hk : ∀ k : Fin d → ℤ, ∃ Duj : Fin d → Vec d → Vec d, k ∈ s →
      ((∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
        Du k x = ∑ j, pk k j • Duj j x) ∧
      ∀ j, Y k j = ∫ x, kit.partition ((p.rShifted (n + 1))⁻¹ • (x - cellCenter p n z k)) *
            vecDot (Duj j x) (f x) ∧
          Integrable (fun x => kit.partition ((p.rShifted (n + 1))⁻¹ • (x - cellCenter p n z k)) *
            vecDot (Duj j x) (f x))) := by
    intro k
    by_cases hks : k ∈ s
    · have hc := (hs k hks).2
      have hcase : (Disjoint (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))) Pm ∧
          UpdateCells.IsCellSolutionFor p kit n st ω (cellCenter p n z k) (pk k) (u k) (Du k) ∧
          ENNReal.ofReal (substepScale p n ν) *
              vecAvgLpNorm (2 * d : ℕ) (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
            ENNReal.ofReal (7 ^ d * substepD p n ν)) ∨
          (cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆ Pm ∧
            ∀ᵐ x ∂volume.restrict (cube (cellCenter p n z k) (2 * p.rShifted (n + 1))),
              Du k x = pk k) := by
        rcases hc with hc | hc
        · exact Or.inl ⟨hc, (hu k hks).1 hc, htest k hks hc⟩
        · exact Or.inr ⟨hc, ae_of_all _ fun x => by rw [((hu k hks).2 hc).2]⟩
      obtain ⟨Duj, h1, h2⟩ := hcell n ν st ω Pm f (cellCenter p n z k) (pk k) (u k) (Du k) (Y k)
        hadm hω hrep hρ hskew (hY k hks) (hf2 k hks) hf0 hcase
      exact ⟨Duj, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hks⟩
  choose Duj hD using hk
  exact ⟨Duj, fun k hk => (hD k hk).1, fun k hk j => ((hD k hk).2 j).1,
    fun k hk j => ((hD k hk).2 j).2⟩

end IsotropicDrift.UpdateCompareB

end

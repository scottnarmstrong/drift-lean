/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.PatchB.Bridge
import IsotropicDrift.Foundations.PatchB.Linear
import IsotropicDrift.Foundations.PatchCore.Perturbation
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# The Neumann solution of Section 11

If `F ↦ d_F` is a linear solution map with a bound `‖d_F‖_{L^∞(D)} ≤ M ‖F‖_{L^q(D)}`, and
`M ‖𝐯‖ ≤ 1/4`, then `F = Σ 𝖲^k 𝐯` satisfies `F = (1 + d_F) 𝐯` on `D` and `‖F‖ ≤ (4/3) ‖𝐯‖`.
The solution map is given by the abstract relation `IsResponse`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchB

open Construction PDE

variable {d : ℕ} {B D : Set (Vec d)} {A : Vec d → Mat d}

/-- `dF` is the zero-trace solution on `B` with the flux `1_D F` (Section 11). -/
@[expose] def IsResponse (B D : Set (Vec d)) (A : Vec d → Mat d) (F : Vec d → Vec d) (dF : Vec d → ℝ) :
    Prop :=
  ∃ DdF, IsDirichletSolution B A (vecIndicator D F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF

theorem isResponse_comb {F F' : Vec d → Vec d} {u u' : Vec d → ℝ}
    (h : IsResponse B D A F u) (h' : IsResponse B D A F' u') (t : ℝ) :
    IsResponse B D A (fun x => F x + t • F' x) (fun x => u x + t * u' x) := by
  obtain ⟨Du, hu⟩ := h
  obtain ⟨Du', hu'⟩ := h'
  refine ⟨fun x => Du x + t • Du' x, ?_⟩
  have hflux : vecIndicator D (fun x => F x + t • F' x) =
      fun x => vecIndicator D F x + t • vecIndicator D F' x := by
    funext x
    by_cases hx : x ∈ D <;> simp [vecIndicator, hx]
  rw [hflux]
  exact isDirichletSolution_comb hu hu' t

theorem isResponse_congr (hD : MeasurableSet D) {F F' : Vec d → Vec d} {u : Vec d → ℝ}
    (h : IsResponse B D A F u) (hF : F =ᵐ[volume.restrict D] F') : IsResponse B D A F' u := by
  obtain ⟨Du, hu⟩ := h
  refine ⟨Du, isDirichletSolution_congr_flux hu ?_⟩
  apply ae_restrict_of_ae
  filter_upwards [(ae_restrict_iff' hD).mp hF] with x hx
  by_cases hxD : x ∈ D
  · simp [vecIndicator, hxD, hx hxD]
  · simp [vecIndicator, hxD]

section Lp

variable {q : ℝ≥0∞}

private theorem lpRep_add (f g : HilbertVectorLp D q) :
    lpRep (f + g) =ᵐ[volume.restrict D] fun x => lpRep f x + (1 : ℝ) • lpRep g x := by
  filter_upwards [Lp.coeFn_add f g] with x hx
  simp only [lpRep, hx, Pi.add_apply, one_smul]
  rfl

private theorem lpRep_smul (c : ℝ) (f : HilbertVectorLp D q) :
    lpRep (c • f) =ᵐ[volume.restrict D] fun x => c • lpRep f x := by
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [lpRep, hx, Pi.smul_apply]
  rfl

/-- The solution map `F ↦ d_F`, as a linear map on `L^q(D; ℝ^d)` with values in `L^∞(D)`. -/
theorem exists_response_clm [Fact (1 ≤ q)] (hD : MeasurableSet D) {M : ℝ}
    (hM : 0 ≤ M)
    (hex : ∀ F : Vec d → Vec d, VecMemLp q D F → ∃ dF : Vec d → ℝ, IsResponse B D A F dF ∧
      eLpNorm dF ⊤ (volume.restrict D) ≤ ENNReal.ofReal M * vecLpNorm q D F)
    (huniq : ∀ (F : Vec d → Vec d), VecMemLp q D F → ∀ (dF dF' : Vec d → ℝ),
      IsResponse B D A F dF → IsResponse B D A F dF' → dF =ᵐ[volume.restrict D] dF') :
    ∃ (resp : HilbertVectorLp D q →L[ℝ] ScalarLp D ⊤) (sol : HilbertVectorLp D q → Vec d → ℝ),
      ‖resp‖ ≤ M ∧ (∀ f, IsResponse B D A (lpRep f) (sol f)) ∧
      ∀ f, ⇑(resp f) =ᵐ[volume.restrict D] sol f := by
  choose sol hsol hbd using fun f : HilbertVectorLp D q => hex (lpRep f) (vecMemLp_lpRep f)
  have hbd' : ∀ f, eLpNorm (sol f) ⊤ (volume.restrict D) ≤
      ENNReal.ofReal M * eLpNorm f q (volume.restrict D) := fun f => by
    simpa only [vecLpNorm_lpRep] using hbd f
  have hfin : ∀ f : HilbertVectorLp D q, ENNReal.ofReal M * eLpNorm f q (volume.restrict D) ≠ ⊤ :=
    fun f => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).ne
  have hmem : ∀ f, MemLp (sol f) ⊤ (volume.restrict D) := fun f =>
    lt_of_le_of_lt (hbd' f) (hfin f).lt_top
  have hadd : ∀ f g : HilbertVectorLp D q,
      sol (f + g) =ᵐ[volume.restrict D] fun x => sol f x + sol g x := fun f g => by
    have h1 := huniq _ (vecMemLp_lpRep _) _ _ (hsol (f + g)) (isResponse_congr hD
      (isResponse_comb (hsol f) (hsol g) 1) (lpRep_add f g).symm)
    filter_upwards [h1] with x hx
    rw [hx, one_mul]
  have hsmul : ∀ (c : ℝ) (f : HilbertVectorLp D q),
      sol (c • f) =ᵐ[volume.restrict D] fun x => c * sol f x := fun c f => by
    have h0 := isResponse_comb (hsol f) (hsol f) (c - 1)
    have hpt : (fun x => lpRep f x + (c - 1) • lpRep f x) = fun x => c • lpRep f x :=
      funext fun x => by rw [sub_smul, one_smul]; abel
    have h1 := huniq _ (vecMemLp_lpRep _) _ _ (hsol (c • f)) (isResponse_congr hD h0
      ((Filter.EventuallyEq.of_eq hpt).trans (lpRep_smul c f).symm))
    filter_upwards [h1] with x hx
    rw [hx]
    ring
  let resp0 : HilbertVectorLp D q →ₗ[ℝ] ScalarLp D ⊤ :=
    { toFun := fun f => (hmem f).toLp (sol f)
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp (sol f)) ((hmem g).toLp (sol g)), hadd f g]
          with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp (sol f)), hsmul c f] with x h1 h2 h4 h5
        rw [h1]
        simp only [RingHom.id_apply]
        rw [h4, Pi.smul_apply, h2, h5, smul_eq_mul] }
  have hb : ∀ f, ‖resp0 f‖ ≤ M * ‖f‖ := fun f => by
    change ‖(hmem f).toLp (sol f)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    calc (eLpNorm (sol f) ⊤ (volume.restrict D)).toReal
        ≤ (ENNReal.ofReal M * eLpNorm f q (volume.restrict D)).toReal :=
          ENNReal.toReal_mono (hfin f) (hbd' f)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  exact ⟨resp0.mkContinuous M hb, sol, LinearMap.mkContinuous_norm_le _ hM hb, hsol,
    fun f => (hmem f).coeFn_toLp⟩

/-- The fixed point `F = (1 + d_F) 𝐯` with `‖F‖ ≤ (4/3) ‖𝐯‖` of Section 11. -/
theorem exists_neumann_solution [Fact (1 ≤ q)] (hD : MeasurableSet D) {M : ℝ} (hM : 0 ≤ M)
    (hex : ∀ F : Vec d → Vec d, VecMemLp q D F → ∃ dF : Vec d → ℝ, IsResponse B D A F dF ∧
      eLpNorm dF ⊤ (volume.restrict D) ≤ ENNReal.ofReal M * vecLpNorm q D F)
    (huniq : ∀ (F : Vec d → Vec d), VecMemLp q D F → ∀ (dF dF' : Vec d → ℝ),
      IsResponse B D A F dF → IsResponse B D A F dF' → dF =ᵐ[volume.restrict D] dF')
    {vv : Vec d → Vec d} (hvv : VecMemLp q D vv)
    (hsmall : M * (vecLpNorm q D vv).toReal ≤ 1 / 4) :
    ∃ (F : Vec d → Vec d) (dF : Vec d → ℝ), VecMemLp q D F ∧ IsResponse B D A F dF ∧
      (F =ᵐ[volume.restrict D] fun x => (1 + dF x) • vv x) ∧
      vecLpNorm q D F ≤ ENNReal.ofReal (4 / 3) * vecLpNorm q D vv := by
  obtain ⟨resp, sol, hresp, hsol, hrs⟩ := exists_response_clm hD hM hex huniq
  let v := vecToLp hvv
  have hv : ‖v‖ = (vecLpNorm q D vv).toReal := by
    rw [← enorm_vecToLp hvv, toReal_enorm]
  obtain ⟨hfix, hn⟩ := PatchCore.patch_neumann_source resp v
    ((mul_le_mul_of_nonneg_right hresp (norm_nonneg v)).trans (hv ▸ hsmall))
  generalize (∑' k : ℕ, ((PatchCore.patchPerturbation resp v) ^ k) v) = F at hfix hn
  refine ⟨lpRep F, sol F, vecMemLp_lpRep F, hsol F, ?_, ?_⟩
  · filter_upwards [hfix, hrs F, coeFn_vecToLp hvv] with x h1 h2 h3
    change (F x).toVec = _
    rw [h1, h2]
    change ((1 + sol F x) • (vecToLp hvv : Vec d → HilbertVec d) x).toVec = _
    rw [h3]
    rfl
  · rw [vecLpNorm_lpRep, ← Lp.enorm_def, ← enorm_vecToLp hvv, ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hn

end Lp

end IsotropicDrift.Foundations.PatchB

end

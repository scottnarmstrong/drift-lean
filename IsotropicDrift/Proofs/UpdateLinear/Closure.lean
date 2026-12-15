/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch

/-!
# The correction clauses of `l.patch`(a) and their closure under sums (Section 11)

`LinPart S c v Dv ξ` collects the clauses of `PatchData` on `(v, Dv, ξ)`: `v ∈ L^{2d}`, `Dv` its
weak gradient, `Dv, ξ ∈ L^{2d}`, vanishing a.e. off `S`, and `cᵗ Dv + ξ` divergence free. It is
closed under zero, scalar multiples and finite sums, which is how the sums over `z` and `i` in
`vLin`, `dvLin`, `xiLin` are assembled.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The clauses of `PatchData` that concern `(v, Dv, ξ)`, with a prescribed exceptional set `S`. -/
@[expose] def LinPart (S : Set (Vec d)) (c : Vec d → Mat d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d) : Prop :=
  MemLp v (2 * d : ℕ) volume ∧ HasWeakGradientOn univ v Dv ∧ VecMemLp (2 * d : ℕ) univ Dv ∧
    VecMemLp (2 * d : ℕ) univ ξ ∧ (∀ᵐ x ∂volume, x ∉ S → v x = 0 ∧ Dv x = 0 ∧ ξ x = 0) ∧
    IsDivFreeOn univ (fun x => matTVec (c x) (Dv x) + ξ x)

private theorem vecDot_add_left' (a b v : Vec d) : vecDot (a + b) v = vecDot a v + vecDot b v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem vecDot_smul_left' (t : ℝ) (a v : Vec d) : vecDot (t • a) v = t * vecDot a v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem vecDot_zero_left' (v : Vec d) : vecDot (0 : Vec d) v = 0 := by
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- A locally integrable field paired with the gradient of a test function is integrable. -/
theorem integrable_vecDot_fderiv {J : Vec d → Vec d} (hJ : LocallyIntegrable J volume)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => vecDot (J x) (fun i => fderiv ℝ φ x (basisVec i))) volume := by
  have hder : ∀ i, Continuous (fun x => fderiv ℝ φ x (basisVec i)) := fun i =>
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsupp : ∀ i, HasCompactSupport (fun x => fderiv ℝ φ x (basisVec i)) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) rfl
  have hJi : ∀ i, LocallyIntegrable (fun x => J x i) volume := fun i =>
    locallyIntegrableOn_univ.mp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).locallyIntegrableOn_comp
        (hJ.locallyIntegrableOn univ))
  unfold vecDot
  refine integrable_finsetSum _ fun i _ => ?_
  exact (hJi i).integrable_smul_right_of_hasCompactSupport (hder i) (hsupp i)

theorem locallyIntegrable_of_components {g : Vec d → Vec d}
    (h : ∀ i, LocallyIntegrable (fun x => g x i) volume) : LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact integrable_pi_iff.mpr fun i => (h i).integrableOn_isCompact hK

theorem matTVec_add (c : Mat d) (a b : Vec d) : matTVec c (a + b) = matTVec c a + matTVec c b := by
  funext i
  simp only [matTVec, matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem matTVec_smul (c : Mat d) (t : ℝ) (a : Vec d) : matTVec c (t • a) = t • matTVec c a := by
  funext i
  simp only [matTVec, matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matTVec_zero (c : Mat d) : matTVec c (0 : Vec d) = 0 := by
  funext i
  simp only [matTVec, matVecMul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem isDivFreeOn_univ_iff {J : Vec d → Vec d} :
    IsDivFreeOn univ J ↔ LocallyIntegrable J volume ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, vecDot (J x) (fun i => fderiv ℝ φ x (basisVec i)) = 0 := by
  simp only [IsDivFreeOn, locallyIntegrableOn_univ, Measure.restrict_univ, subset_univ,
    forall_const]

theorem IsDivFreeOn.zero_univ : IsDivFreeOn (univ : Set (Vec d)) (fun _ => (0 : Vec d)) := by
  rw [isDivFreeOn_univ_iff]
  exact ⟨locallyIntegrable_const _, fun φ _ _ => by simp only [vecDot_zero_left', integral_zero]⟩

theorem IsDivFreeOn.add_univ {J K : Vec d → Vec d} (hJ : IsDivFreeOn univ J)
    (hK : IsDivFreeOn univ K) : IsDivFreeOn univ (fun x => J x + K x) := by
  rw [isDivFreeOn_univ_iff] at *
  refine ⟨hJ.1.add hK.1, fun φ hφ hc => ?_⟩
  simp only [vecDot_add_left']
  rw [integral_add (integrable_vecDot_fderiv hJ.1 hφ hc) (integrable_vecDot_fderiv hK.1 hφ hc),
    hJ.2 φ hφ hc, hK.2 φ hφ hc, add_zero]

theorem IsDivFreeOn.smul_univ {J : Vec d → Vec d} (t : ℝ) (hJ : IsDivFreeOn univ J) :
    IsDivFreeOn univ (fun x => t • J x) := by
  rw [isDivFreeOn_univ_iff] at *
  refine ⟨hJ.1.smul t, fun φ hφ hc => ?_⟩
  simp only [vecDot_smul_left']
  rw [integral_const_mul, hJ.2 φ hφ hc, mul_zero]

theorem IsDivFreeOn.congr_ae_univ {J K : Vec d → Vec d} (hJ : IsDivFreeOn univ J)
    (h : J =ᵐ[volume] K) : IsDivFreeOn univ K := by
  rw [isDivFreeOn_univ_iff] at *
  refine ⟨hJ.1.congr h, fun φ hφ hc => ?_⟩
  rw [← hJ.2 φ hφ hc]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem HasWeakGradientOn.add_univ {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : HasWeakGradientOn univ u Du) (hv : HasWeakGradientOn univ v Dv)
    (hu1 : LocallyIntegrable u volume) (hv1 : LocallyIntegrable v volume)
    (hDu : ∀ i, LocallyIntegrable (fun x => Du x i) volume)
    (hDv : ∀ i, LocallyIntegrable (fun x => Dv x i) volume) :
    HasWeakGradientOn univ (fun x => u x + v x) (fun x => Du x + Dv x) := by
  intro i φ hφ hc hs
  have hd : Continuous (fun x => fderiv ℝ φ x (basisVec i)) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hds : HasCompactSupport (fun x => fderiv ℝ φ x (basisVec i)) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) rfl
  have h1 := hu i φ hφ hc hs
  have h2 := hv i φ hφ hc hs
  simp only [Measure.restrict_univ] at *
  have i1 := hu1.integrable_smul_right_of_hasCompactSupport hd hds
  have i2 := hv1.integrable_smul_right_of_hasCompactSupport hd hds
  have i3 := (hDu i).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have i4 := (hDv i).integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  simp only [smul_eq_mul] at i1 i2 i3 i4
  simp only [Pi.add_apply, add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, h1, h2]
  ring

theorem HasWeakGradientOn.smul_univ {u : Vec d → ℝ} {Du : Vec d → Vec d} (t : ℝ)
    (hu : HasWeakGradientOn univ u Du) :
    HasWeakGradientOn univ (fun x => t * u x) (fun x => t • Du x) := by
  intro i φ hφ hc hs
  have h1 := hu i φ hφ hc hs
  simp only [Measure.restrict_univ] at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h1, mul_neg]

theorem HasWeakGradientOn.smul_on {U : Set (Vec d)} {u : Vec d → ℝ} {Du : Vec d → Vec d} (t : ℝ)
    (hu : HasWeakGradientOn U u Du) :
    HasWeakGradientOn U (fun x => t * u x) (fun x => t • Du x) := by
  intro i φ hφ hc hs
  have h1 := hu i φ hφ hc hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h1, mul_neg]

theorem HasWeakGradientOn.zero_univ : HasWeakGradientOn (univ : Set (Vec d)) (fun _ => (0 : ℝ))
    (fun _ => 0) := by
  intro i φ hφ hc hs
  simp only [zero_mul, integral_zero, Pi.zero_apply, neg_zero]

theorem HasWeakGradientOn.congr_ae_univ {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    (hu : HasWeakGradientOn univ u Du) (h : u =ᵐ[volume] v) (hD : Du =ᵐ[volume] Dv) :
    HasWeakGradientOn univ v Dv := by
  intro i φ hφ hc hs
  have h1 := hu i φ hφ hc hs
  have e1 : ∫ x in univ, v x * fderiv ℝ φ x (basisVec i) =
      ∫ x in univ, u x * fderiv ℝ φ x (basisVec i) := by
    simp only [Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  have e2 : ∫ x in univ, Du x i * φ x = ∫ x in univ, Dv x i * φ x := by
    simp only [Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [hD] with x hx
    rw [hx]
  rw [e1, h1]
  simp only [e2]

namespace LinPart

variable {S : Set (Vec d)} {c : Vec d → Mat d} {v : Vec d → ℝ} {Dv ξ : Vec d → Vec d}

theorem zero : LinPart S c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero, HasWeakGradientOn.zero_univ, fun _ => MemLp.zero, fun _ => MemLp.zero,
    Eventually.of_forall fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  simpa only [matTVec_zero, add_zero] using (IsDivFreeOn.zero_univ (d := d))

theorem smul (t : ℝ) (h : LinPart S c v Dv ξ) :
    LinPart S c (fun x => t * v x) (fun x => t • Dv x) (fun x => t • ξ x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, HasWeakGradientOn.smul_univ t h2, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using h1.const_mul t
  · simpa only [Pi.smul_apply, smul_eq_mul] using (h3 i).const_mul t
  · simpa only [Pi.smul_apply, smul_eq_mul] using (h4 i).const_mul t
  · filter_upwards [h5] with x hx hxS
    obtain ⟨a, b, e⟩ := hx hxS
    simp only [a, b, e, mul_zero, smul_zero, and_self]
  · have := IsDivFreeOn.smul_univ t h6
    refine this.congr_ae_univ (Eventually.of_forall fun x => ?_)
    simp only [matTVec_smul, smul_add]

theorem add (hd : 0 < d) {v' : Vec d → ℝ} {Dv' ξ' : Vec d → Vec d} {S' : Set (Vec d)}
    (h : LinPart S c v Dv ξ) (h' : LinPart S' c v' Dv' ξ') :
    LinPart (S ∪ S') c (fun x => v x + v' x) (fun x => Dv x + Dv' x) (fun x => ξ x + ξ' x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d from by omega)
  have hl (F : Vec d → Vec d) (hF : VecMemLp (2 * d : ℕ) univ F) (i : Fin d) :
      LocallyIntegrable (fun x => F x i) volume := by
    simpa only [Measure.restrict_univ] using (hF i).locallyIntegrable hp
  refine ⟨h1.add h1', HasWeakGradientOn.add_univ h2 h2' (h1.locallyIntegrable hp)
    (h1'.locallyIntegrable hp) (hl _ h3) (hl _ h3'), fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (h3 i).add (h3' i)
  · exact (h4 i).add (h4' i)
  · filter_upwards [h5, h5'] with x hx hx' hxS
    obtain ⟨a, b, e⟩ := hx (fun h => hxS (Or.inl h))
    obtain ⟨a', b', e'⟩ := hx' (fun h => hxS (Or.inr h))
    simp only [a, b, e, a', b', e', add_zero, and_self]
  · refine (IsDivFreeOn.add_univ h6 h6').congr_ae_univ (Eventually.of_forall fun x => ?_)
    simp only [matTVec_add]
    abel

theorem sum {ι : Type*} (hd : 0 < d) (t : Finset ι) (S : ι → Set (Vec d)) (v : ι → Vec d → ℝ)
    (Dv ξ : ι → Vec d → Vec d) (h : ∀ i ∈ t, LinPart (S i) c (v i) (Dv i) (ξ i)) :
    LinPart (⋃ i ∈ t, S i) c (fun x => ∑ i ∈ t, v i x) (fun x => ∑ i ∈ t, Dv i x)
      (fun x => ∑ i ∈ t, ξ i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using
      (zero (S := (∅ : Set (Vec d))) (c := c))
  | insert i t hi ih =>
    have := (h i (Finset.mem_insert_self i t)).add hd
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.mem_insert, iUnion_iUnion_eq_or_left] using this

theorem mono {S' : Set (Vec d)} (hS : S ⊆ S') (h : LinPart S c v Dv ξ) : LinPart S' c v Dv ξ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, by filter_upwards [h5] with x hx hxS' using hx fun h => hxS' (hS h), h6⟩

end LinPart

end IsotropicDrift.Construction

end

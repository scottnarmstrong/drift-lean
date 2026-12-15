/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalGeometry
public import IsotropicDrift.Foundations.Clearing.RemovalInput
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.Clearing.RemovalBound
import IsotropicDrift.Foundations.Clearing.RemovalExponents
import IsotropicDrift.Foundations.Clearing.RemovalLinearMap
import IsotropicDrift.Foundations.Clearing.RemovalPairing
import PDEFoundation.Measure.BallVolume

/-! # The finite removal step in the proof of clearing -/

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare DeRham

private theorem gradMemLpOn_univ_of_compact_seed {d : ℕ} {S : Set (Vec d)} (hS : IsCompact S)
    {s t : ℝ≥0∞} (hst : s ≤ t) {G : Vec d → Vec d} (hG : GradMemLpOn univ t G)
    (hSupp : Function.support G ⊆ S) : GradMemLpOn univ s G := by
  intro i
  exact (hG i).mono_exponent_of_measure_support_ne_top (s := S)
    (fun x hx => congrFun (Function.notMem_support.mp (fun h => hx (hSupp h))) i)
    (by rw [volumeOn, Measure.restrict_univ]; exact hS.measure_lt_top.ne) hst

private theorem gradMemLpOn_univ_of_difference_bound {d : ℕ} {s t : ℝ≥0∞}
    {G G₀ : Vec d → Vec d} (hG : GradMemLpOn univ s G) (hG₀ : GradMemLpOn univ t G₀)
    (h : eLpNorm (fun x => vecEuclideanNorm (G x - G₀ x)) t volume < ∞) :
    GradMemLpOn univ t G := by
  intro i
  have hA : AEStronglyMeasurable (fun x => G x i - G₀ x i) volume := by
    have h' := (hG i).aestronglyMeasurable.sub (hG₀ i).aestronglyMeasurable
    change AEStronglyMeasurable (fun x => G x i - G₀ x i) (volumeOn univ) at h'
    simpa only [volumeOn, Measure.restrict_univ] using h'
  have hM : MemLp (fun x => G x i - G₀ x i) t volume :=
    memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_mono_ae_real hA
      (ae_of_all _ fun x => abs_apply_le_vecEuclideanNorm (G x - G₀ x) i)) h)
  have hM' : MemLpOn univ t (fun x => G x i - G₀ x i) := hM.restrict _
  have he := hM'.add (hG₀ i)
  change MemLp (fun x => G x i - G₀ x i + G₀ x i) t (volumeOn univ) at he
  simpa only [sub_add_cancel] using he

/-- Section 8 (Step 2 and
`e.pc.removal`). The input is a finite family of retained balls. The
same-generation double disjointness and cross-generation radius ratios
are from Section 8 (`l.hierarchy` and `p.fixed`). The parent
representation, tangencies, and angle bounds are from Section 8
(`p.fixed`(a) and the attached-union property). The volume bounds for
the processed doubles are the consequences of `l.hierarchy`(c) stated
in Section 8. The domain of the linear map consists of the supported
pairs and the initial weak equation of Section 8. The result has the
same weak equation, supported in the final propagated set off the
obstacle, and the ordinary (unnormalized) estimate of Section 8. -/
theorem exists_removal_current {d : ℕ} (hd : 3 ≤ d) :
    ∃ (C : ℝ≥0∞) (gStar : ℝ) (vStar : ℝ≥0∞),
      C < ∞ ∧ 0 < gStar ∧ 0 < vStar ∧ vStar ≤ 1 / 2 ∧
      ∀ (s t q : ℝ) (hex : (s = 2 * d ∧ t = 4 * d ∧ q = 8 * d) ∨
        (s = 3 ∧ t = 12 * d / (4 * d - 3) ∧ q = 6 * d / (2 * d - 3))),
      ∀ {ι : Type} [Fintype ι] (k : ℕ), 9 ≤ k →
      ∀ (S₀ : Set (Vec d)) (hS₀ : IsCompact S₀)
        (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (g : ℝ) (v : ℕ → ℝ≥0∞),
      (∀ i, 0 < ρ i) → (∀ i, 9 ≤ j i) → 0 ≤ g → g ≤ gStar → (∑' l, v l ≤ vStar) →
      let B i := euclideanBall (p i) (2 * ρ i)
      let D i := euclideanClosedBall (p i) (ρ i)
      let P := removalProcessed p ρ j k S₀
      letI : Fintype P := Fintype.ofFinite P
      let U l := ⋃ i : {i : P // j i.val = l}, B i.val.val
      let K := ⋃ i, D i
      let Kold := ⋃ i : {i // k ≤ j i}, D i.val
      let S₉ := removalSupport p ρ j k S₀ (k - 9)
      let M := Finset.univ.sup (fun i : P => ENNReal.ofReal (ρ i.val))
      (∀ i l, i ≠ l → j i = j l → Disjoint (B i) (B l)) →
      (∀ i l, j i < j l → ρ i ≤ g * ρ l) →
      (∀ i : P, ∀ l, l < j i.val → volume (B i.val ∩ U l) ≤ v l * volume (B i.val)) →
      (∀ i : P, ∃ (I : Finset (Fin d)) (c : Fin d → Vec d) (r : Fin d → ℝ),
        (∀ m ∈ I, 0 < r m ∧ ρ i.val ≤ g * r m ∧ vecEuclideanNorm (p i.val - c m) = r m) ∧
        (Pairwise fun m n : I =>
          |vecDot ((r m.val)⁻¹ • (p i.val - c m.val))
            ((r n.val)⁻¹ • (p i.val - c n.val))| ≤ Real.sqrt g) ∧
        B i.val ∩ (⋃ l : {l // j i.val < j l}, D l.val) =
          B i.val ∩ ⋃ m : I, euclideanClosedBall (c m) (r m)) →
      let Data := removalInput (ENNReal.ofReal s) (ENNReal.ofReal t)
        (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (removal_exponent_relations hd hex).1)
        (by
          have h := removal_exponent_relations hd hex
          exact (show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num) ▸
            ENNReal.ofReal_le_ofReal (h.1.trans h.2.1.le))
        S₀ K Kold hS₀
      IsCompact S₉ ∧
      (∀ x ∈ S₉, ∃ y ∈ S₀, vecEuclideanNorm (x - y) ≤
        4 * ∑ l ∈ Finset.range (k - 9), (removalMaxRadius p ρ j k S₀ l : ℝ)) ∧
      ∃ T : Data →ₗ[ℝ] HilbertVectorLp (univ : Set (Vec d)) (ENNReal.ofReal t),
        ∀ a : Data, ∃ G : Vec d → Vec d,
          ⇑(T a) =ᵐ[volume] toHilbertVecField G ∧
          Function.support G ⊆ S₉ \ K ∧ has_divergence G (-a.val.1) ∧
          eLpNorm (fun x => vecEuclideanNorm (G x - a.val.2 x)) (ENNReal.ofReal t) volume ≤
            C * (eLpNorm ((⋃ l, U l).indicator (fun x => vecEuclideanNorm (a.val.2 x)))
              (ENNReal.ofReal t) volume + M ^ (3 / 4 : ℝ) *
              eLpNorm a.val.1 (ENNReal.ofReal s) volume) := by
  classical
  obtain ⟨Kc, γ, hKc, hγ, hSolve⟩ := exists_removal_tuple hd
  have ex₁ : ((2 * (d : ℝ) = 2 * d) ∧ (4 * (d : ℝ) = 4 * d) ∧ (8 * (d : ℝ) = 8 * d)) ∨
      ((2 * (d : ℝ) = 3) ∧ (4 * (d : ℝ) = 12 * d / (4 * d - 3)) ∧
        (8 * (d : ℝ) = 6 * d / (2 * d - 3))) := Or.inl ⟨rfl, rfl, rfl⟩
  have ex₂ : (((3 : ℝ) = 2 * d) ∧ (12 * (d : ℝ) / (4 * d - 3) = 4 * d) ∧
      (6 * (d : ℝ) / (2 * d - 3) = 8 * d)) ∨
      (((3 : ℝ) = 3) ∧ (12 * (d : ℝ) / (4 * d - 3) = 12 * d / (4 * d - 3)) ∧
        (6 * (d : ℝ) / (2 * d - 3) = 6 * d / (2 * d - 3))) := Or.inr ⟨rfl, rfl, rfl⟩
  obtain ⟨hs₁, hst₁, ht₁, htq₁, hb, hquarter₁, a₁, ha₁, hqa₁, hat₁⟩ :=
    removal_exponent_relations hd ex₁
  obtain ⟨hs₂, hst₂, ht₂, htq₂, _, hquarter₂, a₂, ha₂, hqa₂, hat₂⟩ :=
    removal_exponent_relations hd ex₂
  obtain ⟨C₁, v₁, hC₁, hv₁, hv₁ₕ, hB₁⟩ :=
    removal_bound_of_local_estimates (by linarith only [hs₁]) hst₁ ht₁ htq₁ hquarter₁
      hb ha₁ hqa₁ hat₁ Kc hKc
  obtain ⟨C₂, v₂, hC₂, hv₂, _, hB₂⟩ :=
    removal_bound_of_local_estimates (by linarith only [hs₂]) hst₂ ht₂ htq₂ hquarter₂
      hb ha₂ hqa₂ hat₂ Kc hKc
  let C := max C₁ C₂
  let gStar := min γ (1 / 2 : ℝ)
  let vStar := min v₁ v₂
  refine ⟨C, gStar, vStar, max_lt hC₁ hC₂, lt_min hγ (by norm_num), lt_min hv₁ hv₂,
    (min_le_left _ _).trans hv₁ₕ, ?_⟩
  intro s t q hex ι _ k hk S₀ hS₀ p ρ j g v hρ hDate hg hgStar hv B D P U K Kold S₉ M hDis hgap hvol hPar Data
  have hPair : (s = 2 * d ∧ q = 8 * d) ∨ (s = 3 ∧ q = 6 * d / (2 * d - 3)) :=
    hex.elim (fun h => Or.inl ⟨h.1, h.2.2⟩) (fun h => Or.inr ⟨h.1, h.2.2⟩)
  obtain ⟨hs, hst, _, _, _, _, _⟩ := removal_exponent_relations hd hex
  have hsE : (2 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs
  have htE : (2 : ℝ≥0∞) ≤ ENNReal.ofReal t := hsE.trans (ENNReal.ofReal_le_ofReal hst.le)
  let _ : Fintype P := Fintype.ofFinite P
  let p' (i : P) := p i.val
  let ρ' (i : P) := ρ i.val
  let date (i : P) : Fin k := ⟨j i.val, i.property.2.1⟩
  let B' (i : P) := B i.val
  let D' (i : P) := D i.val
  let O := ⋃ i : {i // i ∉ P}, D i.val
  let K' := olderObstacle (fun i : P => (date i).val) D' O
  let W i := B' i \ (D' i ∪ K' (date i))
  have hDate' (i : P) : 9 ≤ (date i : ℕ) := i.property.1
  have hDis' (i l : P) (hne : i ≠ l) (he : date i = date l) : Disjoint (B' i) (B' l) :=
    hDis i.val l.val (fun h => hne (Subtype.ext h)) (congrArg Fin.val he)
  have hGap' (i l : P) (he : date i < date l) : ρ' i ≤ (1 / 2) * ρ' l :=
    (hgap i.val l.val he).trans (mul_le_mul_of_nonneg_right (hgStar.trans (min_le_right _ _)) (hρ l.val).le)
  have hPar' (i : P) : ∃ (I : Finset (Fin d)) (c : Fin d → Vec d) (r : Fin d → ℝ),
      (∀ m ∈ I, 0 < r m ∧ ρ' i ≤ g * r m ∧ vecEuclideanNorm (p' i - c m) = r m) ∧
      (Pairwise fun m n : I =>
        |vecDot ((r m.val)⁻¹ • (p' i - c m.val)) ((r n.val)⁻¹ • (p' i - c n.val))| ≤ Real.sqrt g) ∧
      B' i ∩ K' (date i) = B' i ∩ ⋃ m : I, euclideanClosedBall (c m) (r m) := by
    obtain ⟨I, c, r, hRad, hAng, hEq⟩ := hPar i
    refine ⟨I, c, r, hRad, hAng, ?_⟩
    exact (inter_olderObstacle_processed hρ hDate hDis i).trans hEq
  have hWo (i : P) : MeasurableSet (W i) := by
    have hO : IsClosed O := isClosed_iUnion_of_finite fun l => isClosed_euclideanClosedBall _ _
    have hK' : IsClosed (K' (date i)) :=
      hO.union (isClosed_iUnion_of_finite fun l => isClosed_euclideanClosedBall _ _)
    exact ((isOpen_euclideanBall _ _).sdiff ((isClosed_euclideanClosedBall _ _).union hK')).measurableSet
  obtain ⟨ζ, hζ, hzero, hSolve'⟩ := hSolve s q hPair hk p' ρ' date O g
    (fun i => hρ i.val) hDate' hg (hgStar.trans (min_le_left _ _)) hDis' hPar'
  have hOut (a : Data) :
      ∃ h : P → Vec d → Vec d,
        IsRemovalTuple date W ζ a.val.1 a.val.2 h ∧
        (∀ i, GradMemLpOn (B' i) (ENNReal.ofReal q) (h i)) ∧
        (∀ i, Function.support (h i) ⊆ B' i) ∧
        let G l := incomingCurrent (fun i => (date i).val) ζ a.val.2 h l k
        (∀ l, 8 ≤ l → l < k → GradMemLpOn univ (ENNReal.ofReal s) (G l) ∧
          HasNegativeDivergenceOnH1 univ (G l) a.val.1 ∧ ∀ x ∈ K' l, G l x = 0) ∧
        (∀ i, avgLpNorm (ENNReal.ofReal q) (B' i) (fun x => vecEuclideanNorm (h i x)) ≤
          Kc * (ENNReal.ofReal (ρ' i) * avgLpNorm (ENNReal.ofReal s) (B' i) a.val.1 +
            avgLpNorm (ENNReal.ofReal s) (B' i) (fun x => vecEuclideanNorm (G (date i) x)))) := by
    obtain ⟨hf, hG₀, hfS, hGS, hDiv⟩ := a.property
    have hf₂ := memL2On_univ_of_support_subset hS₀ hsE hf (hfS.trans sdiff_subset)
    have hG₂ := gradMemL2On_univ_of_support_subset hS₀ htE hG₀ (hGS.trans sdiff_subset)
    have hGs := gradMemLpOn_univ_of_compact_seed hS₀ (ENNReal.ofReal_le_ofReal hst.le)
      hG₀ (hGS.trans sdiff_subset)
    have hf₀ (x : Vec d) (hx : x ∈ O ∪ ⋃ i : P, D' i) : a.val.1 x = 0 := by
      apply Function.notMem_support.mp
      intro h
      apply (hfS h).2
      rcases hx with ho | hp
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ho
        exact mem_iUnion.mpr ⟨i.val, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨i.val, hi⟩
    have hG₀' (x : Vec d) (hx : x ∈ O) : a.val.2 x = 0 := by
      apply Function.notMem_support.mp
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hlt : j i.val < k
      · exact disjoint_left.mp (disjoint_seed_unprocessed (hρ i.val) (hDate i.val) hlt i.property)
          hi (hGS h).1
      · exact (hGS h).2 (mem_iUnion.mpr ⟨⟨i.val, le_of_not_gt hlt⟩, hi⟩)
    exact hSolve' a.val.1 a.val.2 (hf.restrict _) hf₂ hGs hG₂ hf₀ hG₀'
      (hasNegativeDivergenceOnH1_univ_of_has_divergence hf₂ hG₂ hDiv)
  choose h hTuple hHq hHS hOK hLocal using hOut
  let j₈ : Fin k := ⟨8, by omega⟩
  let Y (a : Data) (l : ℕ) := incomingCurrent (fun i => (date i).val) ζ a.val.2 (h a) l k
  let G (a : Data) := Y a j₈
  have hPairData (a : Data) :
      MemLp a.val.1 (ENNReal.ofReal s) volume ∧ GradMemLpOn univ (ENNReal.ofReal t) a.val.2 :=
    ⟨a.property.1, a.property.2.1⟩
  have hOK₈ (a : Data) := hOK a 8 le_rfl j₈.isLt
  have hLocLp (a : Data) (i : P) : GradMemLpOn (B' i) (ENNReal.ofReal s) (Y a (date i)) :=
    fun l => memLpOn_mono (subset_univ _) ((hOK a (date i) (by have := hDate' i; omega) (date i).isLt).1 l)
  have hUeq : (⋃ l, U l) = ⋃ i : P, B' i := by
    ext x
    change (x ∈ ⋃ l : ℕ, ⋃ i : {i : P // j i.val = l}, B' i.val) ↔ x ∈ ⋃ i : P, B' i
    constructor
    · intro hx
      obtain ⟨l, hl⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨i.val, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j i.val, mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩⟩
  let Rhs (a : Data) := eLpNorm ((⋃ l, U l).indicator (fun x => vecEuclideanNorm (a.val.2 x)))
    (ENNReal.ofReal t) volume + M ^ (3 / 4 : ℝ) * eLpNorm a.val.1 (ENNReal.ofReal s) volume
  have hEst (a : Data) :
      eLpNorm (fun x => vecEuclideanNorm (G a x - a.val.2 x)) (ENNReal.ofReal t) volume ≤ C * Rhs a := by
    have he₁ (h₁ : s = 2 * d) (h₂ : t = 4 * d) (h₃ : q = 8 * d) :
        eLpNorm (fun x => vecEuclideanNorm (G a x - a.val.2 x)) (ENNReal.ofReal t) volume ≤
          C₁ * Rhs a := by
      subst s
      subst t
      subst q
      have he := hB₁ p' ρ' date v (fun i => hρ i.val) (hv.trans (min_le_left _ _))
        hDis' hvol hGap' ζ a.val.1 a.val.2 (h a) j₈ hζ hzero
        (hPairData a).1 (hPairData a).2 (hHq a) (hHS a) (hLocLp a) (hOK₈ a).1 (hLocal a)
      simpa only [Rhs, hUeq] using he
    have he₂ (h₁ : s = 3) (h₂ : t = 12 * d / (4 * d - 3)) (h₃ : q = 6 * d / (2 * d - 3)) :
        eLpNorm (fun x => vecEuclideanNorm (G a x - a.val.2 x)) (ENNReal.ofReal t) volume ≤
          C₂ * Rhs a := by
      subst s
      subst t
      subst q
      have he := hB₂ p' ρ' date v (fun i => hρ i.val) (hv.trans (min_le_right _ _))
        hDis' hvol hGap' ζ a.val.1 a.val.2 (h a) j₈ hζ hzero
        (hPairData a).1 (hPairData a).2 (hHq a) (hHS a) (hLocLp a) (hOK₈ a).1 (hLocal a)
      simpa only [Rhs, hUeq] using he
    rcases hex with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact (he₁ h₁ h₂ h₃).trans (mul_le_mul_left (le_max_left _ _) _)
    · exact (he₂ h₁ h₂ h₃).trans (mul_le_mul_left (le_max_right _ _) _)
  have hM : M ≠ ∞ := by
    exact lt_top_iff_ne_top.mp ((Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0∞) < ⊤)).mpr
      (fun i _ => ENNReal.ofReal_lt_top))
  have hMem (a : Data) : GradMemLpOn univ (ENNReal.ofReal t) (G a) := by
    have hRhs : Rhs a < ∞ := by
      have hG₀' : MemLp (fun x => vecEuclideanNorm (a.val.2 x)) (ENNReal.ofReal t) volume := by
        simpa only [volumeOn, Measure.restrict_univ] using (hPairData a).2.memLp_vecEuclideanNorm
      have hU : MeasurableSet (⋃ l, U l) :=
        MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun i => (isOpen_euclideanBall _ _).measurableSet
      exact ENNReal.add_lt_top.mpr ⟨(hG₀'.indicator hU).eLpNorm_lt_top,
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM) (hPairData a).1.eLpNorm_lt_top⟩
    exact gradMemLpOn_univ_of_difference_bound (hOK₈ a).1 (hPairData a).2
      ((hEst a).trans_lt (ENNReal.mul_lt_top (max_lt hC₁ hC₂) hRhs))
  obtain ⟨T, hT⟩ := exists_linearMap_of_removalTuples Data date W hWo ζ h hTuple j₈ (ENNReal.ofReal t) hMem
  refine ⟨isCompact_removalSupport p ρ j k hS₀ hρ _,
    fun x hx => exists_mem_seed_of_mem_removalSupport p ρ j k S₀ hρ _ hx, T, ?_⟩
  intro a
  refine ⟨G a, hT a, ?_, has_divergence_of_hasNegativeDivergenceOnH1_univ (hOK₈ a).2.1, hEst a⟩
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra hn
    obtain ⟨hSeed, hBalls⟩ := removal_processed_support p ρ j k S₀
    have hAway (i : P) : x ∉ B' i := fun hB =>
      hn (hBalls i.val i.property (euclideanBall_subset_euclideanClosedBall _ _ hB))
    have hEq : G a x = a.val.2 x :=
      incomingCurrent_eq_seed_of_vanishing (fun l => (date l).val) ζ a.val.2 (h a)
        (fun i => hzero i x (hAway i)) (fun i => Function.notMem_support.mp
          (fun hS => hAway i (hHS a i hS))) j₈ k
    apply hx
    rw [hEq]
    apply Function.notMem_support.mp
    intro hG
    exact hn (hSeed (a.property.2.2.2.1 hG).1)
  · intro hKx
    apply hx
    apply (hOK₈ a).2.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hKx
    by_cases hp : i ∈ P
    · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨i, hp⟩, by have := hp.1; exact Nat.lt_of_succ_le this⟩, hi⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i, hp⟩, hi⟩)

end IsotropicDrift.Foundations.Clearing

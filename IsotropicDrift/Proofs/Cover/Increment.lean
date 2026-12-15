/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Moments
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.InstallEarly
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.CoverProb.IncrementRate
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The increment of the densities on a unit cell

The bound `e.end.increment` of Section 15, in the proof of Proposition `p.density`:
off the contact event the installed density is the updated one, which is controlled by
Proposition `p.update`(a), and the contact event is rare by Lemma `l.contact`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- Off the contact event the installed density is the updated density on the unit cube
(Section 15). -/
private theorem rho_eq_upd (D : IsCoverData p kit P run a bs bad) (k : ℕ) (w : Fin d → ℤ)
    {ω : Ω} (hω : ω ∉ bad)
    (hc : k < 8 ∨ realize a bs ω ∉ contactEvent p kit run (k + 1) w) :
    EqOn (run.state (k + 1) (realize a bs ω)).fields.rho (run.upd k (realize a bs ω)).rho
      (cube (latticePoint w) 1) := by
  let c := RepairCtx.ofRun p (good p kit run) run (realize a bs ω)
  have hstep := D.run_spec.step k _ (D.good_space ω hω)
  obtain ⟨_, W, _, hrho, _⟩ := hstep.2.2.2
  have hoff : ∀ x ∈ cube (latticePoint w) (1 : ℝ), ∀ γ ∈ c.admitted k, x ∉ repairBall γ := by
    intro x hx γ hγ hxγ
    rcases hc with hk | hc
    · have h9 : 9 ≤ k + 1 := hγ.1
      omega
    · exact hc ⟨γ, hγ, x, subset_closure hx, hxγ⟩
  have hae : (run.state (k + 1) (realize a bs ω)).fields.rho
      =ᵐ[volume.restrict (cube (latticePoint w) 1)] (run.upd k (realize a bs ω)).rho := by
    filter_upwards [ae_restrict_of_ae hrho,
      ae_restrict_mem (Foundations.PoincareForms.isOpen_cube (latticePoint w) 1).measurableSet]
      with x hx hxm
    rw [hx, (c.installFactors_off_repairBalls kit k W (hoff x hxm)).1, one_mul]
    rfl
  exact Measure.eqOn_open_of_ae_eq hae (Foundations.PoincareForms.isOpen_cube _ _)
    (D.run_spec.representative (k + 1) _).1.1.continuousOn
    (D.run_spec.representative k _).2.1.continuousOn

/-- `Λ_k M_g ≤ 10⁻⁴ r_k^{1.1δ₁ - 3τ/2}` (Section 15). -/
private theorem depth_Mg_le (hd : 3 ≤ d) (k : ℕ)
    (hdepth : p.E.cDepth ^ (k + 1) ≤ p.S.r k ^ (p.K.delta1 p.α / 10))
    (hL : p.S.r k ^ (p.K.tau p.α / 2) ≤ p.S.bigL k) :
    p.E.cDepth ^ (k + 1) * Mg p k ≤
      (10 : ℝ) ^ (-4 : ℤ) *
        p.S.r k ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2) := by
  set τ := p.K.tau p.α with hτdef
  set δ := p.K.delta1 p.α with hδdef
  set r := p.S.r k with hrdef
  set L := p.S.bigL k with hLdef
  have hτ : 0 < τ := p.K.tau_pos p.S.one_lt_alpha
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hrt : 0 < r ^ (τ / 2) := Real.rpow_pos_of_pos hr _
  have hLpos : 0 < L := hrt.trans_le hL
  set s : ℝ := 1 / ((nSub d : ℕ) : ℝ) with hsdef
  have hs : s ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ ((nSub d : ℕ) : ℝ) := by
      have : 4 ≤ nSub d := by
        unfold nSub
        omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hLL : L ^ s * L ^ (-(5 / 4 : ℝ)) ≤ r ^ ((τ / 2) * (s - 5 / 4)) := by
    rw [← Real.rpow_add hLpos, Real.rpow_mul hr.le, ← sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_nonpos hrt hL (by linarith only [hs])
  have hMg : Mg p k = r ^ δ * (L ^ s * (r ^ (-τ) / 10 ^ 4) * L ^ (-(5 / 4 : ℝ))) := rfl
  have hprod : Mg p k ≤
      (10 : ℝ) ^ (-4 : ℤ) * (r ^ δ * r ^ ((τ / 2) * (s - 5 / 4)) * r ^ (-τ)) := by
    have h10 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10 ^ 4 := by norm_num
    have heq : Mg p k =
        (10 : ℝ) ^ (-4 : ℤ) * (r ^ δ * (L ^ s * L ^ (-(5 / 4 : ℝ))) * r ^ (-τ)) := by
      rw [hMg, h10]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLL (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hr.le _)
  have hMg0 : 0 ≤ Mg p k := by
    rw [hMg]
    have h1 := Real.rpow_pos_of_pos hr δ
    have h2 := Real.rpow_pos_of_pos hr (-τ)
    have h3 := Real.rpow_pos_of_pos hLpos s
    have h4 := Real.rpow_pos_of_pos hLpos (-(5 / 4 : ℝ))
    positivity
  calc
    p.E.cDepth ^ (k + 1) * Mg p k ≤ r ^ (δ / 10) *
        ((10 : ℝ) ^ (-4 : ℤ) * (r ^ δ * r ^ ((τ / 2) * (s - 5 / 4)) * r ^ (-τ))) :=
      mul_le_mul hdepth hprod hMg0 (Real.rpow_nonneg hr.le _)
    _ = (10 : ℝ) ^ (-4 : ℤ) * r ^ (δ / 10 + (δ + (τ / 2) * (s - 5 / 4) + -τ)) := by
      rw [Real.rpow_add hr (δ / 10), Real.rpow_add hr (δ + (τ / 2) * (s - 5 / 4)),
        Real.rpow_add hr δ]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 ?_)
        (by positivity)
      have h := mul_le_mul_of_nonneg_left hs (half_pos hτ).le
      linarith only [h, hτ]

/-- A nonnegative operator bound on a set of positive measure. -/
private theorem nonneg_of_ae_opNormLe (hd : 3 ≤ d) {V : Set (PDE.Vec d)} (hV : volume V ≠ 0)
    {M : PDE.Vec d → PDE.Mat d} {B : ℝ}
    (h : ∀ᵐ x ∂volume, x ∈ V → OpNormLe (M x) B) : 0 ≤ B := by
  obtain ⟨x, hxV, hx⟩ : ∃ x, x ∈ V ∧ (x ∈ V → OpNormLe (M x) B) := by
    by_contra! hno
    refine hV (measure_mono_null (fun x hx => ?_) (ae_iff.mp h))
    exact fun hi => (hno x hx).2 (hi hx)
  have i : Fin d := ⟨0, by omega⟩
  let ξ : PDE.Vec d := Pi.single i 1
  have hξ : 0 < PDE.vecEuclideanNorm ξ := by
    have h1 : ‖ξ‖ ≤ PDE.vecEuclideanNorm ξ := PDE.norm_le_vecEuclideanNorm ξ
    have h2 : (1 : ℝ) ≤ ‖ξ‖ := by
      refine le_trans ?_ (norm_le_pi_norm ξ i)
      simp [ξ]
    linarith only [h1, h2]
  have hb := hx hxV ξ
  have h0 : 0 ≤ PDE.vecEuclideanNorm (PDE.matVecMul (M x) ξ) := Real.sqrt_nonneg _
  exact nonneg_of_mul_nonneg_left (h0.trans hb) hξ

/-- **`e.end.increment`** (Section 15) for the integral of
`|ρ_{k+1}^e - ρ_k^e|`, `e ∈ {1,2}`, over a unit cube. The hypotheses `hχ` and `hV` are
Proposition `p.update`(a) and the positive measure of `V_ext`; `hcontact` is Lemma `l.contact`
at the exponent `Υ`. -/
theorem cell_increment [IsProbabilityMeasure P] (D : IsCoverData p kit P run a bs bad)
    (hd : 3 ≤ d) (hm : 40 ≤ p.S.mBase) (k : ℕ)
    (h60 : 60 ≤ p.S.r k ^ (p.K.tau p.α / 2))
    (hdepth : p.E.cDepth ^ (k + 1) ≤ p.S.r k ^ (p.K.delta1 p.α / 10))
    (hL : p.S.r k ^ (p.K.tau p.α / 2) ≤ p.S.bigL k)
    (hV : ∀ ω ∉ bad, volume (Vext p (run.state k (realize a bs ω)).labels) ≠ 0)
    (hχ : ∀ ω ∉ bad, ∃ A B : ℝ,
      (∀ x, |(run.upd k (realize a bs ω)).rho x /
          (run.state k (realize a bs ω)).fields.rho x - 1| ≤ A) ∧
      (∀ᵐ x ∂volume, x ∈ Vext p (run.state k (realize a bs ω)).labels →
        OpNormLe ((run.upd k (realize a bs ω)).h x -
          ((run.upd k (realize a bs ω)).rho x /
            (run.state k (realize a bs ω)).fields.rho x) •
              (run.state k (realize a bs ω)).fields.h x) B) ∧
      A + B ≤ p.E.cDepth ^ (k + 1) * Mg p k)
    (w : Fin d → ℤ)
    (hcontact : 8 ≤ k →
      NullMeasurableSet (realize a bs ⁻¹' contactEvent p kit run (k + 1) w) P ∧
      (∫⁻ ω, (realize a bs ⁻¹' contactEvent p kit run (k + 1) w).indicator
        (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
          ((p.K.upsilon p.α : ℝ) * (contactCores p kit run (k + 1) w (realize a bs ω) : ℝ))))
            ω ∂P) ≤
        ENNReal.ofReal (2 * p.S.r (k - 8) ^
          (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    {e : ℕ} (he : 1 ≤ e) (he2 : e ≤ 2) :
    let q : ℕ := 2 * ⌈48000 * (d : ℝ) / p.K.tau p.α ^ 2⌉₊
    let F := fun ω => ∫ x in cube (latticePoint w) 1,
      |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e|
    MemLp F q P ∧ lpNorm F q P ≤ p.S.r k ^ (p.K.delta1 p.α - p.K.tau p.α) := by
  intro q F
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hq0 : 0 < ⌈48000 * (d : ℝ) / p.K.tau p.α ^ 2⌉₊ := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hd') (pow_pos hτ 2))
  have hq : 1 ≤ q := by omega
  have hU := p.K.upsilon_bounds hd p.S.one_lt_alpha
  have hqreal : (q : ℝ) = 2 * (⌈48000 * (d : ℝ) / p.K.tau p.α ^ 2⌉₊ : ℝ) := by
    simp only [q, Nat.cast_mul, Nat.cast_ofNat]
  dsimp only at hU
  rw [← hqreal] at hU
  obtain ⟨_, hU1, _, _, hU4, hU5, hU6, hU7, hU8, hU9⟩ := hU
  have h4q : e * (2 * q) ≤ p.K.upsilon p.α := by
    have h : 4 * (q : ℝ) ≤ p.K.upsilon p.α := le_trans hU6 (le_trans hU5 hU4)
    have h' : 4 * q ≤ p.K.upsilon p.α := by exact_mod_cast h
    calc
      e * (2 * q) ≤ 2 * (2 * q) := Nat.mul_le_mul_right _ he2
      _ = 4 * q := by ring
      _ ≤ _ := h'
  have hord : 40 * (q : ℝ) * p.K.tau p.α ≤
      (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α := by
    rw [hU7]
    exact hU9.trans hU8
  -- the rare event
  let E := realize a bs ⁻¹' contactEvent p kit run (k + 1) w
  let W : Set Ω := if 8 ≤ k then toMeasurable P E else ∅
  have hW : MeasurableSet W := by
    dsimp only [W]
    split
    · exact measurableSet_toMeasurable _ _
    · exact MeasurableSet.empty
  let ν : Measure (PDE.Vec d) := volume.restrict (cube (latticePoint w) 1)
  have hvol : volume (cube (latticePoint w) (1 : ℝ)) = 1 := by
    rw [DriftLimit.volume_cube, ENNReal.ofReal_one, one_pow]
  have hν : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  let Q := cube (latticePoint w) (1 : ℝ)
  have hQ : MeasurableSet Q := (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  let u : ℕ → Ω → PDE.Vec d → ℝ := fun n ω => Q.indicator (regRho bad run a bs n ω)
  let A : ℕ → Ω → ℝ := fun n ω => cubeSup bad run a bs n w ω ^ e
  have hu (n : ℕ) (ω : Ω) (x : PDE.Vec d) : 0 ≤ u n ω x ∧ u n ω x ^ e ≤ A n ω := by
    by_cases hx : x ∈ Q
    · simp only [u, indicator_of_mem hx]
      exact ⟨(regRho_pos D n ω x).le,
        pow_le_pow_left₀ (regRho_pos D n ω x).le (le_cubeSup D n w ω hx) e⟩
    · simp only [u, indicator_of_notMem hx]
      exact ⟨le_rfl, by
        rw [zero_pow (by omega)]
        exact pow_nonneg ENNReal.toReal_nonneg _⟩
  have heq : (fun ω => ∫ x, |u (k + 1) ω x ^ e - u k ω x ^ e| ∂ν) = F := by
    funext ω
    refine setIntegral_congr_fun hQ fun x hx => ?_
    change |Q.indicator (regRho bad run a bs (k + 1) ω) x ^ e -
        Q.indicator (regRho bad run a bs k ω) x ^ e| =
      |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e|
    rw [indicator_of_mem hx, indicator_of_mem hx]
  have hFm : AEStronglyMeasurable (fun ω => ∫ x, |u (k + 1) ω x ^ e - u k ω x ^ e| ∂ν) P := by
    rw [heq]
    have h : StronglyMeasurable (Function.uncurry fun (ω : Ω) (x : PDE.Vec d) =>
        |regRho bad run a bs (k + 1) ω x ^ e - regRho bad run a bs k ω x ^ e|) := by
      have h1 := (measurable_regRho D (k + 1)).pow_const e
      have h2 := (measurable_regRho D k).pow_const e
      exact (continuous_abs.measurable.comp (h1.sub h2)).stronglyMeasurable
    exact (h.integral_prod_right (ν := ν)).aestronglyMeasurable
  have hMemA (n : ℕ) : MemLp (A n) (2 * (q : ℝ≥0∞)) P ∧ lpNorm (A n) (2 * (q : ℝ≥0∞)) P ≤ 5 := by
    have h := memLp_cubeSup_pow D hd n w he he2 h4q
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  set aa := p.E.cDepth ^ (k + 1) * Mg p k with haa
  have haaB : aa ≤ (10 : ℝ) ^ (-4 : ℤ) *
      p.S.r k ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2) :=
    depth_Mg_le hd k hdepth hL
  have haa0 : 0 ≤ aa := by
    have hr : 0 < p.S.r k := by unfold ScaleParameters.r; positivity
    have hLpos : 0 < p.S.bigL k := (Real.rpow_pos_of_pos hr _).trans_le hL
    have hc : 0 ≤ p.E.cDepth := zero_le_one.trans p.E.one_le_cDepth
    have heps : 0 ≤ p.S.eps k := by
      unfold ScaleParameters.eps
      exact div_nonneg (Real.rpow_nonneg hr.le _) (by positivity)
    refine mul_nonneg (pow_nonneg hc _) ?_
    unfold Mg
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hLpos.le _) heps) (Real.rpow_nonneg hLpos.le _))
  have haa1 : aa ≤ 1 := by
    have hr1 : 1 ≤ p.S.r k := one_le_pow₀ (by norm_num)
    have hδτ : p.K.delta1 p.α ≤ p.K.tau p.α := by
      rw [p.K.delta1_eq]
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_le_self hτ.le (by linarith only [hd'])
    refine haaB.trans ?_
    have h1 : p.S.r k ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hδτ, hτ])
    have h2 : (10 : ℝ) ^ (-4 : ℤ) ≤ 1 := by norm_num
    exact (mul_le_mul h2 h1 (Real.rpow_nonneg (zero_le_one.trans hr1) _) zero_le_one).trans
      (one_mul 1).le
  have hprob : P.real W ≤ if 8 ≤ k then
      2 * p.S.r (k - 8) ^ (-(p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2) else 0 := by
    by_cases h8 : 8 ≤ k
    · rw [ite_eq_left h8]
      obtain ⟨hnull, hint⟩ := hcontact h8
      have hr : 0 < p.S.r (k - 8) := by unfold ScaleParameters.r; positivity
      have hbound : P E ≤ ENNReal.ofReal (2 * p.S.r (k - 8) ^
          (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))) := by
        rw [← lintegral_indicator_one₀ hnull]
        refine le_trans (lintegral_mono fun ω => ?_) hint
        refine indicator_le_indicator ?_
        rw [Pi.one_apply, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ (by positivity))
        linarith only [p.K.two_le_cShell]
      have hWE : P W = P E := by
        simp only [W, ite_eq_left h8, measure_toMeasurable]
      rw [Measure.real, hWE, neg_mul, neg_div]
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) hbound
    · simp only [W, ite_eq_right h8, measureReal_empty, le_refl]
  have hoff : ∀ ω ∉ W, ∀ x, |u (k + 1) ω x ^ e - u k ω x ^ e| ≤ 3 * aa * u k ω x ^ e := by
    intro ω hω x
    have hnonneg : 0 ≤ 3 * aa * u k ω x ^ e :=
      mul_nonneg (mul_nonneg (by norm_num) haa0) (pow_nonneg (hu k ω x).1 _)
    by_cases hx : x ∈ Q
    swap
    · simp only [u, indicator_of_notMem hx, sub_self, abs_zero] at hnonneg ⊢
      exact hnonneg
    simp only [u, indicator_of_mem hx] at hnonneg ⊢
    by_cases hb : ω ∈ bad
    · rw [regRho_of_mem hb, regRho_of_mem hb, sub_self, abs_zero]
      rwa [regRho_of_mem hb] at hnonneg
    have hnc : k < 8 ∨ realize a bs ω ∉ contactEvent p kit run (k + 1) w := by
      by_cases h8 : 8 ≤ k
      · refine Or.inr fun hc => hω ?_
        simp only [W, ite_eq_left h8]
        exact subset_toMeasurable P E hc
      · exact Or.inl (by omega)
    have hrho := rho_eq_upd D k w hb hnc hx
    rw [regRho_of_notMem hb, regRho_of_notMem hb, hrho]
    set ρ := (run.state k (realize a bs ω)).fields.rho x with hρ
    have hρpos : 0 < ρ := by
      have h := regRho_pos D k ω x
      rwa [regRho_of_notMem hb] at h
    set χ := (run.upd k (realize a bs ω)).rho x / ρ with hχdef
    have hupd : (run.upd k (realize a bs ω)).rho x = χ * ρ := by
      rw [hχdef, div_mul_cancel₀ _ hρpos.ne']
    have hχ1 : |χ - 1| ≤ aa := by
      obtain ⟨A', B, hA, hB, hAB⟩ := hχ ω hb
      have hB0 : 0 ≤ B := nonneg_of_ae_opNormLe hd (hV ω hb) hB
      exact (hA x).trans (by linarith only [hAB, hB0])
    have hpow : |χ ^ e - 1| ≤ 3 * aa := by
      rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
      · rw [pow_one]
        linarith only [hχ1, haa0]
      · have h2 : |χ + 1| ≤ 3 := by
          have h := abs_le.mp (hχ1.trans haa1)
          exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
        have hfac : χ ^ 2 - 1 = (χ - 1) * (χ + 1) := by ring
        rw [hfac, abs_mul, mul_comm 3 aa]
        exact mul_le_mul hχ1 h2 (abs_nonneg _) haa0
    rw [hupd, mul_pow]
    have hfac : χ ^ e * ρ ^ e - ρ ^ e = (χ ^ e - 1) * ρ ^ e := by ring
    rw [hfac, abs_mul, abs_of_nonneg (pow_nonneg hρpos.le e)]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hρpos.le e)
  have h := CoverProb.density_increment (S := p.S) hd hm k h60 (P := P) (ν := ν)
    (q := (q : ℝ≥0∞)) (by exact_mod_cast hq) (ENNReal.natCast_ne_top q)
    (by rwa [ENNReal.toReal_natCast]) W hW (u k) (u (k + 1)) e (A k) (A (k + 1))
    (hMemA k).1 (hMemA (k + 1)).1 (hMemA k).2 (hMemA (k + 1)).2
    (fun ω x => hu k ω x) (fun ω x => hu (k + 1) ω x) hFm haa0 haaB hprob hoff
  rwa [heq] at h

end IsotropicDrift.Cover

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Assembly of the real bookkeeping in `t.dirichlet`

Pure real inequalities combining the trace, flattening, duality and drift bounds.
-/

public section

namespace IsotropicDrift.Proofs.Dirichlet

private lemma rpow_neg_mono {R a b : ℝ} (hR : 1 ≤ R) (h : b ≤ a) : R ^ (-a) ≤ R ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hR (by linarith)

private lemma rpow_one_sub {R t : ℝ} (hR : 1 ≤ R) : R ^ (1 - t) = R * R ^ (-t) := by
  have : (1 : ℝ) - t = 1 + -t := by ring
  rw [this, Real.rpow_add (by linarith), Real.rpow_one]

private lemma ratio_le {R l τ : ℝ} (hR : 1 ≤ R) (h : l ≤ R ^ (1 - τ / 4)) :
    l / R ≤ R ^ (-(τ / 4)) := by
  rw [rpow_one_sub hR] at h
  have hR0 : 0 < R := by linarith
  rw [div_le_iff₀ hR0]
  linarith

private lemma sqrt_ratio_le {R l τ : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ) (h : l ≤ R ^ (1 - τ / 4)) :
    Real.sqrt (l / R) ≤ R ^ (-(τ / 16)) := by
  have h1 := ratio_le hR h
  have h2 : Real.sqrt (l / R) ≤ Real.sqrt (R ^ (-(τ / 4))) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt (R ^ (-(τ / 4))) = R ^ (-(τ / 8)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  rw [h3] at h2
  exact h2.trans (rpow_neg_mono hR (by linarith))

private lemma sqrt_e_le {R e τ : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ)
    (h : Real.sqrt e ≤ R ^ (-(τ / 4))) : Real.sqrt e ≤ R ^ (-(τ / 16)) :=
  h.trans (rpow_neg_mono hR (by linarith))

private lemma rs_pow_le {R rs τ p : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ) (hp : 1 / 2 ≤ p) (d : ℕ)
    (h : rs = 4 * Real.sqrt d * R ^ (1 - τ / 8)) :
    rs ^ p ≤ (4 * Real.sqrt d) ^ p * (R ^ p * R ^ (-(τ / 16))) := by
  have hR0 : 0 ≤ R := by linarith
  have hc : 0 ≤ 4 * Real.sqrt d := by positivity
  rw [h, Real.mul_rpow hc (Real.rpow_nonneg hR0 _), ← Real.rpow_mul hR0, ← Real.rpow_add (by linarith)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc _)
  apply Real.rpow_le_rpow_of_exponent_le hR
  nlinarith [mul_nonneg hτ.le (sub_nonneg.2 hp)]

private lemma D_le {R M C1 a0 aF Gn Fn D : ℝ} (hR : 1 ≤ R) (hM : 1 ≤ M) (hC1 : 0 ≤ C1)
    (ha0 : 0 ≤ a0) (haF : 0 ≤ aF) (hD : D = Gn + R * Fn) {E : ℝ} (hE : 0 ≤ E)
    (hG : Gn ≤ C1 * M * E * a0) (hF : Fn ≤ E * aF) :
    D ≤ (C1 + 1) * M * E * (a0 + R * aF) := by
  have h1 : R * Fn ≤ R * (E * aF) := mul_le_mul_of_nonneg_left hF (by linarith)
  have h2 : 0 ≤ E * aF := mul_nonneg hE haF
  have h3 : 0 ≤ E * a0 := mul_nonneg hE ha0
  have h4 : R * (E * aF) ≤ M * (R * (E * aF)) := by
    have : 0 ≤ R * (E * aF) := mul_nonneg (by linarith) h2
    nlinarith
  have h5 : 0 ≤ C1 * (M * (E * (R * aF))) :=
    mul_nonneg hC1 (mul_nonneg (by linarith) (mul_nonneg hE (mul_nonneg (by linarith) haF)))
  have h6 : 0 ≤ M * (E * a0) := mul_nonneg (by linarith) h3
  subst hD
  nlinarith

private lemma l_le {R l τ : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ) (h : l ≤ R ^ (1 - τ / 4)) :
    l ≤ R * R ^ (-(τ / 16)) := by
  rw [rpow_one_sub hR] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rpow_neg_mono hR (by linarith)) (by linarith))

/-- Trace term, abstract form. -/
private lemma tr_aux {C2 E R M S a0 q T Tr : ℝ} (hC2 : 0 ≤ C2) (hE : 0 ≤ E) (hR : 1 ≤ R)
    (hM : 1 ≤ M) (ha0 : 0 ≤ a0) (haS : a0 ≤ S) (hq0 : 0 ≤ q) (hq : q ≤ T)
    (h : Tr ≤ 2 * E * (C2 * R * q * a0)) :
    Tr ≤ 2 * C2 * (M ^ 3 * E * R * S) * T := by
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := ha0.trans haS
  have hT0 := hq0.trans hq
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have h1 : C2 * R * q * a0 ≤ C2 * R * T * S :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) haS ha0 (by positivity)
  have h2 : 2 * E * (C2 * R * q * a0) ≤ 2 * E * (C2 * R * T * S) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 0 ≤ 2 * C2 * (E * R * S) * T := by positivity
  have h6 : 2 * C2 * (E * R * S) * T ≤ 2 * C2 * (E * R * S) * T * M ^ 3 := by
    nlinarith
  calc Tr ≤ _ := h
    _ ≤ _ := h2
    _ = 2 * C2 * (E * R * S) * T := by ring
    _ ≤ _ := h6
    _ = _ := by ring

/-- Flattening term, abstract form. -/
private lemma fl_aux {Cfl C1 C3 K1 E R M S a0 l P sk D Γ X Fl : ℝ} (hCfl : 0 ≤ Cfl) (hC1 : 0 ≤ C1)
    (hC3 : 0 ≤ C3) (hK1 : 0 ≤ K1) (hE : 0 ≤ E) (hR : 1 ≤ R) (hM : 1 ≤ M) (hP : 0 ≤ P)
    (hsk : 0 ≤ sk) (ha0 : 0 ≤ a0) (haS : a0 ≤ S) (hl : l ≤ R * P) (hD0 : 0 ≤ D)
    (hD : D ≤ (C1 + 1) * M * E * S) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ C3 * R * a0)
    (hX : X ≤ K1 * (E * P))
    (hFl : Fl ≤ Cfl * M ^ 2 * l * D + Cfl * sk * X * Γ) :
    Fl ≤ Cfl * (C1 + 1) * (M ^ 3 * E * R * S) * ((1 + sk) * P)
      + Cfl * K1 * C3 * (M ^ 3 * E * R * S) * ((1 + sk) * P) := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hS0 : 0 ≤ S := ha0.trans haS
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hQ : P ≤ (1 + sk) * P := by nlinarith
  have hFl1 : Cfl * M ^ 2 * l * D ≤ Cfl * (C1 + 1) * (M ^ 3 * E * R * S) * ((1 + sk) * P) := by
    have h1 : l * D ≤ (R * P) * ((C1 + 1) * M * E * S) := mul_le_mul hl hD hD0 (by positivity)
    have h2 : Cfl * M ^ 2 * (l * D) ≤ Cfl * M ^ 2 * ((R * P) * ((C1 + 1) * M * E * S)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : Cfl * (C1 + 1) * (M ^ 3 * E * R * S) * P
        ≤ Cfl * (C1 + 1) * (M ^ 3 * E * R * S) * ((1 + sk) * P) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    calc Cfl * M ^ 2 * l * D = Cfl * M ^ 2 * (l * D) := by ring
      _ ≤ _ := h2
      _ = Cfl * (C1 + 1) * (M ^ 3 * E * R * S) * P := by ring
      _ ≤ _ := h3
  have hFl2 : Cfl * sk * X * Γ ≤ Cfl * K1 * C3 * (M ^ 3 * E * R * S) * ((1 + sk) * P) := by
    have h2 : X * Γ ≤ (K1 * (E * P)) * (C3 * R * a0) := mul_le_mul hX hΓ hΓ0 (by positivity)
    have h3 : Cfl * sk * (X * Γ) ≤ Cfl * sk * ((K1 * (E * P)) * (C3 * R * a0)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : a0 ≤ M ^ 3 * S := by nlinarith
    have h5 : Cfl * sk * ((K1 * (E * P)) * (C3 * R * a0))
        ≤ Cfl * sk * ((K1 * (E * P)) * (C3 * R * (M ^ 3 * S))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : Cfl * K1 * C3 * (M ^ 3 * E * R * S) * (sk * P)
        ≤ Cfl * K1 * C3 * (M ^ 3 * E * R * S) * ((1 + sk) * P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    calc Cfl * sk * X * Γ = Cfl * sk * (X * Γ) := by ring
      _ ≤ _ := h3.trans h5
      _ = Cfl * K1 * C3 * (M ^ 3 * E * R * S) * (sk * P) := by ring
      _ ≤ _ := h6
  linarith

/-- Duality term, abstract form. -/
private lemma du_aux {Cdu C1 E R M S P sk D A Du : ℝ} (hCdu : 0 ≤ Cdu) (hE : 0 ≤ E)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hS : 0 ≤ S) (hC1 : 0 ≤ C1)
    (hD : D ≤ (C1 + 1) * M * E * S) (hA0 : 0 ≤ A)
    (hA : A ≤ 2 * ((1 + sk) * P))
    (hDu : Du ≤ Cdu * M ^ 2 * R * D * A) :
    Du ≤ 2 * Cdu * (C1 + 1) * (M ^ 3 * E * R * S) * ((1 + sk) * P) := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ M := by linarith
  have h1 : R * D ≤ R * ((C1 + 1) * M * E * S) := mul_le_mul_of_nonneg_left hD hR0
  have h2 : R * D * A ≤ R * ((C1 + 1) * M * E * S) * (2 * ((1 + sk) * P)) :=
    mul_le_mul h1 hA hA0 (by positivity)
  have h3 : Cdu * M ^ 2 * (R * D * A)
      ≤ Cdu * M ^ 2 * (R * ((C1 + 1) * M * E * S) * (2 * ((1 + sk) * P))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc Du ≤ Cdu * M ^ 2 * R * D * A := hDu
    _ = Cdu * M ^ 2 * (R * D * A) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

private lemma comb_aux {a b c W Q T Tr Fl Du : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hW : 0 ≤ W) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (h1 : Tr ≤ a * W * T) (h2 : Fl ≤ b * W * Q)
    (h3 : Du ≤ c * W * Q) : Tr + Fl + Du ≤ (a + b + c) * W * (Q + T) := by
  have e1 : 0 ≤ (b + c) * W * T := by positivity
  have e2 : 0 ≤ a * W * Q := by positivity
  nlinarith

/-- Drift term, abstract form. -/
private lemma dr_aux {Cdr Ce C1 C3 K E' E R M S a0 ϑ sk P Ve D Γ X Sf Dr : ℝ} (hCdr : 0 ≤ Cdr)
    (hCe : 0 ≤ Ce) (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3) (hK : 0 ≤ K) (hE' : 0 ≤ E') (hE : 0 ≤ E)
    (hER : E' * R = E) (hR : 1 ≤ R) (hM : 1 ≤ M) (hS : 0 ≤ S) (ha0 : 0 ≤ a0) (hϑ : 0 ≤ ϑ)
    (hsk : 0 ≤ sk) (hP : 0 ≤ P) (hΓ0 : 0 ≤ Γ) (hD : D ≤ (C1 + 1) * M * E * S)
    (hΓ : Γ ≤ C3 * R * a0) (hX : X ≤ K * (E' * P)) (hVe : Ve ≤ Ce * M * D)
    (hDr : Dr ≤ Cdr * M ^ 2 * R * ϑ * Ve + Cdr * M * R * Sf + Cdr * M * R * sk * X * Γ) :
    Dr ≤ (Cdr * Ce * (C1 + 1) + Cdr * K * C3) * M ^ 4 * E * R * (S * ϑ + a0 * sk * P)
      + Cdr * M * R * Sf := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hM4 : M ≤ M ^ 4 := by
    have : M ^ 1 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
    simpa using this
  have hV : Ve ≤ Ce * M * ((C1 + 1) * M * E * S) :=
    hVe.trans (mul_le_mul_of_nonneg_left hD (mul_nonneg hCe hM0))
  have hT1 : Cdr * M ^ 2 * R * ϑ * Ve ≤
      Cdr * Ce * (C1 + 1) * M ^ 4 * E * R * (S * ϑ) := by
    have h1 : Cdr * M ^ 2 * R * ϑ * Ve ≤ Cdr * M ^ 2 * R * ϑ * (Ce * M * ((C1 + 1) * M * E * S)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    exact h1.trans_eq (by ring)
  have hT3 : Cdr * M * R * sk * X * Γ ≤ Cdr * K * C3 * M ^ 4 * E * R * (a0 * sk * P) := by
    have h2 : X * Γ ≤ (K * (E' * P)) * (C3 * R * a0) := mul_le_mul hX hΓ hΓ0 (by positivity)
    have h3 : Cdr * M * R * sk * (X * Γ) ≤ Cdr * M * R * sk * ((K * (E' * P)) * (C3 * R * a0)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : Cdr * M * R * sk * ((K * (E' * P)) * (C3 * R * a0))
        = Cdr * K * C3 * M * E * R * (a0 * sk * P) := by
      rw [← hER]; ring
    have h5 : Cdr * K * C3 * M * E * R * (a0 * sk * P) ≤ Cdr * K * C3 * M ^ 4 * E * R * (a0 * sk * P) := by
      have : 0 ≤ Cdr * K * C3 * E * R * (a0 * sk * P) := by positivity
      nlinarith
    calc Cdr * M * R * sk * X * Γ = Cdr * M * R * sk * (X * Γ) := by ring
      _ ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := h5
  have hrest : 0 ≤ (Cdr * Ce * (C1 + 1) * (a0 * sk * P) + Cdr * K * C3 * (S * ϑ))
      * (M ^ 4 * E * R) := by positivity
  have hsum : (Cdr * Ce * (C1 + 1) + Cdr * K * C3) * M ^ 4 * E * R * (S * ϑ + a0 * sk * P)
      = Cdr * Ce * (C1 + 1) * M ^ 4 * E * R * (S * ϑ) + Cdr * K * C3 * M ^ 4 * E * R * (a0 * sk * P)
        + (Cdr * Ce * (C1 + 1) * (a0 * sk * P) + Cdr * K * C3 * (S * ϑ)) * (M ^ 4 * E * R) := by
    ring
  linarith

/-- Real bookkeeping for the trace, flattening and duality terms of the conclusion of
`t.dirichlet` (Section 15). -/
theorem assemble_flat_dual (d : ℕ) (hd : 3 ≤ d) {pp : ℝ} (hpp : (d : ℝ) < pp)
    (Cfl Cdu C1 C2 C3 : ℝ) (hCfl : 0 ≤ Cfl) (hCdu : 0 ≤ Cdu) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R M l k τ a0 aF Gn Fn D Γ rs e Tr Fl Du : ℝ},
      1 ≤ R → 1 ≤ M → 0 < l → 0 < τ → τ ≤ 1 → l ≤ R ^ (1 - τ / 4) → 0 ≤ k → 0 ≤ a0 → 0 ≤ aF →
      0 ≤ Gn → 0 ≤ Fn → D = Gn + R * Fn → rs = 4 * Real.sqrt d * R ^ (1 - τ / 8) →
      0 ≤ e → Real.sqrt e ≤ R ^ (-(τ / 4)) →
      Gn ≤ C1 * M * R ^ ((d : ℝ) / 2) * a0 → Fn ≤ R ^ ((d : ℝ) / 2) * aF →
      0 ≤ Γ → Γ ≤ C3 * R * a0 →
      Tr ≤ 2 * R ^ ((d : ℝ) / 2) * (C2 * R * (l / R) ^ (1 - (d : ℝ) / pp) * a0) →
      Fl ≤ Cfl * M ^ 2 * l * D + Cfl * Real.sqrt k * rs ^ ((d : ℝ) / 2) * Γ →
      Du ≤ Cdu * M ^ 2 * R * D * (Real.sqrt e + Real.sqrt (l / R) + Real.sqrt k * R ^ (-(τ / 8))) →
      Tr + Fl + Du ≤ C * M ^ 3 * R ^ ((d : ℝ) / 2) * R * (a0 + R * aF) *
        ((1 + Real.sqrt k) * R ^ (-(τ / 16)) + R ^ (-(τ * (1 - (d : ℝ) / pp) / 4))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpp0 : 0 < pp := by linarith
  have hθ0 : 0 ≤ 1 - (d : ℝ) / pp := by
    rw [sub_nonneg, div_le_one hpp0]; exact hpp.le
  have hK1n : 0 ≤ (4 * Real.sqrt d) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  refine ⟨2 * C2 + (Cfl * (C1 + 1) + Cfl * (4 * Real.sqrt d) ^ ((d : ℝ) / 2) * C3)
    + 2 * Cdu * (C1 + 1), by positivity, ?_⟩
  intro R M l k τ a0 aF Gn Fn D Γ rs e Tr Fl Du hR hM hl hτ hτ1 hlR hk ha0 haF hGn hFn hD hrs he
    hee hG hF hΓ0 hΓ hTr hFl hDu
  have hR0 : 0 < R := by linarith
  have hEn : 0 ≤ R ^ ((d : ℝ) / 2) := Real.rpow_nonneg hR0.le _
  have hPn : 0 ≤ R ^ (-(τ / 16)) := Real.rpow_nonneg hR0.le _
  have hTn : 0 ≤ R ^ (-(τ * (1 - (d : ℝ) / pp) / 4)) := Real.rpow_nonneg hR0.le _
  have hskn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have haS : a0 ≤ a0 + R * aF := le_add_of_nonneg_right (mul_nonneg hR0.le haF)
  have hSn : 0 ≤ a0 + R * aF := ha0.trans haS
  have hDle := D_le hR hM hC1 ha0 haF hD hEn hG hF
  have hDn : 0 ≤ D := by rw [hD]; positivity
  have hq : (l / R) ^ (1 - (d : ℝ) / pp) ≤ R ^ (-(τ * (1 - (d : ℝ) / pp) / 4)) := by
    calc (l / R) ^ (1 - (d : ℝ) / pp) ≤ (R ^ (-(τ / 4))) ^ (1 - (d : ℝ) / pp) :=
          Real.rpow_le_rpow (by positivity) (ratio_le hR hlR) hθ0
      _ = _ := by rw [← Real.rpow_mul hR0.le]; congr 1; ring
  have h1 := tr_aux hC2 hEn hR hM ha0 haS (by positivity) hq hTr
  have h2 := fl_aux hCfl hC1 hC3 hK1n hEn hR hM hPn hskn ha0 haS (l_le hR hτ hlR) hDn hDle
    hΓ0 hΓ (rs_pow_le (p := (d : ℝ) / 2) hR hτ (by linarith) d hrs) hFl
  have hA : Real.sqrt e + Real.sqrt (l / R) + Real.sqrt k * R ^ (-(τ / 8))
      ≤ 2 * ((1 + Real.sqrt k) * R ^ (-(τ / 16))) := by
    have a1 := sqrt_e_le hR hτ hee
    have a2 := sqrt_ratio_le hR hτ hlR
    have a3 : R ^ (-(τ / 8)) ≤ R ^ (-(τ / 16)) := rpow_neg_mono hR (by linarith)
    have a4 := mul_le_mul_of_nonneg_left a3 hskn
    linarith only [a1, a2, a4, mul_nonneg hskn hPn]
  have hA0 : 0 ≤ Real.sqrt e + Real.sqrt (l / R) + Real.sqrt k * R ^ (-(τ / 8)) := by
    have := Real.rpow_nonneg hR0.le (-(τ / 8)); positivity
  have h3 := du_aux hCdu hEn hR hM hSn hC1 hDle hA0 hA hDu
  have hW : 0 ≤ M ^ 3 * R ^ ((d : ℝ) / 2) * R * (a0 + R * aF) := by positivity
  have hQ : 0 ≤ (1 + Real.sqrt k) * R ^ (-(τ / 16)) := by positivity
  have := comb_aux (a := 2 * C2) (b := Cfl * (C1 + 1) + Cfl * (4 * Real.sqrt d) ^ ((d : ℝ) / 2) * C3)
    (c := 2 * Cdu * (C1 + 1)) (by positivity) (by positivity) (by positivity) hW hQ hTn h1
    (h2.trans_eq (by ring)) h3
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Real bookkeeping for the drift term (Section 15), without the density
source term `Sf`. -/
theorem assemble_drift (d : ℕ) (hd : 3 ≤ d) (Cdr Ce C1 C3 : ℝ) (hCdr : 0 ≤ Cdr) (hCe : 0 ≤ Ce)
    (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R M k τ a0 aF Gn Fn D Γ rs ϑ Ve Dr Sf : ℝ},
      1 ≤ R → 1 ≤ M → 0 < τ → τ ≤ 1 → 0 ≤ k → 0 ≤ a0 → 0 ≤ aF → 0 ≤ Gn → 0 ≤ Fn →
      D = Gn + R * Fn → rs = 4 * Real.sqrt d * R ^ (1 - τ / 8) → 0 ≤ ϑ → 0 ≤ Ve →
      Gn ≤ C1 * M * R ^ ((d : ℝ) / 2) * a0 → Fn ≤ R ^ ((d : ℝ) / 2) * aF →
      0 ≤ Γ → Γ ≤ C3 * R * a0 → Ve ≤ Ce * M * D →
      Dr ≤ Cdr * M ^ 2 * R * ϑ * Ve + Cdr * M * R * Sf +
        Cdr * M * R * Real.sqrt k * rs ^ ((d : ℝ) / 2 - 1) * Γ →
      Dr ≤ C * M ^ 4 * R ^ ((d : ℝ) / 2) * R * ((a0 + R * aF) * ϑ + a0 * Real.sqrt k * R ^ (-(τ / 16))) +
        Cdr * M * R * Sf := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 0 ≤ (4 * Real.sqrt d) ^ ((d : ℝ) / 2 - 1) := Real.rpow_nonneg (by positivity) _
  refine ⟨Cdr * Ce * (C1 + 1) + Cdr * (4 * Real.sqrt d) ^ ((d : ℝ) / 2 - 1) * C3, by positivity, ?_⟩
  intro R M k τ a0 aF Gn Fn D Γ rs ϑ Ve Dr Sf hR hM hτ hτ1 hk ha0 haF hGn hFn hD hrs hϑ hVe hG hF
    hΓ0 hΓ hVeD hDr
  have hR0 : 0 < R := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hEn : 0 ≤ R ^ ((d : ℝ) / 2) := Real.rpow_nonneg hR0.le _
  have hPn : 0 ≤ R ^ (-(τ / 16)) := Real.rpow_nonneg hR0.le _
  have hskn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have haS : a0 ≤ a0 + R * aF := le_add_of_nonneg_right (mul_nonneg hR0.le haF)
  have hSn : 0 ≤ a0 + R * aF := ha0.trans haS
  have hDle := D_le hR hM hC1 ha0 haF hD hEn hG hF
  have hER : R ^ ((d : ℝ) / 2 - 1) * R = R ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_sub_one hR0.ne']; field_simp
  have hX := rs_pow_le (p := (d : ℝ) / 2 - 1) hR hτ (by linarith) d hrs
  have hE' : 0 ≤ R ^ ((d : ℝ) / 2 - 1) := Real.rpow_nonneg hR0.le _
  have hX' : rs ^ ((d : ℝ) / 2 - 1) ≤ (4 * Real.sqrt d) ^ ((d : ℝ) / 2 - 1) *
      (R ^ ((d : ℝ) / 2 - 1) * R ^ (-(τ / 16))) := hX
  have := dr_aux hCdr hCe hC1 hC3 hK hE' hEn hER hR hM hSn ha0 hϑ hskn hPn hΓ0 hDle hΓ hX' hVeD hDr
  calc Dr ≤ _ := this
    _ = _ := by ring

end IsotropicDrift.Proofs.Dirichlet

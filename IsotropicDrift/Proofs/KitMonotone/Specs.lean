/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Proofs.KitMonotone.Order

/-!
# Monotonicity of the specifications of the kit in the constants (Section 8)

In every specification the constants `κ` enter in two ways only: through the standing assumptions
`κ.Standing p` (Section 8), which are antitone in `κ`, and through `κ.C` on the large side of an
upper bound. Hence each specification passes from `κ` to every `κ'` above `κ`.

The `mono_num` forms use the numerical order only, so they also allow the fixed bumps to change.
The Borel specification `FillBorelSpec` does not involve `κ`, so nothing is to be proved for it.
`KitSpec` identifies the bumps of the kit with those of `κ`, so it needs the full order.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ κ' : KitConstants d} {p : ConstructionParams d}

private theorem ofReal_mul_mono {a b : ℝ} (h : a ≤ b) (x : ℝ≥0∞) :
    ENNReal.ofReal a * x ≤ ENNReal.ofReal b * x :=
  mul_le_mul_left (ENNReal.ofReal_le_ofReal h) x

private theorem pow_C_le (h : κ.NumLE κ') (m : ℕ) : κ.C ^ m ≤ κ'.C ^ m :=
  pow_le_pow_left₀ (zero_le_one.trans κ.one_le_C) h.C_le m

private theorem two_rpow_C_le (h : κ.NumLE κ') (n : ℕ) :
    (2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2) ≤ (2 : ℝ) ^ (κ'.C * ((n : ℝ) + 10) ^ 2) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right h.C_le (sq_nonneg _))

/-- `LiftSpec` (p.clearing(i), Section 8) is monotone in the numerical order. -/
theorem LiftSpec.mono_num
    {lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d}
    (hs : LiftSpec κ p lift) (h : κ.NumLE κ') : LiftSpec κ' p lift := by
  intro hst n Bs hBs xs R k hc
  obtain ⟨hmain, hrest⟩ := hs (hst.anti_num h) n Bs hBs xs R k hc
  refine ⟨fun g hg => ?_, hrest⟩
  obtain ⟨hLp, hzero, hsupp, hweak, hest⟩ := hmain g hg
  exact ⟨hLp, hzero, hsupp, hweak,
    hest.trans (ofReal_mul_mono (mul_le_mul_of_nonneg_right h.C_le hc.1.le) _)⟩

/-- `LiftSpec` is monotone in the constants. -/
theorem LiftSpec.mono
    {lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d}
    (hs : LiftSpec κ p lift) (h : κ ≤ κ') : LiftSpec κ' p lift :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `ExtSpec` (p.extension, Section 8) is monotone in the numerical order. -/
theorem ExtSpec.mono_num {ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    (hs : ExtSpec κ p ext) (h : κ.NumLE κ') : ExtSpec κ' p ext := by
  intro hst n Bs hBs
  obtain ⟨hoff, hconst, hlin, hae, hcov, hglobal, hmixed, hlocal, hborel⟩ :=
    hs (hst.anti_num h) n Bs hBs
  refine ⟨hoff, hconst, hlin, hae, hcov, ?_, ?_, ?_, hborel⟩
  · intro q hq u
    obtain ⟨DT, h1, h2, h3, hgrad, hfun⟩ := hglobal q hq u
    exact ⟨DT, h1, h2, h3, hgrad.trans (ofReal_mul_mono h.C_le _),
      hfun.trans (ofReal_mul_mono h.C_le _)⟩
  · intro q hq hq2 u hu
    obtain ⟨DT, h1, h2, h3, h4, hgrad⟩ := hmixed q hq hq2 u hu
    exact ⟨DT, h1, h2, h3, h4, hgrad.trans (ofReal_mul_mono h.C_le _)⟩
  · intro x₀ R hR hsmall
    obtain ⟨hdep, hbound⟩ := hlocal x₀ R hR hsmall
    refine ⟨hdep, fun q hq u => ?_⟩
    obtain ⟨DT, h1, h2, h3, hgrad, hfun⟩ := hbound q hq u
    exact ⟨DT, h1, h2, h3, hgrad.trans (ofReal_mul_mono h.C_le _),
      hfun.trans (ofReal_mul_mono h.C_le _)⟩

/-- `ExtSpec` is monotone in the constants. -/
theorem ExtSpec.mono {ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    (hs : ExtSpec κ p ext) (h : κ ≤ κ') : ExtSpec κ' p ext :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `FillISpec` (p.fill(i), Section 8) is monotone in the numerical order. -/
theorem FillISpec.mono_num
    {Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    {Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d}
    (hs : FillISpec κ p Φf Lf Lsf) (h : κ.NumLE κ') : FillISpec κ' p Φf Lf Lsf := by
  intro hst n I Ω hI
  obtain ⟨ha, hb1, hb2, hb3, hc, hrest⟩ := hs (hst.anti_num h) n I Ω hI
  refine ⟨ha, hb1, hb2, hb3, fun t ht Y hY hYt => ?_, hrest⟩
  exact (hc t ht Y hY hYt).trans (ofReal_mul_mono (pow_C_le h _) _)

/-- `FillISpec` is monotone in the constants. -/
theorem FillISpec.mono
    {Φf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    {Lf Lsf : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d}
    (hs : FillISpec κ p Φf Lf Lsf) (h : κ ≤ κ') : FillISpec κ' p Φf Lf Lsf :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `FillIISpec` (p.fill(ii), Section 8) is monotone in the numerical order. -/
theorem FillIISpec.mono_num
    {ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    (hs : FillIISpec κ p ΦD) (h : κ.NumLE κ') : FillIISpec κ' p ΦD := by
  intro hst n I D hD
  obtain ⟨hlin, hcov, hcomp, hmain⟩ := hs (hst.anti_num h) n I D hD
  refine ⟨hlin, hcov, hcomp, fun w hw => ?_⟩
  obtain ⟨DΦ, h1, h2, h3, h4, h5, ha, hb1, hb2, hc, hd⟩ := hmain w hw
  refine ⟨DΦ, h1, h2, h3, h4, h5, ha.trans (ofReal_mul_mono (pow_C_le h _) _), hb1, hb2,
    fun hwhole hpos => ?_, hd⟩
  obtain ⟨hhull, hsup⟩ := hc hwhole hpos
  exact ⟨hhull, hsup.trans (ofReal_mul_mono h.C_le _)⟩

/-- `FillIISpec` is monotone in the constants. -/
theorem FillIISpec.mono
    {ΦD : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ}
    (hs : FillIISpec κ p ΦD) (h : κ ≤ κ') : FillIISpec κ' p ΦD :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- The conclusions (i)–(iii) of p.sweep (Section 8) are monotone in the numerical order. -/
theorem SweepConcl.mono_num {n : ℕ} {Us : Set (Label d)} {x₀ : PDE.Vec d} {ρ : ℝ}
    {dom : SweepDomain} {VA : Set (PDE.Vec d)} {J : PDE.Vec d → PDE.Vec d}
    {Q Θ : PDE.Vec d → PDE.Mat d} (hs : SweepConcl κ n Us x₀ ρ dom VA J Q Θ) (hρ : 0 ≤ ρ)
    (h : κ.NumLE κ') : SweepConcl κ' n Us x₀ ρ dom VA J Q Θ := by
  obtain ⟨DQ, DΘ, hQ, hQskew, hΘ, hΘskew, hdiv, hout, hsupp, hoff, hcomp, hnorm, hint, hsup⟩ := hs
  refine ⟨DQ, DΘ, hQ, hQskew, hΘ, hΘskew, hdiv, hout, hsupp, hoff, hcomp,
    fun q hq x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hnorm q hq x hx).trans (ofReal_mul_mono (two_rpow_C_le h n) _)
  · exact (hint x hx).trans (mul_le_mul_of_nonneg_right h.C_le
      (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (Real.sqrt_nonneg _)))
  · exact (hsup x hx).trans (ofReal_mul_mono
      (mul_le_mul_of_nonneg_right (two_rpow_C_le h n) (Real.rpow_nonneg hρ _)) _)

/-- `SweepSpec` (p.sweep, Section 8) is monotone in the numerical order. -/
theorem SweepSpec.mono_num
    {SQ SΘ : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ → SweepDomain → Set (PDE.Vec d) →
      (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d}
    (hs : SweepSpec κ p SQ SΘ) (h : κ.NumLE κ') : SweepSpec κ' p SQ SΘ := by
  intro hst n
  obtain ⟨hmain, hborel⟩ := hs (hst.anti_num h) n
  refine ⟨fun Us Vs hUV x₀ ρ dom VA => ?_, hborel⟩
  obtain ⟨hconcl, hrest⟩ := hmain Us Vs hUV x₀ ρ dom VA
  exact ⟨fun J hJ => (hconcl J hJ).mono_num hJ.1.1.le h, hrest⟩

/-- `SweepSpec` is monotone in the constants. -/
theorem SweepSpec.mono
    {SQ SΘ : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ → SweepDomain → Set (PDE.Vec d) →
      (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d}
    (hs : SweepSpec κ p SQ SΘ) (h : κ ≤ κ') : SweepSpec κ' p SQ SΘ :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `FlatSpec` (l.flattening(ii), Section 8) is monotone in the numerical order. -/
theorem FlatSpec.mono_num
    {qhat : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
      (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d}
    (hs : FlatSpec κ qhat) (h : κ.NumLE κ') : FlatSpec κ' qhat := by
  intro Ω Ls ζ hF
  obtain ⟨hmain, hrest⟩ := hs Ω Ls ζ hF
  refine ⟨fun q f hqf => ?_, hrest⟩
  obtain ⟨hLp, hR, hest⟩ := hmain q f hqf
  exact ⟨hLp, hR, fun E' hE hsub hsat =>
    (hest E' hE hsub hsat).trans (ofReal_mul_mono h.C_le _)⟩

/-- `FlatSpec` is monotone in the constants. -/
theorem FlatSpec.mono
    {qhat : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
      (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d}
    (hs : FlatSpec κ qhat) (h : κ ≤ κ') : FlatSpec κ' qhat :=
  hs.mono_num (KitConstants.numLE_of_le h)

/-- `KitSpec` is monotone in the constants; the order keeps the bumps. -/
theorem KitSpec.mono {kit : Kit d} (hs : KitSpec κ p kit) (h : κ ≤ κ') : KitSpec κ' p kit := by
  obtain ⟨hlift, hext, hfillI, hfillII, hborel, hsweep, hflat, hΦ, hπ⟩ := hs
  exact ⟨hlift.mono h, hext.mono h, hfillI.mono h, hfillII.mono h, hborel, hsweep.mono h,
    hflat.mono h, hΦ.trans (KitConstants.le_iff.1 h).mollifier_eq,
    hπ.trans (KitConstants.le_iff.1 h).partition_eq⟩

end IsotropicDrift.Construction

end

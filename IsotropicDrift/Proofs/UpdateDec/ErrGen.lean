/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Multipliers
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
public import IsotropicDrift.Proofs.UpdateDec.FamilyLp
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import IsotropicDrift.Proofs.UpdateBoundsA.Facts

/-!
# `hdec`: the errors of one generation in `L^{2d}` of a cube

`p.update`, Step 7 (Section 11). The error `ℰ_{g,D}` of the passing hole `D` of the generation step `g`
vanishes off `B_{1.65 r_D}(x_D)`; the carriers of different holes are disjoint, and a hole whose
error ball meets the cube `W` lies in the `2r`-neighbourhood `W^+` (`r_D ≤ r/4`). Hence the
supremum `decGen` of the norms of the errors of one generation has
`∫_W decGen^{2d} ≤ K^{2d} ∫_{W^+} |Δb|^{2d}` if `‖ℰ_D‖_{L^{2d}} ≤ K ‖Δb‖_{L^{2d}(D)}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {p : ConstructionParams d} {dat : UpdateData d} {n : ℕ}
  {Pm : Set (Vec d)} {st : State d} {ω : Realization d}

/-- The supremum of the norms of the errors `ℰ_{g,D}` over the passing holes of generation step `g`. -/
@[expose] noncomputable def decGen (p : ConstructionParams d) (dat : UpdateData d) (n : ℕ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (g : ℕ) (y : Vec d) : ℝ≥0∞ :=
  ⨆ D : ↥(passSet p n Pm st ω g), ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y))

/-- A hole whose error ball meets the cube `W` lies in the `2r`-neighbourhood of `W`. -/
theorem dec_ball_cube {c y z x : Vec d} {R T r : ℝ} (hR : R ≤ r / 4)
    (hy : y ∈ eBall c (1.65 * R)) (hyQ : y ∈ cube x T) (hz : z ∈ eBall c (1.01 * R)) :
    z ∈ cube x (T + 4 * r) := by
  have hy' : vecEuclideanNorm (y - c) < 1.65 * R := hy
  have hz' : vecEuclideanNorm (z - c) < 1.01 * R := hz
  have h1 : vecEuclideanNorm (z - y) ≤ vecEuclideanNorm (z - c) + vecEuclideanNorm (y - c) := by
    have := vecEuclideanNorm_add_le (z - c) (c - y)
    rw [vecEuclideanNorm_sub_comm c y] at this
    rwa [show z - c + (c - y) = z - y by abel] at this
  intro i _
  have h2 := abs_apply_le_vecEuclideanNorm (z - y) i
  have h3 : |z i - y i| ≤ vecEuclideanNorm (z - y) := by simpa using h2
  have h4 := abs_le.mp (h3.trans h1 |>.trans (by linarith only [hy', hz', hR, vecEuclideanNorm_nonneg (y - c)] :
    vecEuclideanNorm (z - c) + vecEuclideanNorm (y - c) ≤ 2 * r))
  obtain ⟨hl, hu⟩ := hyQ i (mem_univ i)
  constructor <;> linarith only [h4.1, h4.2, hl, hu]

/-- **The errors of one generation** (Section 11): `∫_W decGen^{2d} ≤ K^{2d} ∫_{W^+} |Δb|^{2d}`. -/
theorem dec_gen_lintegral (hG : UpdResGeom p n st)
    (hrad : ∀ D ∈ holes p st.labels, D.rootRadius ≤ p.S.r n / 4) {g : ℕ} {Kc : ℝ}
    (hd : 0 < d)
    (hEm : ∀ D ∈ passSet p n Pm st ω g,
      AEMeasurable (fun y => vecEuclideanNorm ((dat.nl g D).E y)) volume)
    (hEsupp : ∀ D ∈ passSet p n Pm st ω g, ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.rootCenter (1.65 * D.rootRadius) → (dat.nl g D).E y = 0)
    (hEnorm : ∀ D ∈ passSet p n Pm st ω g,
      ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D).E y)) ^ ((2 * d : ℕ) : ℝ) ≤
        ENNReal.ofReal Kc ^ ((2 * d : ℕ) : ℝ) *
          ∫⁻ y in D.carrier, ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ))
    (x : Vec d) (T : ℝ) :
    ∫⁻ y in cube x T, decGen p dat n Pm st ω g y ^ ((2 * d : ℕ) : ℝ) ≤
      ENNReal.ofReal Kc ^ ((2 * d : ℕ) : ℝ) *
        ∫⁻ y in cube x (T + 4 * p.S.r n),
          ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hd
  have : Countable ↥(passSet p n Pm st ω g) :=
    (hG.countable_holes.mono (passSet_subset_holes g)).to_subtype
  have hsupp : ∀ D : ↥(passSet p n Pm st ω g), ∀ᵐ y ∂(volume : Measure (Vec d)),
      y ∉ eBall D.1.rootCenter (1.65 * D.1.rootRadius) →
        ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y)) = 0 := fun D => by
    filter_upwards [hEsupp D.1 D.2] with y hy hyA
    rw [hy hyA, vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero]
  have hgeom : ∀ D : ↥(passSet p n Pm st ω g),
      (eBall D.1.rootCenter (1.65 * D.1.rootRadius) ∩ cube x T).Nonempty →
        D.1.carrier ⊆ cube x (T + 4 * p.S.r n) := by
    intro D ⟨y, hyA, hyQ⟩ z hz
    obtain ⟨-, -, -, -, hDB, -⟩ := hG.hole D.1 (passSet_subset_holes g D.2)
    exact dec_ball_cube (hrad D.1 (passSet_subset_holes g D.2)) hyA hyQ (hDB hz)
  have hdisj : Pairwise (Function.onFun Disjoint fun D : ↥(passSet p n Pm st ω g) => D.1.carrier) := by
    intro D D' hne
    exact hG.disjoint D.1 (passSet_subset_holes g D.2) D'.1 (passSet_subset_holes g D'.2)
      (fun h => hne (Subtype.ext h))
  have hem : ∀ D : ↥(passSet p n Pm st ω g), AEMeasurable
      (fun y => ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y))) volume :=
    fun D => (hEm D.1 D.2).ennreal_ofReal
  have hnorm : ∀ D : ↥(passSet p n Pm st ω g),
      ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y)) ^ ((2 * d : ℕ) : ℝ) ≤
        ENNReal.ofReal Kc ^ ((2 * d : ℕ) : ℝ) *
          ∫⁻ y in D.1.carrier,
            ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)) ^ ((2 * d : ℕ) : ℝ) :=
    fun D => hEnorm D.1 D.2
  have hmeas : ∀ D : ↥(passSet p n Pm st ω g), MeasurableSet D.1.carrier :=
    fun D => (hG.hole D.1 (passSet_subset_holes g D.2)).1.measurableSet
  have key := dec_family_lintegral (μ := volume) (ι := ↥(passSet p n Pm st ω g)) hq
    (fun D y => ENNReal.ofReal (vecEuclideanNorm ((dat.nl g D.1).E y)))
    (fun y => ENNReal.ofReal (vecEuclideanNorm (deltaB p n ω y)))
    (fun D => eBall D.1.rootCenter (1.65 * D.1.rootRadius)) (fun D => D.1.carrier)
    (cube x T) (cube x (T + 4 * p.S.r n)) (ENNReal.ofReal Kc)
    (DriftLimit.isOpen_cube x T).measurableSet (DriftLimit.isOpen_cube x _).measurableSet
    hem hsupp hnorm hgeom hmeas hdisj
  exact key

end IsotropicDrift.Construction

end

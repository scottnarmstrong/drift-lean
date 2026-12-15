/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Proofs.Extension.ExteriorIntegrals
import IsotropicDrift.Proofs.Extension.KernelMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local integrals of the extended field

For a Sobolev datum, the exterior contributes its original local integral
and the interior contributes the jointly measurable kernel quotient.
The frontier has zero measure.
-/

public section

open MeasureTheory hiding extend
open PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.ExtensionCore Foundations.Extension

variable {d : ℕ} {A : Type*} [MeasurableSpace A]

private theorem extend_integral_split {Bs : Set (Label d)} {u : Vec d → ℝ}
    (hwall : volume (frontier (obstacleSet Bs)) = 0)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hT : IntegrableOn (extend Bs u) S) :
    (∫ x in S, extend Bs u x) =
      (∫ x in S ∩ (obstacleSet Bs)ᶜ, u x) +
      ∫ x in S ∩ interior (obstacleSet Bs), extend Bs u x := by
  let K := obstacleSet Bs
  have hE : IsOpen Kᶜ := isClosed_closure.isOpen_compl
  have hI : MeasurableSet (interior K) := isOpen_interior.measurableSet
  have hAE : S =ᵐ[(volume : Measure (Vec d))] (S ∩ Kᶜ) ∪ (S ∩ interior K) := by
    filter_upwards [compl_mem_ae_iff.mpr hwall] with x hx
    exact propext ⟨fun h => by
      by_cases hK : x ∈ K
      · exact Or.inr ⟨h, by by_contra hi; exact hx ⟨subset_closure hK, hi⟩⟩
      · exact Or.inl ⟨h, hK⟩,
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (S ∩ Kᶜ) (S ∩ interior K) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 (interior_subset h₂.2)
  rw [setIntegral_congr_set hAE, setIntegral_union hdisj (hS.inter hI)
    (hT.mono_set inter_subset_left) (hT.mono_set inter_subset_left)]
  congr 1
  exact setIntegral_congr_fun (hS.inter hE.measurableSet) fun _ hx => extend_eq Bs u hx.2

private theorem interior_extend_eq_ratio (Bs : Set (Label d)) (u : Vec d → ℝ) (x : Vec d) :
    (interior (obstacleSet Bs)).indicator (extend Bs u) x =
      (interior (obstacleSet Bs)).indicator
        (fun w => ∫ y in (obstacleSet Bs)ᶜ,
          exteriorWeight (obstacleSet Bs)ᶜ cutoff w y * u y) x /
        (interior (obstacleSet Bs)).indicator
          (fun w => ∫ y in (obstacleSet Bs)ᶜ,
            exteriorWeight (obstacleSet Bs)ᶜ cutoff w y * (1 : ℝ)) x := by
  by_cases hx : x ∈ interior (obstacleSet Bs)
  · have hx' : x ∉ closure (obstacleSet Bs)ᶜ := by
      rwa [closure_compl, notMem_compl_iff]
    simp only [indicator_of_mem hx, extend, exteriorFill, ite_eq_right hx', mul_one, exteriorMass]
  · simp only [indicator_of_notMem hx, zero_div]

/-- Local integrals of the normalized cutoff extension are measurable in
the configuration counts and local integrals of the input. -/
theorem measurable_integral_extend {B : A → Set (Label d)}
    (hB : Measurable[inferInstance, ballsSigma] B)
    (hne : ∀ a, (obstacleSet (B a))ᶜ.Nonempty)
    (hwall : ∀ a, volume (frontier (obstacleSet (B a))) = 0)
    {u : A → Vec d → ℝ}
    (hread : ∀ S : BoundedBorel (univ : Set (Vec d)), Measurable fun a => ∫ x in S.val, u a x)
    (hdata : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ))
    (hExt : ∀ a (S : BoundedBorel (univ : Set (Vec d))),
      IntegrableOn (extend (B a) (u a)) S.val)
    (S : BoundedBorel (univ : Set (Vec d))) :
    Measurable fun a => ∫ x in S.val, extend (B a) (u a) x := by
  let E (a : A) := (obstacleSet (B a))ᶜ
  let I (a : A) := interior (obstacleSet (B a))
  let G (z : A × Vec d) := (I z.1).indicator (extend (B z.1) (u z.1)) z.2
  have hreadE := measurable_integral_exterior hB hread hdata
  have hOne (W : BoundedBorel (univ : Set (Vec d))) :
      Measurable fun a => ∫ x in W.val, (fun _ : A => fun _ : Vec d => (1 : ℝ)) a x := measurable_const
  have hOneI (a : A) (W : BoundedBorel (univ : Set (Vec d))) :
      IntegrableOn (fun _ : Vec d => (1 : ℝ)) (W.val ∩ E a) :=
    (integrableOn_const W.property.2.1.measure_lt_top.ne).mono_set inter_subset_left
  have hnum := measurable_interior_kernel_integral hB hne hreadE hdata
  have hden := measurable_interior_kernel_integral hB hne
    (measurable_integral_exterior hB hOne hOneI) hOneI
  have hG : Measurable G := by
    unfold G I
    simp_rw [interior_extend_eq_ratio]
    exact hnum.div hden
  have hG_S : Measurable (fun a => ∫ x in S.val, G (a, x)) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have he (a : A) : (∫ x in S.val, extend (B a) (u a) x) =
      (∫ x in S.val ∩ E a, u a x) + ∫ x in S.val, G (a, x) := by
    rw [extend_integral_split (hwall a) S.property.1 (hExt a S)]
    change _ = _ + ∫ x in S.val, (I a).indicator (extend (B a) (u a)) x
    rw [integral_indicator isOpen_interior.measurableSet,
      Measure.restrict_restrict isOpen_interior.measurableSet, inter_comm _ S.val]
  simp_rw [he]
  exact (hreadE S).add hG_S

/-- The Borel clause of `ExtSpec` for the normalized cutoff extension, given
the ambient value integrability from clause (i). -/
theorem extend_borel_in_sobolev_data (hd : 3 ≤ d) {p : ConstructionParams d} {n : ℕ}
    (hne : ∀ Bs, IsFixedObstacleBalls p n Bs → (obstacleSet Bs)ᶜ.Nonempty)
    (hwall : ∀ Bs, IsFixedObstacleBalls p n Bs → volume (frontier (obstacleSet Bs)) = 0)
    (hmem : ∀ Bs, IsFixedObstacleBalls p n Bs → ∀ q ∈ extExponents d,
      ∀ u : W1pFunction (obstacleSet Bs)ᶜ q, MemLp (extend Bs u) q volume) :
    IsBorelIn (ι := Unit) (MeasurableSpace.prod ballsSigma (fieldsSigma Unit))
      {a | IsFixedObstacleBalls p n a.1 ∧ ∃ q ∈ extExponents d,
        ∃ u : W1pFunction (obstacleSet a.1)ᶜ q, (fun x => a.2 x ()) = u.toFun}
      (fun a x _ => extend a.1 (fun y => a.2 y ()) x) := by
  let m : MeasurableSpace (Set (Label d) × (Vec d → Unit → ℝ)) :=
    MeasurableSpace.prod ballsSigma (fieldsSigma Unit)
  let D := {a : Set (Label d) × (Vec d → Unit → ℝ) |
    IsFixedObstacleBalls p n a.1 ∧ ∃ q ∈ extExponents d,
      ∃ u : W1pFunction (obstacleSet a.1)ᶜ q, (fun x => a.2 x ()) = u.toFun}
  let : MeasurableSpace D := m.comap Subtype.val
  let B (a : D) := a.val.1
  let u (a : D) (x : Vec d) := a.val.2 x ()
  change Measurable (fun a : D => localIntegrals (univ : Set (Vec d))
    (fun x (_ : Unit) => extend (B a) (u a) x))
  have hv : Measurable[inferInstance, m] (Subtype.val : D → _) := measurable_subtype_coe
  have hB : Measurable[inferInstance, ballsSigma] B := measurable_fst.comp hv
  have hvu : Measurable[inferInstance, fieldsSigma Unit] (fun a : D => a.val.2) :=
    measurable_snd.comp hv
  have hread (S : BoundedBorel (univ : Set (Vec d))) :
      Measurable fun a : D => ∫ x in S.val, u a x := by
    have hL : Measurable[fieldsSigma Unit, inferInstance]
        (localIntegrals (univ : Set (Vec d)) (ι := Unit)) := comap_measurable _
    exact (measurable_pi_apply ()).comp ((measurable_pi_apply S).comp (hL.comp hvu))
  have hq₁ (q : ℝ≥0∞) (hq : q ∈ extExponents d) : 1 ≤ q := by
    simp only [extExponents, mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · exact_mod_cast (show 1 ≤ 2 * d by omega)
    · exact_mod_cast (show 1 ≤ 4 * d by omega)
  have hdata (a : D) (S : BoundedBorel (univ : Set (Vec d))) :
      IntegrableOn (u a) (S.val ∩ (obstacleSet (B a))ᶜ) := by
    obtain ⟨_, q, hq, v, he⟩ := a.property
    change u a = v.toFun at he
    rw [he]
    let : IsFiniteMeasure (volume.restrict (S.val ∩ (obstacleSet (B a))ᶜ)) :=
      isFiniteMeasure_restrict.mpr
        (ne_top_of_le_ne_top S.property.2.1.measure_lt_top.ne (measure_mono inter_subset_left))
    exact (v.memLp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable (hq₁ q hq)
  have hExt (a : D) (S : BoundedBorel (univ : Set (Vec d))) :
      IntegrableOn (extend (B a) (u a)) S.val := by
    obtain ⟨hF, q, hq, v, he⟩ := a.property
    change u a = v.toFun at he
    rw [he]
    let : IsFiniteMeasure (volume.restrict S.val) :=
      isFiniteMeasure_restrict.mpr S.property.2.1.measure_lt_top.ne
    exact ((hmem (B a) hF q hq v).restrict S.val).integrable (hq₁ q hq)
  refine Measurable.of_eval fun S => Measurable.of_eval fun _ => ?_
  exact measurable_integral_extend hB (fun a => hne _ a.property.1)
    (fun a => hwall _ a.property.1) hread hdata hExt S

end IsotropicDrift.Construction

end

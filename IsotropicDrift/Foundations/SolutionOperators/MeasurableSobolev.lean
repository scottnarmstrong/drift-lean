/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SolutionOperators.SobolevGraph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.GraphRepresentative
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Jointly measurable Sobolev data and their observations

A jointly measurable scalar field gives a Borel map into scalar L². The
injection of the Sobolev graph into its value component is a Borel embedding.
For Sobolev data, joint measurability of the value therefore suffices.
-/

public section

open PDE MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace IsotropicDrift.Foundations.SolutionOperators

open RoughDrift

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {U : Set (Vec d)}

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private theorem measurable_scalarLp {g : Ω → Vec d → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg₂ : ∀ ω, MemL2On U (g ω)) :
    @Measurable Ω (ScalarLp U 2) _ (borel _) (fun ω => (hg₂ ω).toLp (g ω)) := by
  let L := ScalarLp U 2
  let B : Set (Set L) := {s | ∃ x : L, ∃ r : ℝ, s = Metric.ball x r}
  have hB : IsTopologicalBasis B := isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨x, r, rfl⟩; exact Metric.isOpen_ball)
    (by
      intro x s hx hs
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩)
  rw [hB.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨x, r, rfl⟩
  have hd : Measurable fun ω => dist ((hg₂ ω).toLp (g ω)) x := by
    have hsub : Measurable (Function.uncurry fun ω => g ω - (x : Vec d → ℝ)) := by
      exact hg.sub ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)
    have heq (ω : Ω) : dist ((hg₂ ω).toLp (g ω)) x =
        (eLpNorm (g ω - (x : Vec d → ℝ)) 2 (volumeOn U)).toReal := by
      have hx := Lp.edist_toLp_toLp (g ω) x (hg₂ ω) (Lp.memLp x)
      rw [Lp.toLp_coeFn] at hx
      rw [Lp.dist_edist, hx]
    simp only [heq]
    exact (IsotropicDrift.DriftLimit.measurable_eLpNorm_sections hsub _ (by norm_num)
      (by norm_num)).ennreal_toReal
  exact measurableSet_lt hd measurable_const

private theorem sobolevClass_rep (z : H1HilbertGraph U) :
    sobolevClass z.toH1Graph.toH1Function = z := by
  rw [sobolevClass, H1Graph.toW1pGraph_toH1Function, H1HilbertGraph.ofH1Graph_toH1Graph]

private theorem sobolev_value_injective (hU : IsOpen U) :
    Function.Injective (H1HilbertGraph.valueCLM (U := U)) := by
  intro a b hab
  let u := a.toH1Graph.toH1Function
  let v := b.toH1Graph.toH1Function
  have hau : sobolevClass u = a := sobolevClass_rep a
  have hbv : sobolevClass v = b := sobolevClass_rep b
  rw [← hau, ← hbv, H1HilbertGraph.valueCLM_apply, H1HilbertGraph.valueCLM_apply] at hab
  have hval : u.toFun =ᵐ[volumeOn U] v.toFun :=
    (coeFn_sobolevClass_value u).symm.trans (hab ▸ coeFn_sobolevClass_value v)
  have hgrad := grad_ae_eq_of_ae_eq hU u v hval
  rw [← hau, ← hbv]
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext hab
  apply Lp.ext
  filter_upwards [coeFn_sobolevClass_gradient u, coeFn_sobolevClass_gradient v, hgrad]
    with x hu hv hx
  change (sobolevClass u).gradient x = (sobolevClass v).gradient x
  rw [hu, hv]
  exact congrArg Vec.toHilbertVec hx

/-- The Sobolev class depends measurably on jointly measurable values. -/
theorem measurable_sobolevClass (hU : IsOpen U) (g : Ω → H1Function U)
    (hg : Measurable fun p : Ω × Vec d => (g p.1).toFun p.2) :
    @Measurable Ω (H1HilbertGraph U) _ (borel _) (fun ω => sobolevClass (g ω)) := by
  let : MeasurableSpace (ScalarLp U 2) := borel _
  let : BorelSpace (ScalarLp U 2) := ⟨rfl⟩
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  let : SecondCountableTopology (H1HilbertAmbient U) := inferInstance
  let : SecondCountableTopology (H1HilbertGraph U) :=
    inferInstanceAs (SecondCountableTopology ↥(h1HilbertSubmodule U))
  let : PolishSpace (H1HilbertGraph U) := inferInstance
  apply (H1HilbertGraph.valueCLM.continuous.measurableEmbedding
    (sobolev_value_injective hU)).measurable_comp_iff.mp
  change Measurable (fun ω => H1HilbertGraph.valueCLM (sobolevClass (g ω)))
  simp only [H1HilbertGraph.valueCLM_apply, sobolevClass_value]
  exact measurable_scalarLp hg fun ω => (g ω).memL2

/-- Pairings of a Borel Sobolev class with a fixed L² test are measurable,
both for the value and for each coordinate of the weak gradient. -/
theorem measurable_sobolev_observations (u : Ω → H1Function U)
    (hu : @Measurable Ω (H1HilbertGraph U) _ (borel _) (fun ω => sobolevClass (u ω)))
    {φ : Vec d → ℝ} (hφ : MemL2On U φ) :
    (Measurable fun ω => ∫ x in U, φ x * (u ω).toFun x) ∧
      ∀ i : Fin d, Measurable fun ω => ∫ x in U, φ x * (u ω).grad x i := by
  let : MeasurableSpace (H1HilbertGraph U) := borel _
  let : BorelSpace (H1HilbertGraph U) := ⟨rfl⟩
  let L := innerSL ℝ (hφ.toLp φ)
  constructor
  · have hm := ((L.comp H1HilbertGraph.valueCLM).continuous.measurable).comp hu
    convert hm using 1
    funext ω
    change _ = ⟪hφ.toLp φ, (sobolevClass (u ω)).value⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp, coeFn_sobolevClass_value (u ω)] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  · intro i
    let P := PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d => ℝ) i
    let Q := P.compLpL 2 (volumeOn U)
    have hm := ((L.comp (Q.comp H1HilbertGraph.gradientCLM)).continuous.measurable).comp hu
    convert hm using 1
    funext ω
    change _ = ⟪hφ.toLp φ, Q (sobolevClass (u ω)).gradient⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ.coeFn_toLp, coeFn_sobolevClass_gradient (u ω),
      P.coeFn_compLpL (sobolevClass (u ω)).gradient] with x hx hy hz
    rw [hx, hz, hy]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl

end

end IsotropicDrift.Foundations.SolutionOperators

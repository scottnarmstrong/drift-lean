/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundHomotopyDivergence
public import IsotropicDrift.Foundations.Bogovskii.PointwiseRayKernel
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The pointwise continuous representative of the round homotopy

For the Bogovskiĭ operators and Section 4 of an earlier version. Smooth input has a pointwise kernel
formula. The uniform (L^q) evaluation bound passes continuity to
rough fields without changing values at any observation point.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private noncomputable def scalarRayValue {d : ℕ} (c : Vec d) (R : ℝ)
    (θ f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  ∫ z in euclideanBall c R, roundHomotopyKernel θ x z i * f z

private theorem scalarRayValue_congr_ae {d : ℕ} (c : Vec d) (R : ℝ)
    (θ : Vec d → ℝ) (i : Fin d) {f g : Vec d → ℝ}
    (h : f =ᵐ[volumeOn (euclideanBall c R)] g) :
    scalarRayValue c R θ f i = scalarRayValue c R θ g i := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

private theorem scalarRayValue_eq_smooth {d : ℕ} (hd : 2 ≤ d) (c : Vec d) (R : ℝ)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (i : Fin d) (φ : WeakTestFunction (euclideanBall c R)) :
    scalarRayValue c R θ φ.toFun i = fun x => weightedAffineCurrent (fun s => 1 - s) φ.toFun θ x i := by
  funext x
  rw [weightedAffineCurrent_eq_integral_roundHomotopyKernel hd φ.contDiff φ.hasCompactSupport hθ hθc]
  unfold scalarRayValue
  have he : (∫ z in euclideanBall c R, φ z * roundHomotopyKernel θ x z i) =
      ∫ z, φ z * roundHomotopyKernel θ x z i :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), zero_mul])
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

private theorem continuous_scalarRayValue {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) (i : Fin d)
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall c R))) :
    Continuous (scalarRayValue c R θ f i) := by
  let U := euclideanBall c R
  let p := ENNReal.ofReal q
  have hq₂ := (show (2 : ℝ) ≤ d by exact_mod_cast hd).trans_lt hq
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let D := isOpenBoundedConvexDomain_euclideanBall c hR
  let F := hf.toLp f
  obtain ⟨A, hA, hEval⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
  let E (g : ScalarLp U p) := scalarRayValue c R θ (⇑g) i
  have hθz (x : Vec d) (hx : x ∉ U) : θ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hθs h))
  have hzero (g : ScalarLp U p) (x : Vec d) (hx : x ∉ U) : E g x = 0 := by
    unfold E scalarRayValue
    rw [setIntegral_congr_fun D.isOpen.measurableSet (g := fun _ => 0) (fun z hz => by
      dsimp only
      rw [roundHomotopyKernel_eq_zero_of_notMem_ball hR hθz hx hz, Pi.zero_apply, zero_mul]),
      integral_zero]
  have hLip (g g' : ScalarLp U p) (x : Vec d) : dist (E g x) (E g' x) ≤ A.toReal * dist g g' := by
    by_cases hx : x ∈ U
    · have h := (hEval x hx (Lp.memLp (g - g'))).2
      have he : E (g - g') x = E g x - E g' x := by
        have hg := (hEval x hx (Lp.memLp g)).1
        have hg' := (hEval x hx (Lp.memLp g')).1
        unfold E scalarRayValue
        rw [← integral_sub hg hg']
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub g g'] with z hz
        rw [hz, Pi.sub_apply, mul_sub]
      have hn : eLpNorm (g - g') p (volumeOn U) = eLpNorm (⇑g - ⇑g') p (volumeOn U) :=
        eLpNorm_congr_ae (Lp.coeFn_sub g g')
      change ‖E (g - g') x‖ₑ ≤ _ at h
      rw [he, hn] at h
      have H := ENNReal.toReal_mono (ENNReal.mul_ne_top hA
        (by rw [← hn]; exact Lp.eLpNorm_ne_top _)) h
      rwa [toReal_enorm, ENNReal.toReal_mul, ← Lp.dist_def, ← dist_eq_norm] at H
    · rw [hzero g x hx, hzero g' x hx, dist_self]
      positivity
  have hDense := denseRange_weakTest_toScalarLp (p := p) D.isOpen
    D.isSobolevRegularDomain.volume_lt_top.ne ENNReal.ofReal_ne_top
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hDense F)
  choose φ hφ using hv
  have hcont (n : ℕ) : Continuous (E (v n)) := by
    rw [← hφ n]
    change Continuous (scalarRayValue c R θ (⇑((φ n).toScalarLp p)) i)
    rw [scalarRayValue_congr_ae c R θ i ((φ n).coeFn_toScalarLp p),
      scalarRayValue_eq_smooth hd c R hθ hθc i]
    have ha : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
    exact (contDiff_weightedAffineCurrent_apply ha.measurable
      (ha.continuousOn.intervalIntegrable_of_Icc zero_le_one).1
      (φ n).contDiff (φ n).hasCompactSupport hθ hθc i).continuous
  have hdist : Tendsto (fun n => A.toReal * dist (v n) F) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp ht)
  have hu : TendstoUniformly (fun n => E (v n)) (E F) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hdist.eventually_lt_const hε] with n hn x
    exact (dist_comm _ _).le.trans_lt ((hLip _ _ x).trans_lt hn)
  have h := hu.continuous (Eventually.of_forall hcont).frequently
  have hE : E F = scalarRayValue c R θ f i := scalarRayValue_congr_ae c R θ i hf.coeFn_toLp
  rwa [hE] at h

/-- Each pointwise matrix entry of the round homotopy is continuous
on the whole ambient space, including on the sphere. -/
theorem continuous_roundHomotopy {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q)
    {c : Vec d} {R : ℝ} (hR : 0 < R)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall c R) {F : Vec d → Vec d}
    (hF : ∀ i : Fin d, MemLp (fun x => F x i) (ENNReal.ofReal q) (volumeOn (euclideanBall c R))) :
    Continuous (roundHomotopy c R θ F) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hi := continuous_scalarRayValue hd hq hR hθ hθc hθs i (hF j)
  have hj := continuous_scalarRayValue hd hq hR hθ hθc hθs j (hF i)
  have H : (fun x => roundHomotopy c R θ F x i j) =
      scalarRayValue c R θ (fun z => F z j) i - scalarRayValue c R θ (fun z => F z i) j := by
    funext x
    obtain ⟨Bᵢ, _, hRi⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs i
    obtain ⟨Bⱼ, _, hRj⟩ := exists_rayEvaluation_bound hd hq hR hθ hθc hθs j
    by_cases hx : x ∈ euclideanBall c R
    · dsimp only [roundHomotopy, scalarRayValue, Pi.sub_apply]
      rw [integral_sub (hRi x hx (hF j)).1 (hRj x hx (hF i)).1]
    · have hθz (y : Vec d) (hy : y ∉ euclideanBall c R) : θ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy (hθs h))
      have hzero (k l : Fin d) : scalarRayValue c R θ (fun z => F z k) l x = 0 := by
        unfold scalarRayValue
        rw [setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) (fun z hz => by
          dsimp only
          rw [roundHomotopyKernel_eq_zero_of_notMem_ball hR hθz hx hz, Pi.zero_apply, zero_mul]), integral_zero]
      rw [roundHomotopy_eq_zero_of_notMem_ball hR hθz hx, Pi.sub_apply, hzero, hzero, sub_zero]
      rfl
  rw [H]
  exact hi.sub hj

end IsotropicDrift.Foundations.Bogovskii

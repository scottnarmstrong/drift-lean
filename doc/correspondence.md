# Correspondence between the paper and the Lean library

Numbers are those of the included paper, [paper.pdf](paper.pdf). All declarations are in the namespace
`IsotropicDrift` or one of its sub-namespaces, and each is proved without `sorry`.

The table associates each printed statement with the declarations which formalize it. It was made by AI
agents who read both texts. The association is not a claim that the two statements are identical word for
word: the deliberate differences are in [deviations.md](deviations.md). What Lean checks is that each
declaration is proved as it is stated in Lean.

## Main results and Part I

| Paper | Lean | Remarks |
|---|---|---|
| Theorem A | [`quantitative_dirichlet_homogenization`](../IsotropicDrift/Frozen/TheoremA.lean#L41) | Also asserts that the two Dirichlet problems have unique solutions. The scale $m$ ranges over $m\ge1$. |
| Remarks after Theorem A: exponent (1.9), sources in $H^1$ | [`quantitative_dirichlet_homogenization_explicit`](../IsotropicDrift/Frozen/TheoremAExplicit.lean#L48) | The contraction exponent $\gamma_A$, from which $\tau$ is built, is asserted to exist; its formula (Appendix A) is not part of the statement. |
| Convergence of the series for $\mathbf b$, Section 1.2 | [`exists_driftLimit`](../IsotropicDrift/Frozen/ExistsDriftLimit.lean#L28) | Uses only (A3). Also proves that the limit is unique. |
| Theorem B | [`operator_at_large_scales`](../IsotropicDrift/Frozen/TheoremB.lean#L60) | The dimensional constants and the base scale are asserted to exist in the ranges of Section 3. |
| Definition 3.1 | [`InductionHypothesis`](../IsotropicDrift/Construction/Run.lean#L143), [`GoodEventBounds`](../IsotropicDrift/Construction/Run.lean#L120), [`SealAt`](../IsotropicDrift/Construction/Run.lean#L181), [`ResidualBoundAt`](../IsotropicDrift/Construction/Run.lean#L189), [`LabelCountFive`](../IsotropicDrift/Construction/LabelCount.lean#L31), [`IsLocalState`](../IsotropicDrift/Construction/Locality.lean#L42), [`IsLocalEvents`](../IsotropicDrift/Construction/Locality.lean#L54), [`IsShiftCovariantState`](../IsotropicDrift/Construction/Locality.lean#L102), [`IsPermCovariantState`](../IsotropicDrift/Construction/Locality.lean#L107), [`IsCovariantEvents`](../IsotropicDrift/Construction/Locality.lean#L112) | The induction hypothesis $\mathcal S(n)$. |
| Theorem 3.2 | [`induction`](../IsotropicDrift/Proofs/Final/Induction.lean#L88), [`exists_run`](../IsotropicDrift/Proofs/Final/Induction.lean#L38), [`run_unique`](../IsotropicDrift/Proofs/Final/Induction.lean#L51) | $\mathcal S(n)$ for every $n$, with existence and uniqueness of the construction. |
| Proposition 3.3 | [`stage_zero`](../IsotropicDrift/Proofs/StageZero/StageZero.lean#L45) |  |
| Theorem 4.1 | [`contraction`](../IsotropicDrift/Proofs/Contraction/Contraction.lean#L38) | Proved for every contrast below some threshold which depends on $d$ only; the explicit window of Appendix A is not part of the statement. |
| Proposition 4.2 | [`contraction_step_sigma`](../IsotropicDrift/Proofs/Closing/ContractionStepSigma.lean#L28), [`contraction_step_excess`](../IsotropicDrift/Proofs/Closing/ContractionStepExcess.lean#L28) | Parts (a) and (b). |
| Proposition 4.3 | [`update_a`](../IsotropicDrift/Proofs/UpdateAMeas/Main.lean#L81), [`update_b`](../IsotropicDrift/Proofs/UpdateLinReg/UpdateB.lean#L33), [`update_c`](../IsotropicDrift/Proofs/UpdateCClose/Final.lean#L32), [`update_d`](../IsotropicDrift/Proofs/Final/Update.lean#L37) | Parts (a)–(d). The constant of the passing test is $4.5\cdot10^{-6}$. |
| Proposition 4.4 | [`installed_fields`](../IsotropicDrift/Proofs/Final/Install.lean#L42) |  |
| Proposition 4.5 | [`records_and_sealing`](../IsotropicDrift/Proofs/Final/Records.lean#L43), [`records_equivariant`](../IsotropicDrift/Proofs/Final/Records.lean#L79), [`records_perm_equivariant`](../IsotropicDrift/Proofs/Final/Records.lean#L97), [`records_local`](../IsotropicDrift/Proofs/Final/Records.lean#L116), [`records_measurable`](../IsotropicDrift/Proofs/Final/Records.lean#L137) | Parts (i)–(iv) are the first declaration, part (v) the others. |
| Proposition 4.6 | [`excess_next_stage`](../IsotropicDrift/Proofs/Final/GaugeEnergy.lean#L37) |  |
| Theorem 4.7 | [`harnack`](../IsotropicDrift/Proofs/CloseExtension/Harnack.lean#L33) |  |
| Proposition 4.8 | [`probability_good_event`](../IsotropicDrift/Proofs/Final/Probability.lean#L35) |  |
| Proposition 4.9 | [`moments`](../IsotropicDrift/Proofs/Final/Probability.lean#L71) |  |
| Theorem 4.10 | [`dirichlet_comparison`](../IsotropicDrift/Proofs/Dirichlet/Main.lean#L41) | Stated for each realization which satisfies the bounds of Theorem B(ii), (iii). |

## Part II and Appendix A

The formalization was carried out on an earlier version of the paper, whose proofs were divided
differently into lemmas. This table lists the statements of the included version which have a formal
counterpart.

| Paper | Lean | Remarks |
|---|---|---|
| Lemma 6.1 | [`l_drift`](../IsotropicDrift/Foundations/DriftLimit/LDrift.lean#L106) |  |
| Definition 6.2 | [`IsCGData`](../IsotropicDrift/Frozen/Defs/IsCGData.lean#L29), [`IsCoarseGrainedMatrix`](../IsotropicDrift/Frozen/Defs/IsCoarseGrainedMatrix.lean#L24), [`coarseGrainedMatrix`](../IsotropicDrift/Frozen/Defs/CoarseGrainedMatrix.lean#L20), [`existsUnique_isCoarseGrainedMatrix`](../IsotropicDrift/Frozen/ExistsUniqueCoarseGrainedMatrix.lean#L22), [`coarseGrainedMatrix_spec`](../IsotropicDrift/Frozen/CoarseGrainedMatrixSpec.lean#L22) | On every bounded open set. |
| Lemma 6.3 | [`existsUnique_isCoarseGrainedMatrix`](../IsotropicDrift/Frozen/ExistsUniqueCoarseGrainedMatrix.lean#L22), [`coarseGrained_minimizer_potentials`](../IsotropicDrift/Foundations/CoarseGrainedMore/Potentials.lean#L300), [`minimizer_unique_ae`](../IsotropicDrift/Foundations/CoarseGrainedMore/Potentials.lean#L353), [`coarseGrained_le_sum_posSemidef`](../IsotropicDrift/Foundations/CoarseGrainedMore/SubadditiveMatrix.lean#L30), [`coarseGrained_quadratic_le_sum`](../IsotropicDrift/Foundations/CoarseGrained/Subadditivity.lean#L99), [`coarseGrained_posDef`](../IsotropicDrift/Foundations/CoarseGrained/Inversion.lean#L347), [`coarseGrained_swap_inv_quadratic_le`](../IsotropicDrift/Foundations/CoarseGrained/Inversion.lean#L362), [`coarseGrained_conj_inversion`](../IsotropicDrift/Foundations/CoarseGrainedMore/InversionApplications.lean#L46), [`expected_coarseGrained_conj_inversion`](../IsotropicDrift/Foundations/CoarseGrainedMore/InversionApplications.lean#L169), [`coarseGrained_transpose`](../IsotropicDrift/Foundations/CoarseGrained/Transpose.lean#L92) |  |
| Lemma 6.4 | [`gauge_weak_identity`](../IsotropicDrift/Foundations/Gauge/Identity.lean#L30), [`gauge_drift_divergence`](../IsotropicDrift/Foundations/Gauge/Divergence.lean#L23), [`gauge_change`](../IsotropicDrift/Foundations/Gauge/Change.lean#L50) | Part (i) is the first two declarations, part (ii) the third. |
| Lemma 6.5 | [`existsUnique_weakSol`](../IsotropicDrift/Foundations/RoughDrift/WellPosed.lean#L172), [`existsUnique_adjointSol`](../IsotropicDrift/Foundations/RoughDrift/Adjoint.lean#L41), [`weakSol_le`](../IsotropicDrift/Foundations/RoughDrift/Comparison.lean#L251), [`exists_rough_gradient`](../IsotropicDrift/Foundations/RoughGradient/Estimate.lean#L92) | Part (i) is the first three declarations, part (ii) the fourth. |
| Definition 6.6 | [`Realization`](../IsotropicDrift/Construction/Realization.lean#L35), [`IsLocalState`](../IsotropicDrift/Construction/Locality.lean#L42), [`IsLocalEvents`](../IsotropicDrift/Construction/Locality.lean#L54), [`IsShiftCovariantState`](../IsotropicDrift/Construction/Locality.lean#L102), [`IsPermCovariantState`](../IsotropicDrift/Construction/Locality.lean#L107), [`IsCovariantEvents`](../IsotropicDrift/Construction/Locality.lean#L112) |  |
| Lemma 6.7 | [`isLocalState_comp`](../IsotropicDrift/Proofs/LocalComp/Composition.lean#L195), [`isLocalState_comp_equivariant`](../IsotropicDrift/Proofs/LocalComp/Composition.lean#L233), [`isLocalEvents_comp`](../IsotropicDrift/Proofs/LocalComp/Composition.lean#L269), [`isCovariantEvents_comp`](../IsotropicDrift/Proofs/LocalComp/Composition.lean#L289) |  |
| Definition 6.8 | [`State`](../IsotropicDrift/Construction/State.lean#L59), [`FieldPair`](../IsotropicDrift/Construction/State.lean#L32), [`stageZeroGood`](../IsotropicDrift/Construction/ContrTest.lean#L47), [`good`](../IsotropicDrift/Construction/Events.lean#L42), [`failure`](../IsotropicDrift/Construction/ContrTest.lean#L60), [`stageTest`](../IsotropicDrift/Construction/Events.lean#L55), [`capEvent`](../IsotropicDrift/Construction/ContrTest.lean#L69), [`incrementEvent`](../IsotropicDrift/Construction/ContrTest.lean#L81) |  |
| Definition 7.1 | [`Label`](../IsotropicDrift/Frozen/Defs/Label.lean#L17), [`IsHierarchy`](../IsotropicDrift/Frozen/Defs/IsHierarchy.lean#L21), [`IsAdmissibleHierarchy`](../IsotropicDrift/Frozen/Defs/IsAdmissibleHierarchy.lean#L30) |  |
| Lemma 7.2 | [`hierarchy_separation`](../IsotropicDrift/Proofs/Hierarchy/Separation.lean#L147), [`hierarchy_radius_sum`](../IsotropicDrift/Proofs/Hierarchy/RadiusSum.lean#L160), [`hierarchy_covered_fraction`](../IsotropicDrift/Proofs/Hierarchy/Coverage.lean#L314), [`hierarchy_half_volume`](../IsotropicDrift/Proofs/Hierarchy/HalfVolume.lean#L163) |  |
| Lemma 7.3 | [`quotientDist_lipschitz_constant`](../IsotropicDrift/Proofs/Hierarchy/QuotientBasic.lean#L108), [`quotientDist_paid_lower_bound`](../IsotropicDrift/Proofs/Hierarchy/QuotientPaid.lean#L300), [`quotientDist_truncation_local`](../IsotropicDrift/Proofs/Hierarchy/QuotientLocal.lean#L224), [`quotientDist_truncation_measurable`](../IsotropicDrift/Proofs/Hierarchy/QuotientMeasurable.lean#L230) |  |
| Definition 7.4 | [`IsAttachedUnion`](../IsotropicDrift/Construction/Attached.lean#L76) |  |
| Lemma 7.5 | [`attached_clauseII_of_clauseI`](../IsotropicDrift/Proofs/Holes/Attached.lean#L249), [`attached_root_structure`](../IsotropicDrift/Proofs/Holes/Attached.lean#L291) |  |
| Proposition 7.8 | [`fixed_obstacle_attached`](../IsotropicDrift/Proofs/FixedObstacle/AttachedUnion.lean#L31), [`fixed_radii`](../IsotropicDrift/Proofs/FixedObstacle/Containment.lean#L88), [`fixed_parents`](../IsotropicDrift/Proofs/FixedObstacle/Containment.lean#L106), [`fixed_sandwich`](../IsotropicDrift/Proofs/FixedObstacle/Containment.lean#L136), [`fixed_buffer`](../IsotropicDrift/Proofs/FixedObstacle/Containment.lean#L202), [`fixed_delete_components`](../IsotropicDrift/Proofs/FixedObstacle/Deletion.lean#L193), [`fixed_lipschitz`](../IsotropicDrift/Proofs/FixedObstacle/Lipschitz.lean#L147), [`fixed_measurable`](../IsotropicDrift/Proofs/FixedObstacle/Measurable.lean#L137), [`fixed_translate`](../IsotropicDrift/Proofs/FixedObstacle/Symmetries.lean#L87), [`fixed_permute`](../IsotropicDrift/Proofs/FixedObstacle/Symmetries.lean#L147), [`fixed_local`](../IsotropicDrift/Proofs/FixedObstacle/Locality.lean#L221) | One declaration for each property. |
| Proposition 7.10 | [`enlargement_chain`](../IsotropicDrift/Proofs/Enlargement/ConstructionTheorems.lean#L105), [`enlargement_attached`](../IsotropicDrift/Proofs/Enlargement/Attachment.lean#L216), [`enlargement_buffer`](../IsotropicDrift/Proofs/Enlargement/ConstructionTheorems.lean#L93), [`enlargement_inclusions`](../IsotropicDrift/Proofs/Enlargement/Inclusions.lean#L86), [`enlargement_measurable`](../IsotropicDrift/Proofs/Enlargement/Measurability.lean#L195), [`enlargement_translate`](../IsotropicDrift/Proofs/Enlargement/Symmetry.lean#L74), [`enlargement_permute`](../IsotropicDrift/Proofs/Enlargement/Symmetry.lean#L130), [`enlargement_local`](../IsotropicDrift/Proofs/Enlargement/Locality.lean#L253), [`enlargement_claim`](../IsotropicDrift/Proofs/Enlargement/ConstructionTheorems.lean#L59), [`enlargement_terminal_existsUnique`](../IsotropicDrift/Proofs/Enlargement/ConstructionTheorems.lean#L75), [`EnlargementHistory.moves_le`](../IsotropicDrift/Proofs/Enlargement/Lifetime.lean#L61) | One declaration for each property; the last three show that every test ends. |
| Definition 7.11 | [`holeSet`](../IsotropicDrift/Construction/Holes.lean#L40), [`oldObstacleSet`](../IsotropicDrift/Construction/Holes.lean#L44), [`holes_are_components`](../IsotropicDrift/Proofs/Holes/HolesAreComponents.lean#L24) |  |
| Lemma 7.12 | [`hole_roots`](../IsotropicDrift/Proofs/Holes/HoleRoots.lean#L23), [`obstacle_nesting`](../IsotropicDrift/Proofs/Holes/ObstacleNesting.lean#L24), [`old_component_in_hole`](../IsotropicDrift/Proofs/Holes/OldComponentInHole.lean#L24), [`removed_subset_holes`](../IsotropicDrift/Proofs/Holes/EnlargementConsequences.lean#L25) |  |
| Lemma 7.13 | [`closure_admissible`](../IsotropicDrift/Proofs/Holes/ClosureAdmissible.lean#L186), [`closure_obstacle`](../IsotropicDrift/Proofs/Holes/ReflectedObstacle.lean#L26), [`closure_wBalls_rescaled`](../IsotropicDrift/Proofs/Holes/EnlargementConsequences.lean#L34) |  |
| Definition 8.1 | [`IsFixedObstacleBalls`](../IsotropicDrift/Construction/KitObstacle.lean#L43), [`IsAdmissiblePairBalls`](../IsotropicDrift/Construction/KitObstacle.lean#L50), [`IsIncreasingPairBalls`](../IsotropicDrift/Construction/KitObstacle.lean#L59), [`NearIdentityOff`](../IsotropicDrift/Construction/KitObstacle.lean#L152) |  |
| Proposition 8.3 | [`p_clearing_lift`](../IsotropicDrift/Proofs/Clearing/Lift.lean#L101), [`p_clearing_poincare`](../IsotropicDrift/Proofs/Clearing/Poincare.lean#L79) |  |
| Proposition 8.6 | [`p_extension`](../IsotropicDrift/Proofs/CloseExtension/Extension.lean#L28) |  |
| Lemma 8.7 | [`flattening_i`](../IsotropicDrift/Foundations/Flattening/Scalar.lean#L27), [`flattening_ii`](../IsotropicDrift/Foundations/Flattening/Current.lean#L95) |  |
| Proposition 8.8 | [`p_fill`](../IsotropicDrift/Proofs/Fill/FillBorel.lean#L46) |  |
| Proposition 8.9 | [`p_sweep`](../IsotropicDrift/Proofs/Sweep/PSweep.lean#L27) |  |
| Proposition 8.10 | [`p_harmonic`](../IsotropicDrift/Proofs/CloseHarmonic/Harmonic.lean#L32) |  |
| Theorem 8.11 | [`t_gradient`](../IsotropicDrift/Proofs/CloseHarmonic/Gradient.lean#L31) |  |
| Proposition 8.13 | [`p_faces_trial`](../IsotropicDrift/Proofs/Faces/Trial.lean#L60), [`faces_energy`](../IsotropicDrift/Proofs/Faces/Energy.lean#L30), [`faces_gradient`](../IsotropicDrift/Proofs/CloseHarmonic/Faces.lean#L34) | In part (i), the inclusion in the balls $B_{6\hat r}$ is stated for $K_1$; that of $K_2$ follows from `fixed_sandwich`. |
| Lemma 8.14 | [`l_truncation`](../IsotropicDrift/Proofs/KitMisc/Truncation.lean#L45) |  |
| Definition 10.4 | [`faceModified`](../IsotropicDrift/Frozen/Defs/FaceModified.lean#L23), [`cubeCoeff`](../IsotropicDrift/Construction/State.lean#L88) |  |
| Lemma 10.8 | [`contraction_test`](../IsotropicDrift/Proofs/Closing3/ContractionTest.lean#L33) |  |
| Lemma 11.1 | [`patch_a`](../IsotropicDrift/Proofs/PatchAFinal/Statement.lean#L33), [`patch_b`](../IsotropicDrift/Proofs/PatchAFinal/StatementB.lean#L35) |  |
| Definition 11.3 | [`UpdateData`](../IsotropicDrift/Construction/UpdateObjects.lean#L114), [`IsUpdateData`](../IsotropicDrift/Construction/UpdateRel.lean#L132), [`UpdateRel`](../IsotropicDrift/Construction/UpdateRel.lean#L184), [`update_exists_unique`](../IsotropicDrift/Proofs/UpdateExistsNl/Main.lean#L36) |  |
| Theorem 11.4 | [`t_constitutive`](../IsotropicDrift/Proofs/Constitutive/Theorem.lean#L35) |  |
| Lemma 12.1 | [`gauge_sensitivity`](../IsotropicDrift/Proofs/GaugeSensFinal/Main.lean#L104) | Hypothesis (S2) also bounds $\nabla u+\nabla v$ and $\mathbf c\nabla u-\mathbf c^t\nabla v$ by the same constant; the printed form follows with a larger constant. |
| Definition 13.1 | [`failureSites`](../IsotropicDrift/Construction/RepairBasics.lean#L123), [`IsRecord`](../IsotropicDrift/Construction/RepairBasics.lean#L148), [`IsBase`](../IsotropicDrift/Construction/RepairBasics.lean#L161), [`activeAfter`](../IsotropicDrift/Construction/Admission.lean#L162), [`mask`](../IsotropicDrift/Construction/Admission.lean#L176), [`pendingNext`](../IsotropicDrift/Construction/Admission.lean#L193) |  |
| Lemma 13.2 | [`ballMerge_rounds`](../IsotropicDrift/Proofs/Merge/Rounds.lean#L156), [`ballMerge_retained`](../IsotropicDrift/Proofs/Merge/Rounds.lean#L164), [`ballMerge_discarded`](../IsotropicDrift/Proofs/Merge/Discarded.lean#L140), [`ballMerge_local`](../IsotropicDrift/Proofs/Merge/Locality.lean#L166) |  |
| Definition 13.3 | [`admitted`](../IsotropicDrift/Construction/Admission.lean#L168), [`candidates`](../IsotropicDrift/Construction/Admission.lean#L87), [`newLabels`](../IsotropicDrift/Construction/Admission.lean#L197) |  |
| Lemma 13.5 | [`unit_trace_solution`](../IsotropicDrift/Proofs/Final/Unit.lean#L36) |  |
| Definition 13.6 | [`InstallRel`](../IsotropicDrift/Construction/Install.lean#L160), [`InstallWitness`](../IsotropicDrift/Construction/Install.lean#L57) |  |
| Lemma 14.1 | [`separated_failures`](../IsotropicDrift/Proofs/Probability/Separated.lean#L142) |  |
| Lemma 14.2 | [`contact`](../IsotropicDrift/Proofs/Final/Probability.lean#L48) | Stated for exponents at least $\Upsilon$; smaller ones follow by monotonicity. |
| Proposition 15.4 | [`mean_density`](../IsotropicDrift/Proofs/Final/Endgame.lean#L42) |  |
| Proposition 15.7 | [`minimal_scales`](../IsotropicDrift/Proofs/Final/Endgame.lean#L68) | Part (iii) is stated through averages over cubes; the bound in negative norm is part of `operator_at_large_scales`. |
| Definition A.1 | [`DimensionalConstants`](../IsotropicDrift/Frozen/Defs/DimensionalConstants.lean#L21), [`ScaleParameters`](../IsotropicDrift/Frozen/Defs/ScaleParameters.lean#L19) | The ranges of Section 3; the further conditions enter the proofs. |
| Lemma A.2 | [`entrance_a`](../IsotropicDrift/Foundations/Scales/Entrance.lean#L139), [`entrance_b`](../IsotropicDrift/Foundations/Scales/Threshold.lean#L104) |  |

The other numbered statements of Part II come from the later rewriting of the proofs, and we have not
matched them with formal statements. The results which they serve to prove are in the two tables. They
are: Definition 7.6, Lemma 7.7, Definition 7.9, Lemma 8.2, Lemma 8.4, Lemma 8.5, Lemma 8.12, Lemma 9.1, Lemma 9.2, Lemma 9.3, Lemma 10.1, Proposition 10.2, Lemma 10.3, Lemma 10.5, Lemma 10.6, Lemma 10.7, Lemma 11.2, Definition 11.5, Lemma 11.6, Lemma 11.7, Lemma 11.8, Lemma 11.9, Lemma 11.10, Lemma 12.2, Lemma 13.4, Lemma 13.7, Lemma 13.8, Lemma 13.9, Lemma 13.10, Proposition 14.3, Lemma 14.4, Lemma 14.5, Lemma 14.6, Lemma 14.7, Lemma 14.8, Lemma 14.9, Lemma 14.10, Lemma 14.11, Lemma 15.1, Lemma 15.2, Lemma 15.3, Lemma 15.5, Lemma 15.6.

## Labels used in the comments

Comments in the code cite the paper by the LaTeX labels of its statements, sections and displays. A
suffix, as in `p.moments(iv)` or `e.annular.3#step`, refers to a part or a step of the proof.

| Label | In the paper |
|---|---|
| `t.main` | Theorem A |
| `e.main.rate` | (1.9) |
| `e.ellipticity.sk` | (3.1) |
| `e.ind.exponents` | (3.2) |
| `e.ind.scales` | (3.3) |
| `e.ind.face` | (3.6) |
| `e.ind.gauge` | (3.7) |
| `e.ind.stage` | (3.8) |
| `e.ind.negative` | (3.9) |
| `t.structure` | Theorem B |
| `e.ind.count` | (3.10) |
| `d.induction` | Definition 3.1 |
| `e.contrast` | (3.11) |
| `t.induction` | Theorem 3.2 |
| `p.stagezero` | Proposition 3.3 |
| `t.contraction` | Theorem 4.1 |
| `p.contraction.step` | Proposition 4.2 |
| `e.prop.update` | (4.1) |
| `e.prop.stagetest` | (4.2) |
| `p.update` | Proposition 4.3 |
| `e.prop.cutoff` | (4.3) |
| `p.install` | Proposition 4.4 |
| `p.records` | Proposition 4.5 |
| `p.energy` | Proposition 4.6 |
| `t.harnack` | Theorem 4.7 |
| `e.harnack` | (4.5) |
| `p.probability` | Proposition 4.8 |
| `p.moments` | Proposition 4.9 |
| `t.dirichlet` | Theorem 4.10 |
| `e.increments.m` | (6.1) |
| `l.drift` | Lemma 6.1 |
| `d.cg` | Definition 6.2 |
| `e.cg.def` | (6.6) |
| `l.cg` | Lemma 6.3 |
| `l.gauge` | Lemma 6.4 |
| `e.gauge.def` | (6.13) |
| `e.gauge.identity` | (6.14) |
| `e.gauge.change` | (6.15) |
| `l.rough` | Lemma 6.5 |
| `d.local` | Definition 6.6 |
| `d.state` | Definition 6.8 |
| `s.holes` | Section 7 |
| `e.Crad` | (7.1) |
| `e.gamma.star` | (7.4) |
| `d.hierarchy` | Definition 7.1 |
| `l.hierarchy` | Lemma 7.2 |
| `l.quotient` | Lemma 7.3 |
| `d.attached` | Definition 7.4 |
| `p.fixed` | Proposition 7.8 |
| `p.enlargement` | Proposition 7.10 |
| `d.bigobstacle` | Definition 7.11 |
| `l.closure` | Lemma 7.13 |
| `s.perforated` | Section 8 |
| `d.obstacle` | Definition 8.1 |
| `p.clearing` | Proposition 8.3 |
| `p.extension` | Proposition 8.6 |
| `l.flattening` | Lemma 8.7 |
| `p.fill` | Proposition 8.8 |
| `p.sweep` | Proposition 8.9 |
| `p.harmonic` | Proposition 8.10 |
| `e.harm.proj` | (8.48) |
| `t.gradient` | Theorem 8.11 |
| `e.grad.max` | (8.56) |
| `e.grad.dist` | (8.60) |
| `e.grad.local` | (8.61) |
| `e.grad.iter` | (8.62) |
| `e.grad.O` | (8.64) |
| `p.faces` | Proposition 8.13 |
| `l.truncation` | Lemma 8.14 |
| `e.harnack.poincare` | (9.6) |
| `e.harnack.sobolev` | (9.8) |
| `e.harnack.sup` | (9.10) |
| `e.harnack.cacc` | (9.11) |
| `e.harnack.rec` | (9.12) |
| `e.harnack.log` | (9.14) |
| `s.contraction` | Section 10 |
| `e.deficit` | (10.1) |
| `e.field` | (10.3) |
| `e.glue.id` | (10.6) |
| `e.contr.ineq` | (10.14) |
| `d.face` | Definition 10.4 |
| `e.mark` | (10.23) |
| `e.glue` | (10.26) |
| `e.contr.test` | (10.27) |
| `e.contr.tail` | (10.28) |
| `l.patch` | Lemma 11.1 |
| `e.patch` | (11.12) |
| `e.patch.err` | (11.13) |
| `e.upd.divj` | (11.20) |
| `e.upd.shell` | (11.22) |
| `e.upd.lin` | (11.25) |
| `d.update` | Definition 11.3 |
| `e.upd.final` | (11.29) |
| `e.upd.linbd` | (11.30) |
| `t.constitutive` | Theorem 11.4 |
| `e.const.min` | (11.41) |
| `e.const.pair` | (11.43) |
| `e.upd.energy` | (11.48) |
| `e.substep.tests` | (11.52) |
| `e.upd.mass` | (11.54) |
| `e.upd.hoeff` | (11.56) |
| `i.upd.pending` | Item (R1), Section 11 |
| `i.upd.clusters` | Item (R3), Section 11 |
| `e.upd.incoming` | (11.59) |
| `e.upd.compare` | (11.62) |
| `e.upd.expand` | (11.66) |
| `e.upd.local` | (11.69) |
| `e.upd.overlap` | (11.72) |
| `e.upd.g` | (11.75) |
| `l.S` | Lemma 12.1 |
| `e.lemmaS` | (12.1) |
| `e.S.AZ` | (12.2) |
| `e.S.diff` | (12.6) |
| `e.S.mixed` | (12.7) |
| `e.S.V` | (12.10) |
| `e.S.gauge` | (12.12) |
| `e.en.G` | (12.22) |
| `e.en.value` | (12.24) |
| `e.en.shift` | (12.25) |
| `d.admission` | Definition 13.3 |
| `e.rep.caps` | (13.3) |
| `e.rep.sizes` | (13.4) |
| `l.unit` | Lemma 13.5 |
| `e.unit` | (13.6) |
| `d.install` | Definition 13.6 |
| `e.rep.local` | (13.16) |
| `e.rep.profile` | (13.18) |
| `e.rep.split` | (13.20) |
| `l.separated` | Lemma 14.1 |
| `l.contact` | Lemma 14.2 |
| `e.mom.ratio` | (14.13) |
| `e.mom.veq` | (14.14) |
| `e.mom.sparse` | (14.15) |
| `e.mom.leaf` | (14.16) |
| `e.mom.cover` | (14.19) |
| `e.mom.count` | (14.20) |
| `e.mom.transfer` | (14.21) |
| `e.mom.cost` | (14.22) |
| `e.end.drift` | (15.18) |
| `e.end.increment` | (15.34) |
| `p.density` | Proposition 15.4 |
| `p.cover` | Proposition 15.7 |
| `d.parameters` | Definition A.1 |
| `e.params.other` | (A.2) |
| `l.entrance` | Lemma A.2 |
| `e.mom.last` | (14.8) |
| `e.mom.nu` | (14.25) |
| `e.end.scales` | (15.7) |
| `e.end.trace` | (15.14) |
| `e.patch.grad` | (11.10) |
| `e.end.dual` | (15.26) |
| `e.end.flat` | (15.25) |
| `e.ded.eta0` | (10.21) |
| `e.lin` | (7.10) |
| `e.end.energy` | (15.17) |
| `e.end.identity` | (15.29) |
| `e.end.pieces` | (15.11) |
| `e.grad.harm` | (8.59) |

These labels belong to the earlier version only: `d.contr-test`, `d.contrast`, `e.S.flat`, `e.an.en`, `e.annular.10`, `e.annular.3`, `e.annular.4`, `e.annular.5`, `e.annular.6`, `e.annular.7`, `e.annular.8`, `e.annular.9`, `e.const.slice`, `e.en.D0`, `e.end.factor`, `e.end.slice`, `e.end.sob`, `e.end.stage`, `e.end.strip`, `e.excess.def`, `e.g.small`, `e.grad.geo`, `e.homotopy`, `e.homotopy.kernel`, `e.intro.gauge`, `e.mom.chain`, `e.mom.sizes`, `e.pc.max`, `e.pc.removal`, `e.pe.pointwise`, `e.rep.sob`, `e.scales`, `e.tau`, `e.upd.H`, `e.upd.pou`, `e.upd.trialenergy`, `e.upd.vector`, `p.cstep`, `p.current.lift`, `p.factor`, `p.local.affine`, `p.run`, `ss.current.lift`.

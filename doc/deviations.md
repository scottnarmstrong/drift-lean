# Differences between the formal statements and the paper

The paper is the included version, [paper.pdf](paper.pdf). The formalization was carried out on an
earlier version, with the same main theorems. A deliberate difference between a formal statement and the
printed one is listed here, with its effect. Differences of pure encoding, such as integrability stated
explicitly, are grouped.

## Main results

1. **The scale $m$.** Theorems A and B are stated for $m\ge1$, as in the paper, where $m\in\mathbb N$.
2. **Measurability.** "Random measurable field" means jointly measurable in the realization and the
   point. The law of a field is the joint law of its integrals over bounded Borel sets. In (A3),
   independence is assumed for open sets only, which is a weaker assumption.
3. **The drift.** The theorems take $\mathbf b$ to be any almost sure limit of the $\mathbf b_m$ in
   $L^{2d}_{\mathrm{loc}}$. The theorem `exists_driftLimit` proves that the limit exists and is unique.
4. **Unique solvability.** Theorem A presupposes that the two Dirichlet problems have unique solutions.
   The formal statement asserts it.
5. **Coarse-grained matrices** are defined on every bounded open set, where the paper asks for a bounded
   Lipschitz domain.
6. **Constants of Theorem B.** The dimensional constants of Section 3 and the base scale are asserted to
   exist in the ranges given in Section 3. The further conditions of Definition A.1 are used in the proof
   and are not part of the statement.
7. **The explicit exponent (1.9).** Its $\tau$ is given by (3.2) with some contraction exponent
   $\gamma_A\in(0,\frac1{32}]$ which depends only on $d$. The formula of Appendix A for $\gamma_A$ is not
   part of the statement, and $\tau$ is not identified with that of Theorem B.
8. **Theorem B, clause (iv)** also asserts that the environment, the fields of every stage and the
   invariant density are jointly stationary.

## Other theorems and propositions

9. **Order of the constants.** Definition A.1 chooses the contrast bound $c_0$ before the separation
   constant, the annulus constant and the depth factor. The formal statements of Theorems 3.2, 4.7, 4.10
   and 11.4, of the propositions of Section 4, and of those results of Part II which refer to the
   construction choose $c_0$ after them, and small depending on them. Theorems A and B are not affected.
10. **The passing test** of the update (Section 11) has an unspecified numerical constant in $(0,1]$ in
    the paper. The formal definition has $4.5\cdot10^{-6}$.
11. **Theorem 4.1** is proved for every contrast below some threshold which depends only on $d$. The
    explicit window of Appendix A is not part of the statement.
12. **Theorem 4.10** is stated for each realization which satisfies the bounds of Theorem B(ii) and (iii),
    and it asks only that $\Lambda\le1+c_0$.
13. **Almost everywhere.** Fields are determined almost everywhere, and relations between them are
    stated almost everywhere, as in the convention of Section 3. Weak gradients are asserted to be
    measurable and locally integrable wherever they occur.
14. **Four statements of Part II.** In Proposition 8.13(i) the inclusion in the balls $B_{6\hat r}$ is
    stated for $K_1$, and that of $K_2$ follows from Proposition 7.8. In Lemma 12.1, hypothesis (S2) also
    bounds $\nabla u+\nabla v$ and $\mathbf c\nabla u-\mathbf c^t\nabla v$, by the same constant. In
    Lemma 14.2 the exponent is at least $\Upsilon$, and smaller exponents follow by monotonicity. In
    Proposition 15.7, part (iii) is stated through averages over cubes, and the bound in the negative norm
    is part of Theorem B.
15. **The reference scalar.** Parts (c) and (d) of Proposition 4.3 assume explicitly that $\sigma_{n+1}$ is
    the scalar defined in Proposition 4.2.
16. **Universes.** The main results hold for probability spaces in every universe. The statements about the
    construction are for probability spaces in `Type`.

## Proofs

The formal proof follows the argument of the paper. It differs in these places.

17. In the moment estimate (Section 14), regions are replaced by unions of axis-parallel boxes where a
    connected boundary is needed, instead of by filling their holes.
18. Boundary regularity theorems are avoided. Where positivity and boundedness of a solution are needed
    up to the boundary, they are obtained by testing the equation with truncations.
19. The construction is carried out by one recursively defined object, whose existence and uniqueness are
    `exists_run` and `run_unique`
    ([Induction.lean](../IsotropicDrift/Proofs/Final/Induction.lean)). The linear operators of Section 8
    are collected in one structure, and `kit_exists`
    ([KitExists.lean](../IsotropicDrift/Proofs/KitExists/KitExists.lean)) proves that it exists. No main
    result has a hypothesis which refers to it. The other theorems are stated for every such family of
    operators and every run of the construction, and `kit_exists` and `exists_run` show that these exist.

## Corrections to the earlier version

The formalization found 15 places in the earlier version where a word, a hypothesis or a short argument
was missing. None of them affects a theorem.

## Not formalized

The informal overview (Section 2), including Remark 2.1, the discussion of examples in the introduction,
and results quoted from the literature which the proofs do not use.

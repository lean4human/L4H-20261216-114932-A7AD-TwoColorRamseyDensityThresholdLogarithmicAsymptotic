# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the two-color Ramsey density threshold have a logarithmic asymptotic? (Erdős Problem 563)

## Original statement

    Let $F^{(2)}(n,\alpha)$ be the least nonnegative integer $m$ for which there is a red–blue coloring of the edges of $K_n$ such that, for every vertex set $X$ with $|X|\ge m$, each color occurs on strictly more than $\alpha\binom{|X|}{2}$ edges with both endpoints in $X$.
    
    For every fixed real $\alpha$ with $0\le\alpha<\tfrac12$, does there exist a real constant $c_\alpha>0$ such that
    $$
    \lim_{n\to\infty}\frac{F^{(2)}(n,\alpha)}{\log n}=c_\alpha\,?
    $$

## Source or original work

    Paul Erdős, Problems and Results on Graphs and Hypergraphs: Similarities and Differences (1990), printed page 21, threshold definition and equation (30). The two-color existence question appears in the UC San Diego Erdős graph archive, Ramsey Theory problem 39, and in Erdős Problems 563.

## Definitions and assumptions

    The integer $n$ tends to infinity through the natural numbers, and $\log$ is the natural logarithm. Each unordered vertex pair receives exactly one color. A threshold of $n+1$ satisfies the condition vacuously, so the least threshold is always defined. The same $c_\alpha$ is used as $n$ varies.

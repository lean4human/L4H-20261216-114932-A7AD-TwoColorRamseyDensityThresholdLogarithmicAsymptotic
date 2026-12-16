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

## Source attribution

Authors: Paul Erdős

Location: Problems and Results on Graphs and Hypergraphs: Similarities and Differences, printed page 21, the threshold definition before equation (29) and the asymptotic existence question in equation (30), specialized to two colors as in UC San Diego Ramsey Theory problem 39 and Erdős Problems 563.

Paul Erdős poses the asymptotic existence question. The Formal Conjectures Authors give its Lean statement. The diagonal Ramsey growth bounds cited as background concern the zero-density endpoint.

Previous manuscript commit: `34e7344d21848ce812f340a74d3be4f6a653626d`

## 中文题名

双色拉姆齐密度阈值是否有对数渐近式？（埃尔德什问题 563）

## 中文题面

记 $F^{(2)}(n,\alpha)$ 为满足下列条件的最小非负整数 $m$：存在完全图 $K_n$ 的一种红蓝边染色，使得对每个顶点集 $X$，只要 $|X|\ge m$，每种颜色在该集合内的边数都严格超过 $\alpha\binom{|X|}{2}$。这里的集合内边指两端都在 $X$ 内的边。

对每个固定的实数 $\alpha$，其中 $0\le\alpha<\tfrac12$，是否存在实常数 $c_\alpha>0$，使得
$$
\lim_{n\to\infty}\frac{F^{(2)}(n,\alpha)}{\log n}=c_\alpha\,?
$$

## 中文假设

指标 $n$ 取自然数并趋于无穷，$\log$ 表示自然对数。每个无序顶点对恰染一种颜色。阈值 $n+1$ 时没有顶点集需要检查，因此最小阈值总有定义。常数 $c_\alpha$ 在 $n$ 变化时保持固定。

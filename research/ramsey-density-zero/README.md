# The diagonal Ramsey case at density zero

Write $F(n,\alpha)$ for the threshold in the admitted proposition. At density zero, Lean proves that $k<F(n,0)$ holds exactly when every red-blue coloring on $n$ vertices contains a monochromatic set of size $k$. Thus the diagonal Ramsey number $R(k,k)$ is the least $n$ with $k<F(n,0)$. Lean also verifies monotonicity of the threshold in both $n$ and $\alpha$.

A set contains both colors precisely when its induced red graph has a positive number of edges strictly below the complete graph count. A monochromatic set of size at least $k$ contains a monochromatic $k$-set. Together these facts give the equivalence with the existence of a coloring satisfying the zero-density threshold. The two admitted problems use the same finite diagonal Ramsey numbers. Their asymptotic convergence remains open. [Density target](https://github.com/lean4human/L4H-20261216-114932-A7AD-TwoColorRamseyDensityThresholdLogarithmicAsymptotic/blob/6fb980f6374c2bb3fe91132556729e8647e758ca/lean/targets/proposition/Target.lean) · [Diagonal target](https://github.com/lean4human/L4H-20261214-002133-AA4B-DiagonalRamseyGrowthLimitExists/blob/49ae54fd21dc7ab44026bcc37e3cd12c8fdcd015/lean/targets/proposition/Target.lean)

ElonSG used order monotonicity in the square-exponent sampling reduction. AlyciaBHZ formalized a finite transfer between positive densities. The present proof checks the restriction step and compares the zero-density endpoint with the frozen diagonal formulation. [Sampling discussion](https://github.com/lean4human/L4H-20261216-114932-A7AD-TwoColorRamseyDensityThresholdLogarithmicAsymptotic/issues/2#issuecomment-7792765310) · [Positive-density transfer](https://github.com/lean4human/L4H-20261216-114932-A7AD-TwoColorRamseyDensityThresholdLogarithmicAsymptotic/issues/2#issuecomment-7905087020)

## Verification

From the repository root, use the pinned Lean environment and mathlib cache.

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/ramsey-density-zero/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target RamseyFinite ThresholdReduction DensityRestriction; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The checked declarations use `propext`, `Classical.choice` and `Quot.sound`. Original formalization and exposition are offered under CC BY 4.0.

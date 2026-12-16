import Mathlib

/-
Adapted from Formal Conjectures, Erdős Problem 563, at
9bc65daced6ad17f08f3fada894af359ce75c38b.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/

open Filter

open scoped Classical in
/-- Every vertex set of size at least `m` has strictly more than an `α` fraction
of its pairs in each color. The graph records the red edges. -/
def erdos563HasBalancedSubsets (n m : ℕ) (α : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ X : Finset (Fin n), m ≤ X.card →
    α * (X.card.choose 2 : ℝ) < ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) ∧
    ((G.induce (X : Set (Fin n))).edgeFinset.card : ℝ) < (1 - α) * (X.card.choose 2 : ℝ)

/-- The least natural threshold permitting such a two-coloring. -/
noncomputable def erdos563Threshold (n : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), erdos563HasBalancedSubsets n m α G}

def wishpool_target_prop : Prop :=
  ∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (erdos563Threshold n α : ℝ) / Real.log n) atTop (nhds c)

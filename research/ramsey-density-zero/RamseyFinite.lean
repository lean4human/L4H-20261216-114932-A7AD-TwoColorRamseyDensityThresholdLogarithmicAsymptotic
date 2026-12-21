import Mathlib

open Finset SimpleGraph

private theorem cliqueStep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {s t : Finset V} {k : ℕ} (hv : v ∈ s) (hsub : t ⊆ s)
    (hcard : t.card = k) (hclique : G.IsClique (t : Set V))
    (hadj : ∀ x ∈ t, G.Adj v x) :
    ∃ u : Finset V, u ⊆ s ∧ u.card = k + 1 ∧ G.IsClique (u : Set V) := by
  have hvt : v ∉ t := fun h => (hadj v h).ne rfl
  refine ⟨insert v t, insert_subset hv hsub, ?_, ?_⟩
  · rw [card_insert_of_notMem hvt, hcard]
  · rw [coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hclique, fun x hx _ => hadj x hx⟩

theorem finiteRamseyBinomial {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k l : ℕ) (s : Finset V) (hsize : (k+l).choose k ≤ s.card) :
    (∃ t : Finset V, t ⊆ s ∧ t.card = k ∧ G.IsClique (t : Set V)) ∨
    (∃ t : Finset V, t ⊆ s ∧ t.card = l ∧ Gᶜ.IsClique (t : Set V)) := by
  classical
  cases k with
  | zero => exact Or.inl ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k =>
    cases l with
    | zero => exact Or.inr ⟨∅, empty_subset _, by simp, by simp⟩
    | succ l =>
      have hpascal : (k+1+(l+1)).choose (k+1) =
          (k+(l+1)).choose k + (k+1+l).choose (k+1) := by
        rw [show k+1+(l+1) = (k+l+1)+1 by omega, Nat.choose_succ_succ']
        rw [show k+(l+1) = k+l+1 by omega, show k+1+l = k+l+1 by omega]
      have hpos := Nat.choose_pos (show k+1 ≤ k+1+(l+1) by omega)
      obtain ⟨v,hv⟩ := card_pos.mp (hpos.trans_le hsize)
      let adjacent := (s.erase v).filter (G.Adj v)
      let nonadjacent := (s.erase v).filter fun x => ¬ G.Adj v x
      have hsum : adjacent.card + nonadjacent.card = s.card - 1 := by
        dsimp [adjacent, nonadjacent]
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hsub_adj : adjacent ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hsub_nonadj : nonadjacent ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      by_cases ha : (k+(l+1)).choose k ≤ adjacent.card
      · rcases finiteRamseyBinomial G k (l+1) adjacent ha with ⟨t,hsub,hcard,hclique⟩ | ⟨t,hsub,hcard,hclique⟩
        · apply Or.inl
          refine cliqueStep hv (hsub.trans hsub_adj) hcard hclique ?_
          intro x hx
          exact (mem_filter.mp (hsub hx)).2
        · exact Or.inr ⟨t,hsub.trans hsub_adj,hcard,hclique⟩
      · have hb : (k+1+l).choose (k+1) ≤ nonadjacent.card := by
          rw [hpascal] at hsize
          omega
        rcases finiteRamseyBinomial G (k+1) l nonadjacent hb with ⟨t,hsub,hcard,hclique⟩ | ⟨t,hsub,hcard,hclique⟩
        · exact Or.inl ⟨t,hsub.trans hsub_nonadj,hcard,hclique⟩
        · apply Or.inr
          refine cliqueStep (G := Gᶜ) hv (hsub.trans hsub_nonadj) hcard hclique ?_
          intro x hx
          obtain ⟨he,hnot⟩ := mem_filter.mp (hsub hx)
          exact ⟨(mem_erase.mp he).1.symm,hnot⟩
termination_by k+l

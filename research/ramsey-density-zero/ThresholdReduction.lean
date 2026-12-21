import Target
import RamseyFinite

open SimpleGraph

theorem erdos563Threshold_realized (n : ℕ) (α : ℝ) :
    ∃ G : SimpleGraph (Fin n), erdos563HasBalancedSubsets n (erdos563Threshold n α) α G := by
  change erdos563Threshold n α ∈ {m | ∃ G, erdos563HasBalancedSubsets n m α G}
  apply Nat.sInf_mem
  refine ⟨n+1,⊥,?_⟩
  intro X hX
  have hcard : X.card ≤ n := by simpa using Finset.card_le_univ X
  omega

private theorem complCliqueInduceBot {n : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}
    (hc : Gᶜ.IsClique (X : Set (Fin n))) : G.induce (X : Set (Fin n)) = ⊥ := by
  ext u v
  constructor
  · intro h
    change G.Adj u.val v.val at h
    have hneg := hc u.property v.property h.ne
    exact hneg.2 h
  · simp

theorem erdos563NoMonochromatic {n m : ℕ} {α : ℝ} (ha : 0 ≤ α)
    {G : SimpleGraph (Fin n)} (hG : erdos563HasBalancedSubsets n m α G)
    {X : Finset (Fin n)} (hX : m ≤ X.card) :
    ¬ (G.IsClique (X : Set (Fin n)) ∨ Gᶜ.IsClique (X : Set (Fin n))) := by
  classical
  intro hc
  obtain ⟨hred,hblue⟩ := hG X hX
  have hnonneg : 0 ≤ α * (X.card.choose 2 : ℝ) := by positivity
  rcases hc with h | h
  · have heq : G.induce (X : Set (Fin n)) = ⊤ := induce_eq_top.mpr h
    have hcard :
        (G.induce (X : Set (Fin n))).edgeFinset.card = X.card.choose 2 := by
      calc
        _ = (G.induce (X : Set (Fin n))).edgeSet.ncard := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset]
        _ = (⊤ : SimpleGraph (X : Set (Fin n))).edgeSet.ncard := by rw [heq]
        _ = _ := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
          simp
    rw [hcard] at hblue
    linarith
  · have hcard : (G.induce (X : Set (Fin n))).edgeFinset.card = 0 := by
      have heq := complCliqueInduceBot h
      calc
        _ = (G.induce (X : Set (Fin n))).edgeSet.ncard := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset]
        _ = 0 := by simp [heq]
    rw [hcard, Nat.cast_zero] at hred
    exact (not_lt_of_ge hnonneg) hred

theorem finiteRamseyLowerBoundForDensity {n k : ℕ} {α : ℝ} (ha : 0 ≤ α)
    (hn : (k+k).choose k ≤ n) : k < erdos563Threshold n α := by
  classical
  obtain ⟨G,hG⟩ := erdos563Threshold_realized n α
  by_contra! h
  have hsize : (k+k).choose k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  rcases finiteRamseyBinomial G k k Finset.univ hsize with ⟨X,_,hcard,hclique⟩ | ⟨X,_,hcard,hclique⟩
  · exact erdos563NoMonochromatic ha hG (by simpa [hcard] using h) (Or.inl hclique)
  · exact erdos563NoMonochromatic ha hG (by simpa [hcard] using h) (Or.inr hclique)

theorem powerLowerBoundForDensity {n k : ℕ} {α : ℝ} (ha : 0 ≤ α)
    (hn : 4 ^ k ≤ n) : k < erdos563Threshold n α := by
  apply finiteRamseyLowerBoundForDensity ha
  calc
    (k+k).choose k ≤ 2 ^ (k+k) := Nat.choose_le_two_pow _ _
    _ = 4 ^ k := by rw [← two_mul, pow_mul]; rfl
    _ ≤ n := hn

#print axioms powerLowerBoundForDensity

theorem logarithmicLowerBoundForDensity {n : ℕ} {α : ℝ} (hn : 0 < n) (ha : 0 ≤ α) :
    Real.log (n : ℝ) / Real.log 4 < (erdos563Threshold n α : ℝ) := by
  let k := Nat.log 4 n
  have hfloor : 4 ^ k ≤ n := Nat.pow_log_le_self 4 hn.ne'
  have hnext : n < 4 ^ (k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hk := powerLowerBoundForDensity ha hfloor
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnextR : (n : ℝ) < (4 : ℝ) ^ (k+1) := by exact_mod_cast hnext
  have hlog := Real.log_lt_log hnR hnextR
  rw [Real.log_pow] at hlog
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ erdos563Threshold n α := by
    exact_mod_cast (show k+1 ≤ erdos563Threshold n α by omega)
  exact (div_lt_iff₀ (Real.log_pos (by norm_num))).2
    (hlog.trans_le (mul_le_mul_of_nonneg_right hcast (Real.log_nonneg (by norm_num))))

#print axioms logarithmicLowerBoundForDensity

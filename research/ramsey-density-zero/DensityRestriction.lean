import ThresholdReduction

open SimpleGraph
open scoped Classical

namespace RamseyDensity

theorem threshold_le_of_coloring {n m : ℕ} {α : ℝ} {G : SimpleGraph (Fin n)}
    (h : erdos563HasBalancedSubsets n m α G) : erdos563Threshold n α ≤ m :=
  Nat.sInf_le (show m ∈ {k | ∃ G, erdos563HasBalancedSubsets n k α G} from ⟨G, h⟩)

theorem threshold_mono_density (n : ℕ) {α β : ℝ} (ordered : α ≤ β) :
    erdos563Threshold n α ≤ erdos563Threshold n β := by
  obtain ⟨G, h⟩ := erdos563Threshold_realized n β
  apply threshold_le_of_coloring (G := G)
  intro X hx
  obtain ⟨lower, upper⟩ := h X hx
  have p : 0 ≤ (X.card.choose 2 : ℝ) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right ordered p).trans_lt lower,
    upper.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left ordered 1) p)⟩

theorem threshold_mono_order {n N : ℕ} (le : n ≤ N) (α : ℝ) :
    erdos563Threshold n α ≤ erdos563Threshold N α := by
  obtain ⟨G, h⟩ := erdos563Threshold_realized N α
  let e : Fin n ↪ Fin N := ⟨Fin.castLE le, Fin.castLE_injective le⟩
  let H := G.comap e
  apply threshold_le_of_coloring (G := H)
  intro X large
  let Y := X.map e
  have sameSize : Y.card = X.card := Finset.card_map e
  have isom : H.induce (X : Set (Fin n)) ≃g G.induce (Y : Set (Fin N)) := by
    let move (x : (X : Set (Fin n))) : (Y : Set (Fin N)) :=
      ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    have inj : Function.Injective move := by
      intro i j eq
      exact Subtype.ext (e.injective (congrArg Subtype.val eq))
    have onto : Function.Surjective move := by
      intro y
      obtain ⟨x, hx, hy⟩ := Finset.mem_map.mp y.property
      exact ⟨⟨x,hx⟩, Subtype.ext hy⟩
    exact ⟨Equiv.ofBijective move ⟨inj,onto⟩, Iff.rfl⟩
  have edges : (H.induce (X : Set (Fin n))).edgeFinset.card =
      (G.induce (Y : Set (Fin N))).edgeFinset.card :=
    isom.card_edgeFinset_eq
  have selected := h Y (by rwa [sameSize])
  rw [sameSize, ← edges] at selected
  exact selected

theorem density_zero_fixed_subset_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (X : Finset (Fin n)) :
    (0 < (G.induce (X : Set (Fin n))).edgeFinset.card ∧
      (G.induce (X : Set (Fin n))).edgeFinset.card < X.card.choose 2) ↔
      ¬ G.IsClique (X : Set (Fin n)) ∧ ¬ Gᶜ.IsClique (X : Set (Fin n)) := by
  let H := G.induce (X : Set (Fin n))
  have allPairs : (⊤ : SimpleGraph (X : Set (Fin n))).edgeFinset.card = X.card.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    simp
  have uniformRed : G.IsClique (X : Set (Fin n)) ↔ H = ⊤ := induce_eq_top.symm
  have uniformBlue : Gᶜ.IsClique (X : Set (Fin n)) ↔ H = ⊥ := by
    have same : Gᶜ.induce (X : Set (Fin n)) = Hᶜ := by
      ext u v
      change (u.val ≠ v.val ∧ ¬G.Adj u.val v.val) ↔ (u ≠ v ∧ ¬G.Adj u.val v.val)
      exact and_congr
        ⟨fun h eq => h (congrArg Subtype.val eq), fun h eq => h (Subtype.ext eq)⟩ Iff.rfl
    rw [← induce_eq_top, same, compl_eq_top]
  change (0 < H.edgeFinset.card ∧ H.edgeFinset.card < X.card.choose 2) ↔ _
  rw [uniformRed, uniformBlue, ← allPairs]
  constructor
  · rintro ⟨nonempty, proper⟩
    constructor
    · intro top
      have sameEdges : H.edgeFinset = (⊤ : SimpleGraph (X : Set (Fin n))).edgeFinset :=
        edgeFinset_inj.mpr top
      exact (lt_irrefl _) ((congrArg Finset.card sameEdges) ▸ proper)
    · intro bot
      simp [bot] at nonempty
  · rintro ⟨proper, nonempty⟩
    have hasEdge : H.edgeFinset.Nonempty := by
      by_contra! empty
      apply nonempty
      have : H.edgeFinset = (⊥ : SimpleGraph (X : Set (Fin n))).edgeFinset := by simpa using empty
      exact edgeFinset_inj.mp this
    refine ⟨Finset.card_pos.mpr hasEdge, Finset.card_lt_card ?_⟩
    exact (Finset.ssubset_iff_subset_ne).mpr
      ⟨edgeFinset_mono le_top, fun eq => proper (edgeFinset_inj.mp eq)⟩

theorem density_zero_balanced_iff_no_mono {n k : ℕ} (G : SimpleGraph (Fin n)) :
    erdos563HasBalancedSubsets n k 0 G ↔
      ¬ ∃ X : Finset (Fin n), X.card = k ∧
          (G.IsClique (X : Set (Fin n)) ∨ Gᶜ.IsClique (X : Set (Fin n))) := by
  constructor
  · intro balanced mono
    obtain ⟨X, size, color⟩ := mono
    exact erdos563NoMonochromatic (by norm_num) balanced (by omega) color
  · intro avoided X large
    have notMono : ¬G.IsClique (X : Set (Fin n)) ∧ ¬Gᶜ.IsClique (X : Set (Fin n)) := by
      obtain ⟨Y, sub, card⟩ := Finset.exists_subset_card_eq large
      exact ⟨fun h => avoided ⟨Y, card, Or.inl (h.subset (Finset.coe_subset.mpr sub))⟩,
        fun h => avoided ⟨Y, card, Or.inr (h.subset (Finset.coe_subset.mpr sub))⟩⟩
    obtain ⟨lower, upper⟩ := (density_zero_fixed_subset_iff G X).mpr notMono
    constructor
    · simp only [zero_mul]
      exact_mod_cast lower
    · simp only [sub_zero, one_mul]
      exact_mod_cast upper

/-- An order n forces a monochromatic k-set exactly when the zero-density
threshold at order n exceeds k. -/
theorem density_zero_strict_bound_iff {n k : ℕ} :
    k < erdos563Threshold n 0 ↔
      ∀ G : SimpleGraph (Fin n), ∃ X : Finset (Fin n), X.card = k ∧
        (G.IsClique (X : Set (Fin n)) ∨ Gᶜ.IsClique (X : Set (Fin n))) := by
  constructor
  · intro high G
    by_contra avoided
    have h := (density_zero_balanced_iff_no_mono G).mpr avoided
    exact (not_le_of_gt high) (threshold_le_of_coloring h)
  · intro all
    by_contra! lower
    obtain ⟨G,h⟩ := erdos563Threshold_realized n 0
    obtain ⟨X, size, color⟩ := all G
    exact erdos563NoMonochromatic (by norm_num) h (by omega) color

/-- The two frozen questions use the same finite diagonal Ramsey inverse at density zero. -/
theorem diagonal_ramsey_eq_first_strict_threshold (k : ℕ) :
    sInf {n : ℕ | ∀ G : SimpleGraph (Fin n), ∃ X : Finset (Fin n), X.card = k ∧
      (G.IsClique (X : Set (Fin n)) ∨ Gᶜ.IsClique (X : Set (Fin n)))} =
      sInf {n : ℕ | k < erdos563Threshold n 0} := by
  congr 1
  exact Set.ext fun _ => density_zero_strict_bound_iff.symm

end RamseyDensity

#print axioms RamseyDensity.threshold_mono_order
#print axioms RamseyDensity.threshold_mono_density
#print axioms RamseyDensity.density_zero_strict_bound_iff

#print axioms RamseyDensity.diagonal_ramsey_eq_first_strict_threshold

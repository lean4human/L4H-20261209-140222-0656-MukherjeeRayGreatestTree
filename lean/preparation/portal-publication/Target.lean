import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset

/-- Every set containing the seeds and closed under the color change rule contains every vertex. -/
def mukherjeeRayGreatestTreeIsZeroForcing {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ B : Set V, S ⊆ B →
    (∀ u w : V, u ∈ B → G.Adj u w →
      (∀ x : V, G.Adj u x → x ≠ w → x ∈ B) → w ∈ B) →
    ∀ v : V, v ∈ B

/-- The set of seeds induces a connected subgraph and forces the whole graph. -/
def mukherjeeRayGreatestTreeConnectedForcing {V : Type*} (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ mukherjeeRayGreatestTreeIsZeroForcing G (S : Set V)

/-- The size-k coefficient of the connected zero forcing polynomial. -/
noncomputable def mukherjeeRayGreatestTreeCoefficient {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V =>
    S.card = k ∧ mukherjeeRayGreatestTreeConnectedForcing G S).card

/-- The number of vertices of degree one. -/
noncomputable def mukherjeeRayGreatestTreeLeafCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // Nat.card {w : V // G.Adj v w} = 1}

/-- The first sentence of Mukherjee–Ray, Conjecture 6.1, in the form stated in §5.2. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ¬ ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V),
        T.IsTree ∧ Fintype.card V = n ∧ mukherjeeRayGreatestTreeLeafCount T = p ∧
          ∀ (W : Type) [Fintype W] (U : SimpleGraph W),
            U.IsTree → Fintype.card W = n → mukherjeeRayGreatestTreeLeafCount U = p →
            ∀ k : ℕ, mukherjeeRayGreatestTreeCoefficient U k ≤ mukherjeeRayGreatestTreeCoefficient T k

import Mathlib

/-- A circuit of the graphic matroid is the edge set of a simple cycle. -/
def CorryBookCycleSystems.IsCircuit {V : Type} (G : SimpleGraph V)
    (C : Set (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ C = p.edgeSet

/-- Every edge of a matroid cycle belongs to a circuit contained in that cycle. -/
def CorryBookCycleSystems.IsCycle {V : Type} (G : SimpleGraph V)
    (C : Set (Sym2 V)) : Prop :=
  ∀ e ∈ C, ∃ D, CorryBookCycleSystems.IsCircuit G D ∧ e ∈ D ∧ D ⊆ C

/-- The edges occurring in exactly one member of a family. -/
def CorryBookCycleSystems.uniqueUnion {V : Type}
    (F : Set (Set (Sym2 V))) : Set (Sym2 V) :=
  {e | ∃! C, C ∈ F ∧ e ∈ C}

noncomputable def CorryBookCycleSystems.corank {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet + Nat.card G.ConnectedComponent - Nat.card V

/-- A family of matroid cycles with the prescribed size and unique union property. -/
def CorryBookCycleSystems.IsCycleSystem {V : Type} (G : SimpleGraph V)
    (F : Set (Set (Sym2 V))) : Prop :=
  F.ncard = CorryBookCycleSystems.corank G ∧
  (∀ C ∈ F, CorryBookCycleSystems.IsCycle G C) ∧
  (∀ S ⊆ F, S.Nonempty →
    ∃ D, CorryBookCycleSystems.IsCircuit G D ∧ D ⊆ CorryBookCycleSystems.uniqueUnion S)

noncomputable def CorryBookCycleSystems.cycleSystemCount {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card {F : Set (Set (Sym2 V)) // CorryBookCycleSystems.IsCycleSystem G F}

/-- The two spine vertices are none and some none. -/
abbrev CorryBookCycleSystems.BookVertex (n : ℕ) := Option (Option (Fin (n - 2)))

def CorryBookCycleSystems.isSpine {α : Type} (v : Option (Option α)) : Prop :=
  v = none ∨ v = some none

def CorryBookCycleSystems.bookOn (n : ℕ) :
    SimpleGraph (CorryBookCycleSystems.BookVertex n) where
  Adj u v := u ≠ v ∧ (CorryBookCycleSystems.isSpine u ∨ CorryBookCycleSystems.isSpine v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, or_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Corry et al., Conjecture 6.5. Both the enumeration and the extremal assertion. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    CorryBookCycleSystems.cycleSystemCount (CorryBookCycleSystems.bookOn n) = (n - 1) ^ (n - 3)) ∧
  (∀ n : ℕ, 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Nat.card V = n →
    CorryBookCycleSystems.cycleSystemCount G ≤
      CorryBookCycleSystems.cycleSystemCount (CorryBookCycleSystems.bookOn n))

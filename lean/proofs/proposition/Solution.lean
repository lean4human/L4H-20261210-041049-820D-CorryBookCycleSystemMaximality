-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.Combinatorics.Graph.CycleSystems.CorryConjecture65

open D5.S3.Combinatorics.Graph.CorryCycleSystems

private noncomputable def finsetAsSet (α : Type) [Finite α] : Finset α ≃ Set α where
  toFun C := ↑C
  invFun C := C.toFinite.toFinset
  left_inv C := Finset.coe_injective (Set.Finite.coe_toFinset (Set.toFinite (C : Set α)))
  right_inv C := Set.Finite.coe_toFinset (Set.toFinite C)

/-- Read a finset of finsets as an unordered family of edge sets. -/
private noncomputable def familyAsSet (α : Type) [Finite α] :
    Finset (Finset α) ≃ Set (Set α) := by
  letI : Fintype α := Fintype.ofFinite α
  exact (finsetAsSet (Finset α)).trans (finsetAsSet α).setCongr

private theorem mem_familyAsSet {α : Type} [Finite α]
    (F : Finset (Finset α)) (C : Finset α) :
    finsetAsSet α C ∈ familyAsSet α F ↔ C ∈ F := by
  change (∃ D ∈ F, finsetAsSet α D = finsetAsSet α C) ↔ C ∈ F
  constructor
  · rintro ⟨D, hD, h⟩
    exact (finsetAsSet α).injective h ▸ hD
  · intro hC
    exact ⟨C, hC, rfl⟩

private theorem ncard_familyAsSet {α : Type} [Finite α] (F : Finset (Finset α)) :
    (familyAsSet α F).ncard = F.card := by
  let e : (↥(↑F : Set (Finset α))) ≃ (↥(familyAsSet α F)) :=
    Equiv.subtypeEquiv (finsetAsSet α) (fun C => (mem_familyAsSet F C).symm)
  rw [← Set.ncard_coe_finset F]
  exact (Set.ncard_congr' e).symm

private theorem subset_familyAsSet {α : Type} [Finite α]
    (S F : Finset (Finset α)) :
    familyAsSet α S ⊆ familyAsSet α F ↔ S ⊆ F := by
  constructor
  · intro h C hC
    exact (mem_familyAsSet F C).mp (h ((mem_familyAsSet S C).mpr hC))
  · intro h C hC
    obtain ⟨C', rfl⟩ := (finsetAsSet α).surjective C
    exact (mem_familyAsSet F C').mpr (h ((mem_familyAsSet S C').mp hC))

private theorem nonempty_familyAsSet {α : Type} [Finite α] (S : Finset (Finset α)) :
    (familyAsSet α S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨C', rfl⟩ := (finsetAsSet α).surjective C
    exact ⟨C', (mem_familyAsSet S C').mp hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨finsetAsSet α C, (mem_familyAsSet S C).mpr hC⟩

private theorem uniqueUnion_familyAsSet {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset (Finset (Sym2 V))) :
    UniqueUnion S = CorryBookCycleSystems.uniqueUnion (familyAsSet (Sym2 V) S) := by
  ext e
  change (∃! C : Finset (Sym2 V), C ∈ S ∧ e ∈ C) ↔
    ∃! C : Set (Sym2 V), C ∈ familyAsSet (Sym2 V) S ∧ e ∈ C
  constructor
  · rintro ⟨C, ⟨hC, he⟩, hu⟩
    refine ⟨finsetAsSet (Sym2 V) C, ⟨(mem_familyAsSet S C).mpr hC, he⟩, ?_⟩
    rintro D ⟨hD, heD⟩
    obtain ⟨D', rfl⟩ := (finsetAsSet (Sym2 V)).surjective D
    exact congrArg (finsetAsSet (Sym2 V)) (hu D' ⟨(mem_familyAsSet S D').mp hD, heD⟩)
  · rintro ⟨C, ⟨hC, he⟩, hu⟩
    obtain ⟨C', rfl⟩ := (finsetAsSet (Sym2 V)).surjective C
    refine ⟨C', ⟨(mem_familyAsSet S C').mp hC, he⟩, ?_⟩
    rintro D ⟨hD, heD⟩
    apply (finsetAsSet (Sym2 V)).injective
    exact hu _ ⟨(mem_familyAsSet S D).mpr hD, heD⟩

private theorem circuit_asSet {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C : Finset (Sym2 V)) :
    Circuit G C ↔ CorryBookCycleSystems.IsCircuit G (C : Set (Sym2 V)) := by
  have edgesAsSet (v : V) (p : G.Walk v v) :
      (↑p.edges.toFinset : Set (Sym2 V)) = p.edgeSet := by
    ext e
    simp [SimpleGraph.Walk.edgeSet]
  constructor
  · rintro ⟨v, p, hp, rfl⟩
    exact ⟨v, p, hp, edgesAsSet v p⟩
  · rintro ⟨v, p, hp, hC⟩
    exact ⟨v, p, hp, Finset.coe_injective ((edgesAsSet v p).trans hC.symm)⟩

private theorem cycle_asSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset (Sym2 V)) :
    IsUnionOfCircuits G C ↔ CorryBookCycleSystems.IsCycle G (C : Set (Sym2 V)) := by
  constructor
  · intro h e he
    obtain ⟨D, hDC, hD, heD⟩ := h e he
    exact ⟨(D : Set (Sym2 V)), (circuit_asSet G D).mp hD, heD, by
      intro x hx
      exact hDC hx⟩
  · intro h e he
    obtain ⟨D, hD, heD, hDC⟩ := h e he
    obtain ⟨D', rfl⟩ := (finsetAsSet (Sym2 V)).surjective D
    refine ⟨D', ?_, (circuit_asSet G D').mpr hD, heD⟩
    intro x hx
    exact hDC hx

private theorem system_asSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Finset (Sym2 V))) :
    IsCycleSystem G F ↔ CorryBookCycleSystems.IsCycleSystem G (familyAsSet (Sym2 V) F) := by
  constructor
  · rintro ⟨hcard, hcycles, hunion⟩
    refine ⟨(ncard_familyAsSet F).trans hcard, ?_, ?_⟩
    · intro C hC
      obtain ⟨C', rfl⟩ := (finsetAsSet (Sym2 V)).surjective C
      exact (cycle_asSet G C').mp (hcycles C' ((mem_familyAsSet F C').mp hC))
    · intro S hSF hS
      obtain ⟨S', rfl⟩ := (familyAsSet (Sym2 V)).surjective S
      obtain ⟨D, hD, hsub⟩ :=
        hunion S' ((subset_familyAsSet S' F).mp hSF) ((nonempty_familyAsSet S').mp hS)
      rw [uniqueUnion_familyAsSet S'] at hsub
      exact ⟨(D : Set (Sym2 V)), (circuit_asSet G D).mp hD, hsub⟩
  · rintro ⟨hcard, hcycles, hunion⟩
    refine ⟨(ncard_familyAsSet F).symm.trans hcard, ?_, ?_⟩
    · intro C hC
      exact (cycle_asSet G C).mpr (hcycles _ ((mem_familyAsSet F C).mpr hC))
    · intro S hSF hS
      obtain ⟨D, hD, hsub⟩ :=
        hunion (familyAsSet (Sym2 V) S) ((subset_familyAsSet S F).mpr hSF)
          ((nonempty_familyAsSet S).mpr hS)
      obtain ⟨D', rfl⟩ := (finsetAsSet (Sym2 V)).surjective D
      rw [← uniqueUnion_familyAsSet S] at hsub
      exact ⟨D', (circuit_asSet G D').mpr hD, hsub⟩

private theorem count_asSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cycleSystemCount G = CorryBookCycleSystems.cycleSystemCount G := by
  let e : CycleSystems G ≃
      {F : Set (Set (Sym2 V)) // CorryBookCycleSystems.IsCycleSystem G F} :=
    Equiv.subtypeEquiv (familyAsSet (Sym2 V)) (system_asSet G)
  exact Nat.card_congr e

private theorem books_eq (n : ℕ) : CorryBookCycleSystems.bookOn n = bookOn n := by
  ext u v
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp [CorryBookCycleSystems.bookOn, CorryBookCycleSystems.isSpine, bookOn, book]

/-- The fixed upstream counterexample refutes the full frozen conjunction. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Combinatorics.Graph.CorryCycleSystems.result
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [count_asSet, ← books_eq]
    exact h.1 n hn
  · intro n hn V _ _ G hV
    rw [count_asSet G, count_asSet (bookOn n), ← books_eq]
    exact h.2 n hn V G hV

import AtlasCoeffEncode

namespace Q473Plus.Effect.Atlas.Query

private theorem mapEncodedList {A B : Type} (l : List B) (v : Fin l.length → A)
    (h : A → B) (eq : ∀ i, h (v i) = l.get i) : (List.ofFn v).map h = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_ofFn]
    exact eq ⟨i, hi'⟩

theorem encodeComplexGraph (K : Type) [Field K] [Algebra K ℂ] {n m : ℕ}
    (E : List (Formula ℂ (Fin n))) (F : List (Formula ℂ (Fin m)))
    (w : Formula ℂ (Fin n)) (G : Fin n → Formula ℂ (Fin m)) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ,
      ∃ E' : List (Formula K (Fin n ⊕ Fin c)), ∃ F' : List (Formula K (Fin m ⊕ Fin c)),
      ∃ w' : Formula K (Fin n ⊕ Fin c), ∃ G' : Fin n → Formula K (Fin m ⊕ Fin c),
        E'.map (specializeGraphParameter z) = E ∧
        F'.map (specializeGraphParameter z) = F ∧
        specializeGraphParameter z w' = w ∧
        ∀ i, specializeGraphParameter z (G' i) = G i := by
  let arity : (Option (Fin E.length) ⊕ (Fin F.length ⊕ Fin n)) → ℕ :=
    Sum.elim (fun _ => n) (fun _ => m)
  let p : ∀ i, Formula ℂ (Fin (arity i)) := by
    intro i
    cases i with
    | inl j => exact j.elim w E.get
    | inr j => exact Sum.elim F.get G j
  obtain ⟨c, z, f, hf⟩ := encodeComplexFamily K arity p
  refine ⟨c, z, List.ofFn (fun i : Fin E.length => f (.inl (Option.some i))),
    List.ofFn (fun i : Fin F.length => f (.inr (.inl i))),
    f (.inl none), (fun i => f (.inr (.inr i))), ?_, ?_, hf (.inl none),
    fun i => hf (.inr (.inr i))⟩
  · exact mapEncodedList (A := Formula K (Fin n ⊕ Fin c)) E
      (fun i => f (.inl (Option.some i))) (specializeGraphParameter z)
      (fun i => hf (.inl (Option.some i)))
  · exact mapEncodedList (A := Formula K (Fin m ⊕ Fin c)) F
      (fun i => f (.inr (.inl i))) (specializeGraphParameter z)
      (fun i => hf (.inr (.inl i)))

#print axioms encodeComplexGraph
end Q473Plus.Effect.Atlas.Query

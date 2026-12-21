import TateNative58Degree
namespace Q473Plus.Cad.Fiber7
theorem chooseConjugators983 {I C : Type} {G : I → Type}
    [Group C] [∀ i, Group (G i)] (ρ : ∀ i, G i →* C)
    (T : Set (Subgroup C)) (ht : T.Finite)
    (h : ∀ i, ∃ a : C, ((MulAut.conj a).toMonoidHom.comp (ρ i)).range ∈ T) :
    ∃ a : I → C,
      (∀ i, ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range ∈ T) ∧
      (Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range)).Finite := by
  choose a ha using h
  refine ⟨a, ha, ht.subset ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ha i
end Q473Plus.Cad.Fiber7

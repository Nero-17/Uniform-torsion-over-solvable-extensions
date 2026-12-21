import TateNative58Degree
namespace Q473Plus.Cad.Fiber7
variable {I C : Type} [Group C] [Finite C]
theorem boundedInternalFinite98 (U : Subgroup C) (d : ℕ) :
    {H : Subgroup U | H.FiniteIndex ∧ H.index ≤ d}.Finite :=
  Set.toFinite _

theorem normalizedImageFinite98 {G : I → Type} [∀ i, Group (G i)]
    (ρ : ∀ i, G i →* C) (a : I → C) :
    (Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range)).Finite :=
  Set.toFinite _
end Q473Plus.Cad.Fiber7

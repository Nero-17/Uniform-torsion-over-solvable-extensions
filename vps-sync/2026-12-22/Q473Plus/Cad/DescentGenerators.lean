import Mathlib
namespace Q473Plus.Cad
open Set
theorem descended_generators {K k R T S : Type} [Field K] [Field k] [Algebra K k]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    [CommRing T] [Algebra R T] [Module.Finite R T] [Algebra K T] [IsScalarTower K R T]
    [CommRing S] [Algebra K S] [Algebra k S] [IsScalarTower K k S]
    (f : T →ₐ[K] S) (span : Algebra.adjoin k (Set.range f) = ⊤) :
    ∃ n : ℕ, ∃ a : Fin n → T, Algebra.adjoin k (Set.range (f ∘ a)) = ⊤ := by
  classical
  let _ : Algebra.FiniteType K T := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K R) (Module.Finite.finiteType T)
  obtain ⟨s,hs⟩ := (Algebra.FiniteType.out (R := K) (A := T))
  let a : Fin s.card → T := fun i => s.equivFin.symm i
  let U := Algebra.adjoin k (Set.range (f ∘ a))
  have top : (U.restrictScalars K).comap f = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    change f x ∈ U
    exact Algebra.subset_adjoin ⟨s.equivFin ⟨x,hx⟩,by simp [a]⟩
  refine ⟨s.card,a,top_unique ?_⟩
  rw [← span]
  apply Algebra.adjoin_le
  rintro _ ⟨x,rfl⟩
  change x ∈ (U.restrictScalars K).comap f
  rw [top]; trivial

end Q473Plus.Cad

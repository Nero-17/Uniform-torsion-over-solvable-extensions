import Mathlib
namespace Q473Plus.Cad

theorem fibre_base {k R₀ R S T A : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (j : R₀ → R) (span : Algebra.adjoin k (Set.range j) = ⊤)
    (base : R →+* k) (scalars : ∀ a, base (algebraMap k R a) = a)
    (v : S →ₐ[k] k) (ι : T → S) (ψ : T → A) (y : A → k)
    (ev : ∀ z, v (ι z) = y (ψ z)) (m : R₀ → T)
    (comm : ∀ a, algebraMap R S (j a) = ι (m a))
    (fibre : ∀ a, y (ψ (m a)) = base (j a)) :
    ∀ r, v (algebraMap R S r) = base r := by
  intro r
  have hr : r ∈ Algebra.adjoin k (Set.range j) := by rw [span]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem r h =>
    obtain ⟨a,rfl⟩ := h
    rw [comm,ev,fibre]
  | algebraMap a =>
    rw [← IsScalarTower.algebraMap_apply k R S, v.commutes, scalars]
    rfl
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,map_mul,ha,hb]

end Q473Plus.Cad


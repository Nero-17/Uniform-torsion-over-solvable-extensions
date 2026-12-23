import Mathlib

namespace Q473.Surface772
open Filter Topology

-- Q n is the image of the restricted reduction map at depth n.
variable {U : Type} [Group U] [TopologicalSpace U] [T1Space U]
  {Q : ℕ → Type} [∀ n, Group (Q n)] [∀ n, Finite (Q n)]
  [∀ n, TopologicalSpace (Q n)] [∀ n, DiscreteTopology (Q n)]

theorem tower (p : ℕ) (hp : Odd p)
    (pro : ∀ (A : Type) [Group A] [Finite A] [TopologicalSpace A]
      [DiscreteTopology A] (g : U →* A), Continuous g →
      Function.Surjective g → IsPGroup p A)
    (q : ∀ n, U →* Q n) (hc : ∀ n, Continuous (q n))
    (hs : ∀ n, Function.Surjective (q n))
    (depth : ∀ V : Set U, IsOpen V → 1 ∈ V →
      ∃ n, ∀ x, q n x = 1 → x ∈ V)
    {D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (two : Nat.card D = 2) (f : U →* D) (hf : Continuous f) :
    (∀ n, IsPGroup p (Q n)) ∧
    (∀ x, (∀ n, q n x = 1) → x = 1) ∧
    (∀ V : Set U, V ∈ 𝓝 (1 : U) ↔ ∃ n, ((q n).ker : Set U) ⊆ V) ∧
    (∃ n, ∃ g : Q n →* D, f = g.comp (q n)) ∧
    (∀ x, f x = 1) := by
  have hP : ∀ n, IsPGroup p (Q n) := fun n => pro (Q n) (q n) (hc n) (hs n)
  refine ⟨hP, ?_, ?_, ?_⟩
  · intro x hx
    by_contra h
    obtain ⟨n, hn⟩ := depth {x}ᶜ isClosed_singleton.isOpen_compl
      (show (1 : U) ≠ x from Ne.symm h)
    exact hn x (hx n) rfl
  · intro V
    constructor
    · intro hv
      obtain ⟨W, sub, ho, hw⟩ := mem_nhds_iff.mp hv
      obtain ⟨n, hn⟩ := depth W ho hw
      exact ⟨n, fun x hx => sub (hn x hx)⟩
    · rintro ⟨n, hn⟩
      have ho : IsOpen ((q n) ⁻¹' {1}) := (isOpen_discrete _).preimage (hc n)
      exact mem_of_superset (ho.mem_nhds (show (1 : U) ∈ (q n) ⁻¹' {1} from map_one (q n))) hn
  · obtain ⟨n, hn⟩ := depth (f ⁻¹' {1})
      ((isOpen_discrete _).preimage hf) (map_one f)
    have trivial : ∀ x, f x = 1 := by
      intro x
      obtain ⟨k, hk⟩ := hP n (q n x)
      have he : f (x ^ (p ^ k)) = 1 := hn _ (by rw [map_pow, hk])
      rw [map_pow] at he
      have sq : f x ^ 2 = 1 := by
        rw [← two]
        exact pow_card_eq_one'
      obtain ⟨m, hm⟩ := (show Odd (p ^ k) from hp.pow)
      rw [hm, pow_add, pow_mul, sq, one_pow, one_mul, pow_one] at he
      exact he
    refine ⟨⟨n, 1, ?_⟩, trivial⟩
    ext x
    exact trivial x

end Q473.Surface772

import Mathlib

namespace Q473.Descent1395

theorem finite_polarized {A I : Type} [Finite I]
    (col : A → I → I → ℤ) (inj : Function.Injective col)
    (Q : (I → ℤ) → ℤ) (length : I → ℤ)
    (preserve : ∀ a j, Q (col a j) = length j)
    (bound : ∀ n : ℤ, ∃ B : ℤ, ∀ v, Q v = n → ∀ i, |v i| ≤ B) :
    Finite A := by
  classical
  choose B hb using bound
  let f : A → ((j : I) → I → Set.Icc (-(B (length j))) (B (length j))) :=
    fun a j i => ⟨col a j i, abs_le.mp (hb _ _ (preserve a j) i)⟩
  apply Finite.of_injective f
  intro a b h
  apply inj
  funext j i
  exact congrArg Subtype.val (congrFun (congrFun h j) i)

theorem descend {A Γ X Y T : Type} [Group A] [Finite A] [AddCommGroup T]
    (N : ℕ) (div : 3 ∣ N) (delta : Γ → A) (act : A → T → T)
    (fixed : ∀ g t, N • t = 0 → act (delta g) t = t)
    (rigid : ∀ a, IsOfFinOrder a → (∀ t, (3 : ℕ) • t = 0 → act a t = t) → a = 1)
    (f : X ≃ Y) (conj : Γ → X ≃ Y)
    (diff : ∀ g, delta g = 1 → conj g = f)
    (defined : (Y → X) → Prop)
    (descent : ∀ u : Y → X, (∀ g, ⇑(conj g).symm = u) → defined u) :
    (∀ g, delta g = 1) ∧ defined f.symm := by
  have hd : ∀ g, delta g = 1 := by
    intro g
    apply rigid _ (isOfFinOrder_of_finite _)
    intro t ht
    apply fixed
    obtain ⟨m, rfl⟩ := div
    rw [Nat.mul_comm, mul_smul, ht, smul_zero]
  refine ⟨hd, descent _ ?_⟩
  intro g
  rw [diff g (hd g)]

end Q473.Descent1395

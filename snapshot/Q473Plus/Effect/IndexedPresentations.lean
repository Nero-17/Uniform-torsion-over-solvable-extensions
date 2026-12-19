import Q473Plus.Effect.AllPresentations
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

def indexedPresentations [DecidableEq S] [Encodable K]
    (B : Fin l → Subalgebra K S) (v : Fin l → S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun i => v i / v q))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (back : J → Σ q, I q) (inv : ∀ j, idx (back j).1 (back j).2 = j)
    (cuts : ∀ q, I q → B q) (nz : ∀ q i, (cuts q i : S) ≠ 0)
    (A : J → Subalgebra K S)
    (loc : ∀ q i, A (idx q i) = Algebra.adjoin K (insert (cuts q i : S)⁻¹ (B q : Set S)))
    (E : Fin l → List (Formula K (Fin l))) (rel : ∀ q, relations (fun i => v i / v q) (E q)) :
    Σ y : ∀ j, Fin (l+1) → A j, {eqs : J → List (Formula K (Fin (l+1))) //
      (∀ j, Algebra.adjoin K (Set.range (y j)) = ⊤) ∧ ∀ j, relations (y j) (eqs j)} := by
  let F := fun j : J => localPresentation (A j) (B (back j).1)
    (fun i => v i / v (back j).1) (cuts (back j).1 (back j).2)
    (nz (back j).1 (back j).2) (coord (back j).1)
    ((congrArg A (inv j)).symm.trans (loc _ _)) (E (back j).1) (rel (back j).1)
  exact ⟨fun j => (F j).1,fun j => (F j).2.val,fun j => (F j).2.property.2.1,
    fun j => (F j).2.property.2.2⟩
end Q473Plus.Effect.Payload

import Q473Plus.Effect.LocalProgram
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {l : ℕ}

def allPresentations [DecidableEq S] [Encodable K]
    (B : Fin l → Subalgebra K S) (v : Fin l → S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun i => v i / v q))
    {I : Fin l → Type} (cuts : ∀ q, I q → B q) (nz : ∀ q i, (cuts q i : S) ≠ 0)
    (A : (Σ q, I q) → Subalgebra K S)
    (loc : ∀ q i, A ⟨q,i⟩ = Algebra.adjoin K (insert (cuts q i : S)⁻¹ (B q : Set S)))
    (E : Fin l → List (Formula K (Fin l))) (rel : ∀ q, relations (fun i => v i / v q) (E q)) :
    Σ y : ∀ j, Fin (l+1) → A j, {eqs : (Σ q, I q) → List (Formula K (Fin (l+1))) //
      (∀ j, Algebra.adjoin K (Set.range (y j)) = ⊤) ∧ ∀ j, relations (y j) (eqs j)} := by
  let F := fun j : Σ q, I q => localPresentation (A j) (B j.1)
    (fun i => v i / v j.1) (cuts j.1 j.2) (nz j.1 j.2) (coord j.1)
    (loc j.1 j.2) (E j.1) (rel j.1)
  exact ⟨fun j => (F j).1,fun j => (F j).2.val,fun j => (F j).2.property.2.1,
    fun j => (F j).2.property.2.2⟩
end Q473Plus.Effect.Payload

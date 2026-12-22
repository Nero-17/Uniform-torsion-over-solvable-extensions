import Q473Plus.Effect.UnitCode
import Q473Plus.Effect.JointStage
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [DecidableEq J]
    [Encodable J] [DecidableEq S] {n : ℕ}
    (A : J → Subalgebra K S) (enum : ∀ j, ℕ → A j)

def coverCode (w : Fin n → S × (∀ j, A j)) (k : ℕ) : Bool :=
  let u := (Encodable.decode (α := J → ℕ) k).getD 0
  decide (∀ j, unitCode (enum j) (fun i => (w i).2 j) (u j) = true)

theorem coverCode_spec [∀ j, Algebra.FiniteType K (A j)]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (onto : ∀ j, Function.Surjective (enum j))
    (w : Fin n → S × (∀ j, A j)) :
    (∃ k, coverCode A enum w k = true) ↔
    ∀ j, ¬ ∃ f : A j →ₐ[K] Ω, ∀ i, f ((w i).2 j) = 0 := by
  constructor
  · rintro ⟨k,h⟩ j
    unfold coverCode at h
    exact (unitCode_spec Ω (enum j) (onto j) _).mp ⟨_,of_decide_eq_true h j⟩
  · intro h
    choose u hu using fun j =>
      (unitCode_spec Ω (enum j) (onto j) (fun i => (w i).2 j)).mpr (h j)
    refine ⟨Encodable.encode u,?_⟩
    unfold coverCode
    rw [Encodable.encodek,Option.getD_some]
    exact decide_eq_true hu
end Q473Plus.Effect

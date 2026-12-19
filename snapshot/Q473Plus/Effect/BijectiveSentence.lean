import Q473Plus.Effect.QueryEqual
import Q473Plus.Effect.TransferChecks
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m : ℕ}

def bijectiveSentence (one : R) (target : Query R (Fin m))
    (graph : Query R (Fin n ⊕ Fin m)) : Query R Empty :=
  .all m (.imp (rename Sum.inl target) (.some n (.both
    (rename (Sum.map id Sum.inl) graph)
    (.all n (.imp (rename (Sum.map id (fun i => Sum.inr (Sum.inl i))) graph)
      (equal one Sum.inl (fun i => Sum.inr (Sum.inl i))))))))

theorem bijectiveSentence_spec (c : R → k) (one : R) (target : Query R (Fin m))
    (graph : Query R (Fin n ⊕ Fin m)) :
    holds c (bijectiveSentence one target graph) (Empty.elim : Empty → Ω) ↔
      ∀ y : Fin m → Ω, holds c target y → ∃! x, holds c graph (Sum.elim x y) := by
  simp only [bijectiveSentence,holds,holds_rename,holds_equal]
  apply forall_congr'
  intro y
  apply imp_congr Iff.rfl
  unfold ExistsUnique
  apply exists_congr
  intro x
  have eq : Sum.elim x (Sum.elim y (Empty.elim : Empty → Ω)) ∘
      Sum.map id Sum.inl = Sum.elim x y := by funext j;cases j <;> rfl
  rw [eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  have ez : Sum.elim z (Sum.elim x (Sum.elim y (Empty.elim : Empty → Ω))) ∘
      Sum.map id (fun i => Sum.inr (Sum.inl i)) = Sum.elim z y := by
    funext j;cases j <;> rfl
  rw [ez]
  rfl
theorem transfer_unique (c : R → k) (one : R) (target : Query R (Fin m))
    (graph : Query R (Fin n ⊕ Fin m)) (solver : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → L))
    [IsAlgClosed k] [IsAlgClosed Ω]
    (base : ∀ y : Fin m → k, holds c target y → ∃! x, holds c graph (Sum.elim x y)) :
    ∀ y : Fin m → Ω, holds c target y → ∃! x, holds c graph (Sum.elim x y) :=
  (bijectiveSentence_spec c one target graph).mp ((correct Ω _).mp
    ((correct k _).mpr ((bijectiveSentence_spec c one target graph).mpr base)))

end Q473Plus.Effect.Atlas.Query

import SearchLift19Query
import SearchProject19Images
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Project19
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s : ℕ}

def childTest (g h : Query K (Fin r ⊕ Fin p)) : Query K Empty :=
  .all p (.all r (.imp (rename (Sum.map id Sum.inl) g)
    (rename (Sum.map id Sum.inl) h)))

theorem childTest_spec (g h : Query K (Fin r ⊕ Fin p)) :
    holds id (childTest g h) (Empty.elim : Empty → Ω) ↔
    ∀ x : Fin p → Ω, ∀ y : Fin r → Ω,
      holds id g (Sum.elim y x) → holds id h (Sum.elim y x) := by
  rw [childTest,holds]
  apply forall_congr'
  intro x
  rw [holds]
  apply forall_congr'
  intro y
  have re : (Sum.elim y (Sum.elim x (Empty.elim : Empty → Ω))) ∘
      (Sum.map (id : Fin r → Fin r) (Sum.inl : Fin p → Fin p ⊕ Empty)) =
      Sum.elim y x := by
    funext j
    cases j <;> rfl
  rw [holds,holds_rename,holds_rename,re]

def liftTests (d : ℕ) (dom : Query K (Fin p)) (l : Query K (Fin r ⊕ Fin s))
    (π : Fin s → Fin p) (g child : Query K (Fin r ⊕ Fin p)) : List (Query K Empty) :=
  [fibreLeaf 1 l d, totalQuery dom g, fibreLeaf 1 g 1,
   childTest g (.both (rename (Sum.map id π) l) child)]

theorem liftTests_sound (d : ℕ) (dom : Query K (Fin p)) (l : Query K (Fin r ⊕ Fin s))
    (π : Fin s → Fin p) (g child : Query K (Fin r ⊕ Fin p))
    (ok : ∀ q ∈ liftTests d dom l π g child, holds id q (Empty.elim : Empty → Ω)) :
    (∀ u : Fin s → Ω, ¬ ∃ f : Fin (d+1) → (Fin r → Ω), Function.Injective f ∧
      ∀ i, holds id l (Sum.elim (f i) u)) ∧
    (∀ x : Fin p → Ω, holds id dom x →
      (∃! y : Fin r → Ω, holds id g (Sum.elim y x)) ∧
      ∀ y, holds id g (Sum.elim y x) →
        holds id l (Sum.elim y (x ∘ π)) ∧ holds id child (Sum.elim y x)) := by
  constructor
  · rintro u ⟨f,hi,hf⟩
    exact (fibreLeaf_spec id (1 : K) rfl l d).mp
      (ok _ (by simp [liftTests])) u (fun ij => f ij.1 ij.2) ⟨hf,hi⟩
  · intro x hx
    have ht := ok (totalQuery dom g) (by simp [liftTests])
    have hs := ok (fibreLeaf 1 g 1) (by simp [liftTests])
    have outside : holds id (outsideQuery g (.atom (.zero (.coeff 0))))
        (Empty.elim : Empty → Ω) := by
      simp [outsideQuery,holds,holds_rename,Test.holds,Formula.poly]
    refine ⟨(image_spec dom g _ ht hs outside x hx).1,?_⟩
    intro y hy
    have h := (childTest_spec g (.both (rename (Sum.map id π) l) child)).mp
      (ok _ (by simp [liftTests])) x y hy
    have he : (Sum.elim y x) ∘ Sum.map (id : Fin r → Fin r) π = Sum.elim y (x ∘ π) := by
      funext j
      cases j <;> rfl
    rw [holds,holds_rename,he] at h
    exact h

#print axioms liftTests_sound
end Q473Plus.Effect.FiniteProof.Lift19

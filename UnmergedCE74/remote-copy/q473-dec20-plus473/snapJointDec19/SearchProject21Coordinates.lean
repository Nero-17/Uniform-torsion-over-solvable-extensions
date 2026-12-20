import SearchProject21Diagram
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
open scoped Classical
variable {A K : Type} [Field K]

noncomputable def Diagram.reject (d : Diagram K) (m : ℕ)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure K)
    (xs : List ℕ) : Finset ℕ :=
  (Finset.range m).filter fun j => holds id (d.rows xs.length).child (row xs j)

theorem realizeCoordinates (occ : A → ℕ → Prop) (b : A) (fs : List A)
    (d : Diagram K) (m : ℕ) (op : List ℕ → Prop)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure K)
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure K) → ¬ op [] → occ b m)
    (child : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      occ (fs[xs.length]?.getD b) (d.reject m row xs).card)
    (prefixOK : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      ∀ j < m, holds id (d.rows xs.length).prior (row xs j) ∧
        holds id (d.rows xs.length).source (row xs j) ∧
        (op (j :: xs) ↔ holds id (d.rows xs.length).nextOpen (row xs j)))
    (coord : List ℕ → Fin d.p → AlgebraicClosure K)
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x < m) →
      op xs → holds id d.dom (coord xs))
    {G T : Type} (act : G → (Fin d.r → AlgebraicClosure K) → Fin d.r → AlgebraicClosure K)
    (stable : ∀ xs σ y, holds id d.graph (Sum.elim y (coord xs)) →
      holds id d.graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin d.r → AlgebraicClosure K)) (exception : T → Set (Fin d.r → AlgebraicClosure K))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id d.outside y → y ∈ target ∧ y ∉ exception t) :
    Realized occ b fs d m := by
  have hr : Realized occ b fs d (Finset.range m).card := by
    refine Realized.mk (Finset.range m) op (d.reject m row) ?_ ?_ coord ?_ act stable
      target exception receipt t checked sound off
    · simpa only [Finset.card_range] using small
    · intro xs hl hx ho
      have hlt : ∀ x ∈ xs, x < m := fun x h => Finset.mem_range.mp (hx x h)
      refine ⟨child xs hl hlt ho, Finset.filter_subset _ _, ?_⟩
      intro j hj
      obtain ⟨hp,hs,hn⟩ := prefixOK xs hl hlt ho j (Finset.mem_range.mp hj)
      refine ⟨row xs j,hp,?_,hs,hn⟩
      simp only [Diagram.reject,Finset.mem_filter,hj,true_and]
    · intro xs hl hx ho
      exact top xs hl (fun x h => Finset.mem_range.mp (hx x h)) ho
  simpa only [Finset.card_range] using hr

#print axioms realizeCoordinates
end Q473Plus.Effect.FiniteProof.Project19

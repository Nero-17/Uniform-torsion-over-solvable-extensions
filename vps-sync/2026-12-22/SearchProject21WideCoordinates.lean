import SearchProject21Index
import SearchProject21Coordinates

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query
open scoped Classical
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)


structure ImageCoordinates (a : wideNode J D) (s : Finset ℕ) where
  base : baseIndex a.1 → F a.2.1
  point : ℕ → pointIndex J a.1 → F a.2.1
  inj : Set.InjOn point (↑s : Set ℕ)
  sat : ∀ j ∈ s, widePoint J F cs f N a base (point j)

variable {K : Type} [Field K]
theorem realizeWideCoordinates (b : wideNode J D) (fs : List (wideNode J D))
    (d : Diagram K) (m : ℕ) (op : List ℕ → Prop)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure K)
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure K) → ¬ op [] →
      Nonempty (ImageCoordinates J F cs f N b (Finset.range m)))
    (child : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      Nonempty (ImageCoordinates J F cs f N (fs[xs.length]?.getD b) (d.reject m row xs)))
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
    Realized (wideOccurs J F cs f N) b fs d m := by
  refine realizeCoordinates _ b fs d m op row ?_ ?_ prefixOK coord top act stable
    target exception receipt t checked sound off
  · intro h ho
    obtain ⟨p⟩ := small h ho
    simpa only [Finset.card_range] using
      wideImage J F cs f N b (Finset.range m) p.base p.point p.inj p.sat
  · intro xs hl hx ho
    obtain ⟨p⟩ := child xs hl hx ho
    exact wideImage J F cs f N _ _ p.base p.point p.inj p.sat

#print axioms realizeWideCoordinates
end Q473Plus.Effect.FiniteProof.Project19

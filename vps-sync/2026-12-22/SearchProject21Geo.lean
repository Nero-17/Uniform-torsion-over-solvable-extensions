import SearchProject21Reject
import SearchProject21Transport

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query
open scoped Classical
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)



variable {K : Type} [Field K]

structure RowTransport (a b : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m)) (keep : ℕ → Prop) where
  base : baseIndex b.1 → F b.2.1
  idx : pointIndex J b.1 ≃ pointIndex J a.1
  emb : F a.2.1 →+* F b.2.1
  sat : ∀ j < m, widePoint J F cs f N a p.base (p.point j) → keep j →
    widePoint J F cs f N b base (transportPoint J F a b idx emb (p.point j))

inductive GeoInput (a b : wideNode J D) (fs : List (wideNode J D)) (d : Diagram K)
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m)) : Prop where
  | mk (op : List ℕ → Prop)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure K)
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure K) → ¬ op [] →
      Nonempty (RowTransport J F cs f N a b m p (fun _ => True)))
    (child : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      Nonempty (RowTransport J F cs f N a (fs[xs.length]?.getD b) m p
        (fun j => holds id (d.rows xs.length).child (row xs j))))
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
    GeoInput a b fs d m p

theorem geoOfInput (a b : wideNode J D) (fs : List (wideNode J D)) (d : Diagram K)
    (inputs : ∀ m (p : ImageCoordinates J F cs f N a (Finset.range m)),
      GeoInput J F cs f N a b fs d m p)
    (m : ℕ) (h : wideOccurs J F cs f N a m) :
    Realized (wideOccurs J F cs f N) b fs d m := by
  obtain ⟨p⟩ := imageInput J F cs f N a m h
  cases inputs m p with
  | @mk op row small child prior coord top G T act stable target exception receipt t checked sound off =>
    refine realizeWideCoordinates J F cs f N b fs d m op row ?_ ?_ prior coord top act stable
      target exception receipt t checked sound off
    · intro hb ho
      obtain ⟨r⟩ := small hb ho
      let move := transportPoint J F a b r.idx r.emb
      exact ⟨⟨r.base,fun j => move (p.point j),
        fun _ hi _ hj eq => p.inj hi hj (move.injective eq),
        fun j hj => r.sat j (Finset.mem_range.mp hj) (p.sat j hj) trivial⟩⟩
    · intro xs hl hx ho
      obtain ⟨r⟩ := child xs hl hx ho
      exact rejectImage J F cs f N a m p d row xs _ r.base
        (transportPoint J F a _ r.idx r.emb) r.sat

#print axioms geoOfInput
end Q473Plus.Effect.FiniteProof.Project19

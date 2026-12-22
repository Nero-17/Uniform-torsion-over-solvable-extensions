import SearchProject21Current
import SearchProject21Base
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)




theorem currentGeo (a : wideNode J D) (fs : List (wideNode J D)) (d : Diagram (F a.2.1))
    (m : ℕ) (p : ImageCoordinates J F cs f N a (Finset.range m))
    (E G₀ : List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1)))
    {n : ℕ} (baseSlots : (baseIndex a.1 ⊕ pointIndex J a.1) ≃ Fin n)
    (op : List ℕ → Prop)
    (row : ∀ xs : List ℕ, ℕ → Fin (d.rows xs.length).width → AlgebraicClosure (F a.2.1))
    (small : holds id d.base (Empty.elim : Empty → AlgebraicClosure (F a.2.1)) → ¬ op [] →
      ∀ j < m, holds id (rowFormula (layerCoeff F cs f N a.2.1) baseSlots E G₀)
        (flatRow baseSlots (Sum.elim p.base (p.point j))))
    (u : ℕ → ProjectedTable J a)
    (slots : ∀ i, baseIndex (u i).key ⊕ pointIndex J (u i).key → Fin (d.rows i).width)
    (src : ∀ i, baseIndex a.1 ⊕ pointIndex J a.1 → Fin (d.rows i).width)
    (binding : ∀ i < fs.length, fs[i]?.getD (restrictTable J a E G₀) = (u i).node ∧
      (d.rows i).child = (u i).query F cs f N (slots i) ∧
      (d.rows i).source = rowFormula (layerCoeff F cs f N a.2.1) (src i) a.2.2.1 a.2.2.2)
    (base : ∀ xs : List ℕ, baseIndex (u xs.length).key → F a.2.1)
    (compat : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x < m) → op xs →
      ∀ j < m, row xs j ∘ slots xs.length = algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘
        Sum.elim (base xs) (p.point j ∘ (u xs.length).idx) ∧
        row xs j ∘ src xs.length = algebraMap (F a.2.1) (AlgebraicClosure (F a.2.1)) ∘
          Sum.elim p.base (p.point j) ∧
        holds id (d.rows xs.length).prior (row xs j) ∧
        (op (j :: xs) ↔ holds id (d.rows xs.length).nextOpen (row xs j)))
    (coord : List ℕ → Fin d.p → AlgebraicClosure (F a.2.1))
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x < m) →
      op xs → holds id d.dom (coord xs))
    {G T : Type} (act : G → (Fin d.r → AlgebraicClosure (F a.2.1)) → Fin d.r → AlgebraicClosure (F a.2.1))
    (stable : ∀ xs σ y, holds id d.graph (Sum.elim y (coord xs)) →
      holds id d.graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin d.r → AlgebraicClosure (F a.2.1))) (exception : T → Set (Fin d.r → AlgebraicClosure (F a.2.1)))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id d.outside y → y ∈ target ∧ y ∉ exception t) :
    GeoInput J F cs f N a (restrictTable J a E G₀) fs d m p := by
  refine GeoInput.mk op row ?_ ?_ ?_ coord top act stable target exception receipt t checked sound off
  · intro hb ho
    exact restrictedBase J F cs f N a m p E G₀ baseSlots (small hb ho)
  · intro xs hl hx ho
    obtain ⟨hb,hq,_⟩ := binding _ hl
    rw [hb,hq]
    exact (u xs.length).transport F cs f N p (base xs) (slots _) (row xs)
      (fun j hj => (compat xs hl hx ho j hj).1)
  · intro xs hl hx ho j hj
    obtain ⟨_,hc,hp,hn⟩ := compat xs hl hx ho j hj
    refine ⟨hp,?_,hn⟩
    rw [(binding _ hl).2.2]
    exact (rowFormula_spec _ _ _ _ _ _ hc).mpr (p.sat j (Finset.mem_range.mpr hj))

#print axioms currentGeo
end Q473Plus.Effect.FiniteProof.Project19

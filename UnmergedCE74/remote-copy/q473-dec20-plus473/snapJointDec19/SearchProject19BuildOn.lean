import SearchProject19Rows
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {A K : Type} [Field K] {p r : ℕ}

theorem buildOn (occ : A → ℕ → Prop) (b : A) (fs : List A)
    (base : Query K Empty) (rows : ℕ → Row K)
    (dom : Query K (Fin p)) (graph : Query K (Fin r ⊕ Fin p))
    (outside : Query K (Fin r))
    (hv : (imageTests base (fun i => (rows i).fwd) (fun i => (rows i).bwd)
      dom graph outside).Valid fs.length)
    (s : Finset ℕ) (op : List ℕ → Prop) (bad : List ℕ → Finset ℕ)
    (small : holds id base (Empty.elim : Empty → AlgebraicClosure K) → ¬ op [] → occ b s.card)
    (child : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
      occ (fs[xs.length]?.getD b) (bad xs).card ∧
      bad xs ⊆ s ∧ ∀ j ∈ s, ∃ v : Fin (rows xs.length).width → AlgebraicClosure K,
        holds id (rows xs.length).prior v ∧
        (j ∈ bad xs ↔ holds id (rows xs.length).child v) ∧
        holds id (rows xs.length).source v ∧
        (op (j :: xs) ↔ holds id (rows xs.length).nextOpen v))
    (coord : List ℕ → Fin p → AlgebraicClosure K)
    (top : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → holds id dom (coord xs))
    {G T : Type} (act : G → (Fin r → AlgebraicClosure K) → Fin r → AlgebraicClosure K)
    (stable : ∀ xs σ y, holds id graph (Sum.elim y (coord xs)) →
      holds id graph (Sum.elim (act σ y) (coord xs)))
    (target : Set (Fin r → AlgebraicClosure K)) (exception : T → Set (Fin r → AlgebraicClosure K))
    (receipt : T → Prop) (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (off : ∀ y, holds id outside y → y ∈ target ∧ y ∉ exception t) :
    Nonempty (Project19Fibre occ b fs s.card) := by
  refine ⟨⟨s,rfl,op,bad,Fin r → AlgebraicClosure K,G,T,
    fun xs y => holds id graph (Sum.elim y (coord xs)),act,target,exception,receipt,
    t,checked,sound,small hv.1,?_,?_⟩⟩
  · intro xs hl hs ho
    obtain ⟨hc, sub, hrow⟩ := child xs hl hs ho
    refine ⟨?_,hc⟩
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨v,hp,hb,hx,hn⟩ := hrow j hj
      obtain ⟨hf,hr⟩ := hv.2.1 xs.length hl
      rw [hb,hn,(rows xs.length).exact hf hr v hp]
      simp only [hx,hj,true_and]
    · exact ⟨fun h => (hj (sub h)).elim, fun h => (hj h.1).elim⟩
  · intro xs hl hs ho
    obtain ⟨hu,hi⟩ := imageTests_last base (fun i => (rows i).fwd)
      (fun i => (rows i).bwd) dom graph outside hv (coord xs) (top xs hl hs ho)
    exact ⟨hu,fun y hy => off y (hi y hy),stable xs⟩

#print axioms buildOn
end Q473Plus.Effect.FiniteProof.Project19

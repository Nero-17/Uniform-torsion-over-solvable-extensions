import CommonSpecialize

namespace Q473Plus.Effect.Atlas.Query

private theorem complexParameterList (K : Type) [Field K] [Algebra K ℂ]
    {m : ℕ} (p : Formula ℂ (Fin m)) :
    ∃ s : List ℂ, ∀ (c : ℕ) (z : Fin c → ℂ), (∀ a ∈ s, ∃ j, z j = a) →
      ∃ f : Formula K (Fin m ⊕ Fin c), specializeGraphParameter z f = p := by
  induction p with
  | coeff a =>
    refine ⟨[a], ?_⟩
    intro c z h
    obtain ⟨j, hj⟩ := h a (by simp)
    exact ⟨.var (.inr j), by simp [specializeGraphParameter, hj]⟩
  | var i =>
    exact ⟨[], fun _ _ _ => ⟨.var (.inl i), by simp [specializeGraphParameter]⟩⟩
  | add p q hp hq | mul p q hp hq | sub p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨s ++ t, ?_⟩
    intro c z h
    obtain ⟨f, hf⟩ := hs c z (fun a ha => h a (List.mem_append.mpr (.inl ha)))
    obtain ⟨g, hg⟩ := ht c z (fun a ha => h a (List.mem_append.mpr (.inr ha)))
    first
    | refine ⟨.add f g, ?_⟩; solve | simp [specializeGraphParameter, hf, hg]
    | refine ⟨.mul f g, ?_⟩; solve | simp [specializeGraphParameter, hf, hg]
    | refine ⟨.sub f g, ?_⟩; solve | simp [specializeGraphParameter, hf, hg]

theorem encodeComplexFamily (K : Type) [Field K] [Algebra K ℂ] {I : Type} [Finite I]
    (m : I → ℕ) (p : ∀ i, Formula ℂ (Fin (m i))) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ f : ∀ i, Formula K (Fin (m i) ⊕ Fin c),
      ∀ i, specializeGraphParameter z (f i) = p i := by
  classical
  letI := Fintype.ofFinite I
  choose s hs using fun i => complexParameterList K (p i)
  let e := Fintype.equivFin (Σ i, Fin (s i).length)
  let z : Fin (Fintype.card (Σ i, Fin (s i).length)) → ℂ :=
    fun j => (s (e.symm j).1).get (e.symm j).2
  have h (i : I) (a : ℂ) (ha : a ∈ s i) : ∃ j, z j = a := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ha
    refine ⟨e ⟨i, k⟩, ?_⟩
    exact (congrArg (fun u : Σ i, Fin (s i).length => (s u.1).get u.2)
      (e.symm_apply_apply ⟨i, k⟩)).trans hk
  choose f hf using fun i => hs i _ z (h i)
  exact ⟨_, z, f, hf⟩

#print axioms encodeComplexFamily
end Q473Plus.Effect.Atlas.Query

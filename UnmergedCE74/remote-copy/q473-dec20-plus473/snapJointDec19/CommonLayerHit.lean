import CommonLayerCheck
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι] [Encodable β] [Encodable ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (N : ℕ → ℕ) (layer : α → ℕ)

def supportBound (ts : List (EquationCode (β ⊕ ι))) : ℕ :=
  ((ts.flatten.map Prod.fst).foldr max 0) + 1

theorem boundFits (ts : List (EquationCode (β ⊕ ι))) :
    supportTest ts (supportBound ts) = true := by
  simp only [supportTest,List.all_eq_true,decide_eq_true_eq]
  intro t ht u hu
  have mem : u.1 ∈ ts.flatten.map Prod.fst :=
    List.mem_map.mpr ⟨u,List.mem_flatten.mpr ⟨t,ht,hu⟩,rfl⟩
  unfold supportBound
  apply Nat.lt_succ_of_le
  generalize ts.flatten.map Prod.fst = l at *
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with e | h
    · exact e.symm ▸ le_max_left i _
    · exact le_trans (ih h) (le_max_right _ _)

theorem extendHit (a b : α) (h : layer b = layer a ∨
    (layer b = layer a + 1 ∧ supportBound (eqs b ++ neq b) ≤ N (layer a)))
    (he : eqs b = eqs a) (hn : neq b = neq a) :
    ∃ t, layerCheck eqs neq N layer a (.extend b) t = true := by
  refine ⟨supportBound (eqs b ++ neq b),?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true h,boundFits _⟩,decide_eq_true ⟨he,hn⟩⟩

private theorem acceptProof (p : Prop) (inst : Decidable p) (h : p) : @decide p inst = true :=
  @decide_eq_true p inst h

theorem splitHit (a b d : α) (p : EquationCode (β ⊕ ι))
    (hb : layer b = layer a) (hd : layer d = layer a)
    (he : eqs b = p :: eqs a) (hn : neq b = neq a)
    (je : eqs d = eqs a) (jn : neq d = p :: neq a) :
    ∃ t, layerCheck eqs neq N layer a (.split b d) t = true := by
  refine ⟨Encodable.encode (supportBound (eqs b ++ neq b),supportBound (eqs d ++ neq d),p),?_⟩
  simp only [layerCheck,Encodable.encodek]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Or.inl hb),boundFits _⟩,
       Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Or.inl hd),boundFits _⟩⟩
  · apply acceptProof
    exact ⟨he,hn,je,jn⟩
#print axioms extendHit
#print axioms splitHit
end Q473Plus.Effect.FiniteProof.Extend19
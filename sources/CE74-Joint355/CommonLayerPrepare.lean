import CommonLayerHit
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq α] [Encodable α]
  [DecidableEq β] [DecidableEq ι] [Encodable β] [Encodable ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (N : ℕ → ℕ) (layer : α → ℕ) (other : α → Instruction α → ℕ → Bool)

def combined (a : α) (u : Instruction α) (t : ℕ) :=
  layerCheck eqs neq N layer a u t || other a u t

theorem combinedSound (F : ℕ → Type) [∀ n, Field (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1))
    (safe : ∀ a u t, other a u t = true → ∀ k, layerOccurs eqs neq F c f N layer a k →
      sampleCheck (layerOccurs eqs neq F c f N layer) k u)
    (a : α) (u : Instruction α) (t : ℕ) (ok : combined eqs neq N layer other a u t = true)
    (k : ℕ) (h : layerOccurs eqs neq F c f N layer a k) :
    sampleCheck (layerOccurs eqs neq F c f N layer) k u := by
  rcases Bool.or_eq_true_iff.mp ok with l | r
  · exact layerCheckSound eqs neq F c f N layer a u t l k h
  · exact safe a u t r k h

variable {good : α → Prop} {rank : α → ℕ × ℕ} {bound : ℕ × ℕ}

theorem prepareExtended (a b : α) (h : layer b = layer a ∨
    (layer b = layer a + 1 ∧ supportBound (eqs b ++ neq b) ≤ N (layer a)))
    (he : eqs b = eqs a) (hn : neq b = neq a)
    (child : Preparation (combined eqs neq N layer other) good rank bound b) :
    Preparation (combined eqs neq N layer other) good rank bound a := by
  obtain ⟨t,ht⟩ := extendHit eqs neq N layer a b h he hn
  exact Preparation.extend (t := t) (Bool.or_eq_true_iff.mpr (Or.inl ht)) child

theorem preparePartition (a b d : α) (p : EquationCode (β ⊕ ι))
    (hb : layer b = layer a) (hd : layer d = layer a)
    (he : eqs b = p :: eqs a) (hn : neq b = neq a)
    (je : eqs d = eqs a) (jn : neq d = p :: neq a)
    (l : Preparation (combined eqs neq N layer other) good rank bound b)
    (r : Preparation (combined eqs neq N layer other) good rank bound d) :
    Preparation (combined eqs neq N layer other) good rank bound a := by
  obtain ⟨t,ht⟩ := splitHit eqs neq N layer a b d p hb hd he hn je jn
  exact Preparation.split (t := t) (Bool.or_eq_true_iff.mpr (Or.inl ht)) l r
#print axioms combinedSound
#print axioms prepareExtended
#print axioms preparePartition
end Q473Plus.Effect.FiniteProof.Extend19
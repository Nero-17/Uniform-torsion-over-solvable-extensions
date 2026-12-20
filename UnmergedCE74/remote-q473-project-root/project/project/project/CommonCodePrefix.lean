import CommonCodeSupport
import SearchExtend19Prefix
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (allows : α → α → ℕ → Bool)
  (F : α → Type) [∀ a, Field (F a)] (coeff : ∀ a, ℕ → F a)

def supportTest (ts : List (EquationCode (β ⊕ ι))) (n : ℕ) : Bool :=
  ts.all fun t => t.all fun u => decide (u.1 < n)

theorem prefixAgree (a b : α) (f : F a →+* F b) (n : ℕ)
    (compat : ∀ i < n, coeff b i = f (coeff a i))
    (hs : supportTest (eqs b ++ neq b) n = true) :
    tablesAgree eqs neq F coeff a b f := by
  simp only [supportTest,List.all_eq_true,decide_eq_true_eq] at hs
  exact ⟨prefixTables _ _ f n _ compat (fun t ht => hs t (List.mem_append_left _ ht)),
    prefixTables _ _ f n _ compat (fun t ht => hs t (List.mem_append_right _ ht))⟩

theorem supportedExtend
    (embed : ∀ a b t, allows a b t = true →
      ∃ f : F a →+* F b, tablesAgree eqs neq F coeff a b f)
    (a b : α) (t : ℕ) (ok : checkFibreExtend eqs neq allows a b t = true)
    (k : ℕ) (h : codedOccurs eqs neq F coeff a k) :
    sampleCheck (codedOccurs eqs neq F coeff) k (.extend b) := by
  obtain ⟨yes,matchCodes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨he,hn⟩ := of_decide_eq_true matchCodes
  obtain ⟨f,compat⟩ := embed a b t yes
  refine fibreExtension F (fun a => (eqs a).map (decodeEquation (coeff a)))
    (fun a => (neq a).map (decodeEquation (coeff a))) a b f ?_ ?_ k h
  · rw [compat.1,he]
  · rw [compat.2,hn]
#print axioms prefixAgree
#print axioms supportedExtend
end Q473Plus.Effect.FiniteProof.Extend19
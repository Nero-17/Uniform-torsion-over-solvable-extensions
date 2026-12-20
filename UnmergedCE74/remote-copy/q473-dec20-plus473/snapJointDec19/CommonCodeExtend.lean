import CommonTaggedFibre
import SearchExtend19Syntax
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]
  (equations inequations : α → List (EquationCode (β ⊕ ι)))
  (allowed : α → α → ℕ → Bool)

def checkFibreExtend (a b : α) (t : ℕ) : Bool :=
  allowed a b t && decide (equations b = equations a ∧ inequations b = inequations a)

variable (F : α → Type) [∀ a, Field (F a)] (coeff : ∀ a, ℕ → F a)

def codedOccurs := fibreOccurs F (fun a => (equations a).map (decodeEquation (coeff a)))
    (fun a => (inequations a).map (decodeEquation (coeff a)))

theorem checkFibreExtendSafe
    (embed : ∀ a b t, allowed a b t = true →
      ∃ f : F a →+* F b, ∀ i, coeff b i = f (coeff a i))
    (a b : α) (t : ℕ) (ok : checkFibreExtend equations inequations allowed a b t = true)
    (k : ℕ) (h : codedOccurs equations inequations F coeff a k) :
    sampleCheck (codedOccurs equations inequations F coeff) k (.extend b) := by
  obtain ⟨yes,matchCodes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨he,hn⟩ := of_decide_eq_true matchCodes
  obtain ⟨f,compat⟩ := embed a b t yes
  refine fibreExtension F (fun a => (equations a).map (decodeEquation (coeff a)))
    (fun a => (inequations a).map (decodeEquation (coeff a))) a b f ?_ ?_ k h
  · rw [he,funext compat]
    exact decodedTable (coeff a) f _
  · rw [hn,funext compat]
    exact decodedTable (coeff a) f _
#print axioms checkFibreExtendSafe
end Q473Plus.Effect.FiniteProof.Extend19

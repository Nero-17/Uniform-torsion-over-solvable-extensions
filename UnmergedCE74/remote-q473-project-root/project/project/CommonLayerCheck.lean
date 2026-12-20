import CommonCodePrefix
import SearchExtend19Tower
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]
  (eqs neq : α → List (EquationCode (β ⊕ ι)))
  (F : ℕ → Type) [∀ n, Field (F n)]
  (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
  (layer : α → ℕ)

def fitsLayer (a b : α) (t : ℕ) : Bool :=
  layerAllowed N layer a b t && supportTest (eqs b ++ neq b) t

theorem fitsLayerSound (a b : α) (t : ℕ) (ok : fitsLayer eqs neq N layer a b t = true) :
    ∃ g : F (layer a) →+* F (layer b),
      tablesAgree eqs neq (fun x => F (layer x)) (fun x => layerCoeff F c f N (layer x)) a b g := by
  obtain ⟨h,s⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨g,hg⟩ := layerSafe F c f N layer a b t h
  exact ⟨g,prefixAgree eqs neq (fun x => F (layer x))
    (fun x => layerCoeff F c f N (layer x)) a b g t hg s⟩

def layerOccurs := codedOccurs eqs neq (fun x => F (layer x))
  (fun x => layerCoeff F c f N (layer x))

def layerCheck [Encodable β] [Encodable ι] (a : α) (u : Instruction α) (t : ℕ) : Bool :=
  match u with
  | .extend b => checkFibreExtend eqs neq (fitsLayer eqs neq N layer) a b t
  | .split b d =>
    match (Encodable.decode t : Option (ℕ × ℕ × EquationCode (β ⊕ ι))) with
    | none => false
    | some (l,r,p) => testPartition eqs neq (fitsLayer eqs neq N layer) a b d l r p
  | _ => false

theorem layerCheckSound [Encodable β] [Encodable ι] (a : α) (u : Instruction α) (t : ℕ)
    (h : layerCheck eqs neq N layer a u t = true) (k : ℕ)
    (hk : layerOccurs eqs neq F c f N layer a k) :
    sampleCheck (layerOccurs eqs neq F c f N layer) k u := by
  unfold layerCheck at h
  split at h
  · exact supportedExtend eqs neq _ _ _ (fitsLayerSound eqs neq F c f N layer) _ _ _ h k hk
  · split at h
    · contradiction
    · exact supportedSplit eqs neq _ _ _ (fitsLayerSound eqs neq F c f N layer) _ _ _ _ _ _ h k hk
  · contradiction
#print axioms layerCheckSound
end Q473Plus.Effect.FiniteProof.Extend19
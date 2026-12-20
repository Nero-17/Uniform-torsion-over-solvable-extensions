import SearchPostEnd

namespace Q473Plus.Effect.FiniteProof
open Machine Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags
variable {K α : Type} [Field K] {n : ℕ}

def projectLabels (code : Option (Fin n) → α) : Instruction α :=
  .project (code none) (List.ofFn (fun i => code (some i)))

theorem project_child (code : Option (Fin n) → α) (y : α)
    (hy : y ∈ (plans (projectLabels code)).flatMap support) :
    ∃ i, y = code i := by
  simp only [projectLabels,plans,List.flatMap_cons,List.flatMap_nil,List.append_nil,support] at hy
  rcases List.mem_cons.mp hy with h | h
  · exact ⟨none,h⟩
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  rw [List.getElem?_eq_getElem i.isLt] at hi
  simp only [List.getElem_ofFn,Option.getD_some] at hi
  exact ⟨_,hi.symm⟩

variable (family : α → Ranked K) (x : α) (s : Stage (family x) n) (h : s.Valid)
    (code : Option (Fin n) → α)
    (label : ∀ i, family (code i) = (s.realizedBranch h i).val)

include label in
theorem project_safe
    (rule : ∀ m, (family x).family.occurs m →
      sampleCheck (fun y => (s.actualLabels h y).family.occurs) m
        (.project (some none) (stageFibres n)))
    (m : ℕ) (hm : postOccurs family x m) :
    sampleCheck (postOccurs family) m (projectLabels code) := by
  obtain ⟨S,op,e,base,fib,top⟩ := rule m hm
  refine ⟨S,op,e,?_,?_,?_⟩
  · intro hn
    unfold postOccurs
    rw [label]
    exact base hn
  · intro xs hi hx ho
    have hi' : xs.length < (stageFibres n).length := by simpa [stageFibres] using hi
    have mem := fib xs hi' hx ho
    rw [List.getElem?_eq_getElem hi'] at mem
    simp only [stageFibres,List.getElem_ofFn,Option.getD_some] at mem
    unfold postOccurs
    rw [List.getElem?_eq_getElem hi]
    simp only [List.getElem_ofFn,Option.getD_some,label]
    exact mem
  · intro xs he
    exact top xs (by simpa [stageFibres] using he)

include label in
theorem project_progress (verify : α → Instruction α → ℕ → Bool)
    (good : (family x).family.FibreAt ℂ) (t : ℕ)
    (ok : verify x (projectLabels code) t = true) : Progress verify family x := by
  refine ⟨projectLabels code,t,ok,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := project_child code y hy
  rw [label]
  exact ⟨s.branchComplex h good i,(s.realizedBranch h i).property⟩

#print axioms project_progress
#print axioms project_safe
end Q473Plus.Effect.FiniteProof

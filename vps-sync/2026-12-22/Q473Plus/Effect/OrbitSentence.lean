import Q473Plus.Effect.QueryEqual
import Q473Plus.Effect.QueryRelation
import Q473Plus.Effect.QueryBlock
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}

def orbitSentence (one : R) (valid : Query R (Fin p))
    (orbit : Query R (Fin p ⊕ Fin p)) (D : PresentationCode R p) : Query R Empty :=
  (.both (two p D.1 (.imp (relation D (Sum.inr ∘ Sum.inl) Sum.inl) (rename (Sum.inr ∘ Sum.inl) valid)))
    (.both (two p D.1 (.imp (relation D (Sum.inr ∘ Sum.inl) Sum.inl) (rename Sum.inl (.atom D.2.2.1))))
    (.both (.all p (.imp (rename Sum.inl valid) (.some D.1 (relation D (Sum.inr ∘ Sum.inl) Sum.inl))))
    (.both (.all D.1 (.imp (rename Sum.inl (.atom D.2.2.1)) (.some p (relation D Sum.inl (Sum.inr ∘ Sum.inl)))))
    (.both (three p D.1 D.1 (.imp (relation D (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) (.imp (relation D (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) (equal one (Sum.inr ∘ Sum.inl) Sum.inl))))
    (.both (three p p D.1 (.imp (relation D (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) (.imp (binary orbit (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) (relation D (Sum.inr ∘ Sum.inl) Sum.inl))))
    (three p p D.1 (.imp (relation D (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) (.imp (relation D (Sum.inr ∘ Sum.inl) Sum.inl) (binary orbit (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)))))))))))

theorem orbitSentence_spec (c : R → k) (one : R) (valid : Query R (Fin p))
    (orbit : Query R (Fin p ⊕ Fin p)) (D : PresentationCode R p) (x : Empty → Ω) :
    holds c (orbitSentence one valid orbit D) x ↔
      acceptable (Ω := Ω) c (fun q => holds c valid q)
        (fun q t => holds c orbit (Sum.elim q t)) D := by
  simp only [orbitSentence,holds_two,holds_three,holds_relation,holds_equal,
    holds_binary,holds_rename,holds,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨hs,ht,hf,hc,hu,hm,he⟩
    exact ⟨hs,ht,hf,hc,hu,hm,he⟩
  · intro h
    exact ⟨h.source,h.target,h.full,h.covered,h.single,h.transport,h.fiber⟩

end Q473Plus.Effect.Atlas.Query

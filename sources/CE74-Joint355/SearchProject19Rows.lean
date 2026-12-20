import SearchProject19Run
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}

def rowCheck (u v : Query K (Fin p)) : Query K Empty :=
  .all p (.imp (rename Sum.inl u) (rename Sum.inl v))

theorem rowCheck_spec (u v : Query K (Fin p)) :
    holds id (rowCheck u v) (Empty.elim : Empty → Ω) ↔
      ∀ x : Fin p → Ω, holds id u x → holds id v x := by
  rw [rowCheck, holds]
  apply forall_congr'
  intro x
  rw [holds, holds_rename, holds_rename]
  rfl

structure Row (K : Type) where
  width : ℕ
  prior : Query K (Fin width)
  source : Query K (Fin width)
  nextOpen : Query K (Fin width)
  child : Query K (Fin width)

def Row.missed (q : Row K) : Query K (Fin q.width) :=
  .both q.source (rowNeg 1 q.nextOpen)

def Row.fwd (q : Row K) : Query K Empty :=
  rowCheck (.both q.prior q.child) q.missed

def Row.bwd (q : Row K) : Query K Empty :=
  rowCheck (.both q.prior q.missed) q.child

theorem Row.exact (q : Row K)
    (hf : holds id q.fwd (Empty.elim : Empty → Ω))
    (hb : holds id q.bwd (Empty.elim : Empty → Ω))
    (x : Fin q.width → Ω) (h : holds id q.prior x) :
    holds id q.child x ↔ holds id q.source x ∧ ¬ holds id q.nextOpen x := by
  have f := (rowCheck_spec (.both q.prior q.child) q.missed).mp hf x
  have b := (rowCheck_spec (.both q.prior q.missed) q.child).mp hb x
  rw [holds, Row.missed, holds, rowNeg_spec id (1 : K) rfl] at f
  rw [holds, Row.missed, holds, rowNeg_spec id (1 : K) rfl] at b
  exact ⟨fun hc => f ⟨h,hc⟩, fun hm => b ⟨h,hm⟩⟩

#print axioms Row.exact
end Q473Plus.Effect.FiniteProof.Project19

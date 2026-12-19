import Q473Plus.Effect.AdditionTestIff
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def onPoint (one : R) (P : Query R (Fin r)) (j : Fin r → I) : Query R I :=
  .both (normQuery one j) (rename j P)

def onSum (G : Query R (Fin 3 × Fin r)) (u v w : Fin r → I) : Query R I :=
  rename (fun j => if j.1 = 0 then u j.2 else if j.1 = 1 then v j.2 else w j.2) G

def multipleQuery (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) :
    ℕ → Query R (Fin r ⊕ Fin r)
  | 0 => onSum G Sum.inr Sum.inr Sum.inr
  | n+1 => .some r (.both (onPoint one P Sum.inl)
      (.both (rename (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) (multipleQuery one P G n))
        (onSum G Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))))

theorem onPoint_spec (one : R) (P : Query R (Fin r)) (j : Fin r → I) (c : R → k) (x : I → Ω) :
    holds c (onPoint one P j) x ↔ normalized (x ∘ j) ∧ holds c P (x ∘ j) := by
  rw [onPoint,holds,normQuery_spec,holds_rename]

theorem onSum_spec (G : Query R (Fin 3 × Fin r)) (u v w : Fin r → I) (c : R → k) (x : I → Ω) :
    holds c (onSum G u v w) x ↔ holds c G (triple (x ∘ u) (x ∘ v) (x ∘ w)) := by
  rw [onSum,holds_rename]
  apply iff_of_eq
  apply congrArg (holds c G)
  funext j
  rcases j with ⟨i,l⟩
  fin_cases i <;> rfl

theorem multipleQuery_spec (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (S : Set (Fin r → Ω)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d)
    (n : ℕ) (a b : S) :
    holds c (multipleQuery one P G n) (Sum.elim a.val b.val) ↔ n • a = b := by
  induction n generalizing b with
  | zero =>
    rw [multipleQuery,onSum_spec,zero_smul]
    exact (graph b b b).trans (by simp [eq_comm])
  | succ n ih =>
    have eq (y : Fin r → Ω) : Sum.elim y (Sum.elim a.val b.val) ∘
        Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl = Sum.elim a.val y := by
      funext t;cases t <;> rfl
    simp only [multipleQuery,holds,onPoint_spec,holds_rename,eq,onSum_spec,succ_nsmul]
    constructor
    · rintro ⟨y,hy,h₁,h₂⟩
      let z : S := ⟨y,(points _).mpr hy⟩
      rw [(ih z).mp h₁]
      exact (graph z a b).mp h₂
    · intro h
      exact ⟨(n • a).val,(points _).mp (n • a).property,(ih _).mpr rfl,(graph _ _ _).mpr h⟩
end Q473Plus.Effect.Atlas.Query

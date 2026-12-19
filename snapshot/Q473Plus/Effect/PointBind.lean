import Q473Plus.Effect.NormalizedGraph
import Q473Plus.Effect.OrbitQuery
namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables
variable {R I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def normPoint (one : R) (P : Query R (Fin r ⊕ I)) : Query R (Fin r ⊕ I) :=
  .both P (normQuery one Sum.inl)

def normCarrier (c : R → k) (P : Query R (Fin r ⊕ I)) (x : I → Ω) : Set (Fin r → Ω) :=
  {v | holds c P (Sum.elim v x) ∧ normalized v}

theorem normPoint_spec (c : R → k) (one : R) (P : Query R (Fin r ⊕ I)) (x : I → Ω)
    (v : Fin r → Ω) :
    holds c (normPoint one P) (Sum.elim v x) ↔ v ∈ normCarrier c P x := by
  rw [normPoint,holds,normQuery_spec]
  rfl

def allPt (P : Query R (Fin r ⊕ I)) (i : I → J) (q : Query R (Fin r ⊕ J)) : Query R J :=
  .all r (.imp (rename (Sum.map id i) P) q)

def somePt (P : Query R (Fin r ⊕ I)) (i : I → J) (q : Query R (Fin r ⊕ J)) : Query R J :=
  .some r (.both (rename (Sum.map id i) P) q)

def opAt (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))
    (u v w : Fin r → J) (i : I → J) : Query R J :=
  rename (Sum.elim u (Sum.elim v (Sum.elim w i))) G

theorem allPt_spec (c : R → k) (one : R) (P : Query R (Fin r ⊕ I))
    (i : I → J) (q : Query R (Fin r ⊕ J)) (x : J → Ω) :
    holds c (allPt (normPoint one P) i q) x ↔
    ∀ y : normCarrier c P (x ∘ i), holds c q (Sum.elim y.val x) := by
  have eq (y : Fin r → Ω) : Sum.elim y x ∘ Sum.map id i = Sum.elim y (x ∘ i) := by
    funext t; cases t <;> rfl
  simp only [allPt,holds,holds_rename,eq,normPoint_spec]
  exact ⟨fun h y => h y.val y.property, fun h y hy => h ⟨y,hy⟩⟩

theorem somePt_spec (c : R → k) (one : R) (P : Query R (Fin r ⊕ I))
    (i : I → J) (q : Query R (Fin r ⊕ J)) (x : J → Ω) :
    holds c (somePt (normPoint one P) i q) x ↔
    ∃ y : normCarrier c P (x ∘ i), holds c q (Sum.elim y.val x) := by
  have eq (y : Fin r → Ω) : Sum.elim y x ∘ Sum.map id i = Sum.elim y (x ∘ i) := by
    funext t; cases t <;> rfl
  simp only [somePt,holds,holds_rename,eq,normPoint_spec]
  exact ⟨fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩, fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩⟩

theorem opAt_spec (c : R → k) (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))
    (u v w : Fin r → J) (i : I → J) (x : J → Ω) :
    holds c (opAt G u v w i) x ↔
    holds c G (Sum.elim (x ∘ u) (Sum.elim (x ∘ v) (Sum.elim (x ∘ w) (x ∘ i)))) := by
  unfold opAt
  rw [holds_rename]
  have eq : x ∘ Sum.elim u (Sum.elim v (Sum.elim w i)) =
      Sum.elim (x ∘ u) (Sum.elim (x ∘ v) (Sum.elim (x ∘ w) (x ∘ i))) := by
    funext t; rcases t with t|t|t|t <;> rfl
  rw [eq]
end Q473Plus.Effect.Atlas.Query

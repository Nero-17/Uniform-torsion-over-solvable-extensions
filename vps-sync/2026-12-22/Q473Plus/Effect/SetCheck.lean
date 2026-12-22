import Q473Plus.Effect.OrbitQuery

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

def sameOnChart (chart p q : Query R (Fin n)) : Query R Empty :=
  .all n (rename Sum.inl (.imp chart (.both (.imp p q) (.imp q p))))

theorem sameOnChart_spec (c : R → k) (chart p q : Query R (Fin n)) :
    holds c (sameOnChart chart p q) (Empty.elim : Empty → Ω) ↔
      ∀ y : Fin n → Ω, holds c chart y → (holds c p y ↔ holds c q y) := by
  rw [sameOnChart, holds]
  apply forall_congr'
  intro y
  rw [holds_rename]
  change (holds c chart y → (holds c p y → holds c q y) ∧
    (holds c q y → holds c p y)) ↔ _
  exact imp_congr_right fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def outsideChartSet (one : R) (q : Query R (Fin n)) : Query R (Fin n) :=
  .imp q (.atom (.zero (.coeff one)))

theorem outsideChartSet_spec (c : R → k) (one : R) (hc : c one = 1)
    (q : Query R (Fin n)) (y : Fin n → Ω) :
    holds c (outsideChartSet one q) y ↔ ¬ holds c q y := by
  simp [outsideChartSet, holds, Test.holds, Formula.poly, hc]

variable {X : Type*} (c : R → k) (solve : Query R Empty → Bool)
    (correct : ∀ s, solve s = true ↔ holds c s (Empty.elim : Empty → Ω))
    (chart : Query R (Fin n)) (point : (Fin n → Ω) → X → Prop)
    (cover : ∀ x, ∃ y, holds c chart y ∧ point y x)
    (realize : ∀ y, holds c chart y → ∃ x, point y x)

include correct cover realize in
theorem chartSet_eq (p q : Query R (Fin n)) (U V : Set X)
    (hp : ∀ y x, holds c chart y → point y x → (holds c p y ↔ x ∈ U))
    (hq : ∀ y x, holds c chart y → point y x → (holds c q y ↔ x ∈ V)) :
    solve (sameOnChart chart p q) = true ↔ U = V := by
  rw [correct, sameOnChart_spec]
  constructor
  · intro h
    ext x
    obtain ⟨y, hy, hx⟩ := cover x
    exact (hp y x hy hx).symm.trans ((h y hy).trans (hq y x hy hx))
  · rintro rfl y hy
    obtain ⟨x, hx⟩ := realize y hy
    exact (hp y x hy hx).trans (hq y x hy hx).symm

include correct cover realize in
theorem chartSet_compl (one : R) (hc : c one = 1) (p q : Query R (Fin n)) (Z V : Set X)
    (hp : ∀ y x, holds c chart y → point y x → (holds c p y ↔ x ∈ Z))
    (hq : ∀ y x, holds c chart y → point y x → (holds c q y ↔ x ∈ V)) :
    solve (sameOnChart chart p (outsideChartSet one q)) = true ↔ Z = Vᶜ := by
  apply chartSet_eq c solve correct chart point cover realize p _ Z Vᶜ hp
  intro y x hy hx
  exact (outsideChartSet_spec c one hc q y).trans (not_congr (hq y x hy hx))

end Q473Plus.Effect.Atlas.Query


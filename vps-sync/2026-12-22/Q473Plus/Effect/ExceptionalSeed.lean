import Q473Plus.Effect.QueryProjection
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω X Y T : Type} [Field k] [Field Ω] [Algebra k Ω] {m n : ℕ}

def exceptionalSeed (one : R) (src aux exc : Query R (Fin m))
    (edge : Query R (Fin m ⊕ Fin n)) : Query R (Fin n) :=
  stepImage src edge (.both (outsideChartSet one aux) (outsideChartSet one exc))

theorem exceptionalSeed_spec (c : R → k) (one : R) (hc : c one = 1)
    (src aux exc : Query R (Fin m)) (edge : Query R (Fin m ⊕ Fin n))
    (q : Y → X) (p : Y → T) (A E : Set T)
    (ref : (Fin m → Ω) → Y → Prop)
    (x : Fin n → Ω) (z : X)
    (sound : ∀ y, holds c edge (Sum.elim y x) → holds c src y →
      ∃ w, ref y w ∧ q w = z)
    (lift : ∀ w, q w = z → ∃ y, holds c edge (Sum.elim y x) ∧ holds c src y ∧ ref y w)
    (ha : ∀ y w, holds c src y → ref y w → (holds c aux y ↔ p w ∈ A))
    (he : ∀ y w, holds c src y → ref y w → (holds c exc y ↔ p w ∈ E)) :
    holds c (exceptionalSeed one src aux exc edge) x ↔ z ∈ q '' (p ⁻¹' (A ∪ E)ᶜ) := by
  rw [exceptionalSeed,stepImage_spec]
  constructor
  · rintro ⟨y,hg,hy,h⟩
    obtain ⟨w,hw,eq⟩ := sound y hg hy
    rw [holds,outsideChartSet_spec c one hc,outsideChartSet_spec c one hc,
      ha y w hy hw,he y w hy hw] at h
    exact ⟨w,not_or.mpr h,eq⟩
  · rintro ⟨w,hw,eq⟩
    obtain ⟨y,hg,hy,hy'⟩ := lift w eq
    refine ⟨y,hg,hy,?_⟩
    rw [holds,outsideChartSet_spec c one hc,outsideChartSet_spec c one hc,
      ha y w hy hy',he y w hy hy']
    exact not_or.mp hw

theorem exceptionalSeed_comp (j : Y → T) (f : T → X) (U : Set Y) :
    (f ∘ j) '' U = f '' (j '' U) := (Set.image_image f j U).symm

end Q473Plus.Effect.Atlas.Query

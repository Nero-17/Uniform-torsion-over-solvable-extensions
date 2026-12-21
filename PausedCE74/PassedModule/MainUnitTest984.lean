import AtlasSectionFour19
import AtlasSectionPointEval
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

theorem mainPointInverse984 {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    {c n : ℕ} (z : Fin c → L) (E : List (Formula K (Fin n ⊕ Fin c)))
    (w : Formula K (Fin n ⊕ Fin c)) :
    Query.holds id (sectionPointQuery E w) (algebraMap L Ω ∘ z) ↔
    ∃ (x : Fin n → Ω) (r : Ω),
      (∀ p ∈ E.map (specializeGraphParameter z), chartExpression x p = 0) ∧
      chartExpression x (specializeGraphParameter z w) * r = 1 := by
  rw [sectionPointQuery_spec z E w]
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,_,hx,mul_inv_cancel₀ hn⟩
  · rintro ⟨x,r,hx,hr⟩
    refine ⟨x,hx,?_⟩
    intro hz
    rw [hz,zero_mul] at hr
    exact zero_ne_one hr

theorem mainUnitTest984 {K L S T J : Type} [Field K] [Field L] [Field S] [Field T]
    [Algebra K L] [Algebra L T] {c : ℕ} (z : Fin c → L)
    (φ : S →+* T) (a f : J → S) (u : J → Tˣ) (i : J) :
    (∀ j, ∃ y : Fin 4 → T,
      Query.holds id (vanishes ((sectionFour19 K c).map (specializeGraphParameter z))) y ∧
      y 0 = φ (a j) * ↑(u j) ∧ y 1 = φ (a i) * ↑(u i) ∧
      y 2 = φ (f i) * ↑(u i) ∧ y 3 = φ (f j) * ↑(u j)) ↔
      ∀ j, a j * f i = a i * f j := by
  have equiv (j : J) :
      φ (a j) * ↑(u j) * (φ (f i) * ↑(u i)) =
        φ (a i) * ↑(u i) * (φ (f j) * ↑(u j)) ↔ a j * f i = a i * f j := by
    rw [mul_mul_mul_comm (φ (a j)) (↑(u j) : T) (φ (f i)) (↑(u i) : T),
      mul_mul_mul_comm (φ (a i)) (↑(u i) : T) (φ (f j)) (↑(u j) : T),
      mul_comm (↑(u j) : T) (↑(u i) : T),← map_mul,← map_mul]
    constructor
    · exact fun h => φ.injective (mul_right_cancel₀ (mul_ne_zero (u i).ne_zero (u j).ne_zero) h)
    · intro h
      rw [h]
  constructor
  · intro tests j
    obtain ⟨y,hy,h0,h1,h2,h3⟩ := tests j
    apply (equiv j).mp
    rw [← h0,← h1,← h2,← h3]
    exact (sectionFour19_iff z y).mp hy
  · intro h j
    exact sectionFour19_generic (K := K) z _ _ _ _ ((equiv j).mpr (h j))

#print axioms mainPointInverse984
#print axioms mainUnitTest984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

import TateNative95Index
namespace Q473Plus.Effect.RankTables
variable {G B : Type} [Group G] [Group B] (q : G →* B) (hq : Function.Surjective q)

def imageCosets97 (J : Subgroup G) : (G ⧸ J) → (B ⧸ J.map q) :=
  Quotient.lift (fun g : G => (QuotientGroup.mk (q g) : B ⧸ J.map q)) (by
    intro g h he
    have rel : (QuotientGroup.mk g : G ⧸ J) = QuotientGroup.mk h := Quotient.sound he
    apply QuotientGroup.eq.mpr
    exact ⟨g⁻¹ * h, QuotientGroup.eq.mp rel, by rw [map_mul, map_inv]⟩)

include hq in
theorem imageCosetsSurjective97 (J : Subgroup G) :
    Function.Surjective (imageCosets97 q J) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro b
  obtain ⟨g, rfl⟩ := hq b
  exact ⟨QuotientGroup.mk g, rfl⟩

include hq in
theorem imageIndexLe97 (J : Subgroup G) [J.FiniteIndex] :
    (J.map q).index ≤ J.index :=
  Nat.card_le_card_of_surjective (imageCosets97 q J) (imageCosetsSurjective97 q hq J)

end Q473Plus.Effect.RankTables

import A1010
import CommonGraphStable
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query

theorem sample_avoid_normalized {K : Type} [Field K] [CharZero K]
    (a : Payload.GeometricFamily K) (n : ℕ) (V : Set ↥(a.powers.W n))
    {r p : ℕ} (graph : Query K (Fin r ⊕ Fin p))
    (target exception : Set (Fin r → AlgebraicClosure K))
    (cover : ∀ w : Fin r → K, algebraMap K (AlgebraicClosure K) ∘ w ∈ target →
      algebraMap K (AlgebraicClosure K) ∘ w ∈ exception)
    (encode : ∀ z : Spec (CommRingCat.of K) ⟶ a.powers.W n,
      z ≫ a.powers.q n ≫ a.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∈ V →
      ∃ x : Fin p → K, ∃! y : Fin r → AlgebraicClosure K,
        holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)))
    (off : ∀ (x : Fin p → K) (y : Fin r → AlgebraicClosure K),
      holds id graph (Sum.elim y (algebraMap K (AlgebraicClosure K) ∘ x)) →
      y ∈ target ∧ y ∉ exception) :
    ∀ z : Spec (CommRingCat.of K) ⟶ a.powers.W n,
      z ≫ a.powers.q n ≫ a.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ V := by
  intro z hz hv
  obtain ⟨x,y,hy,uniq⟩ := encode z hz hv
  obtain ⟨good,bad⟩ := off x y hy
  have hr (i : Fin r) : y i ∈ Set.range (algebraMap K (AlgebraicClosure K)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    exact congrFun (uniq (τ ∘ y) (Project19.graphStable graph x τ y hy)) i
  have ex (i : Fin r) : ∃ c : K, algebraMap K (AlgebraicClosure K) c = y i := hr i
  choose w hw using ex
  have eq : algebraMap K (AlgebraicClosure K) ∘ w = y := funext hw
  rw [← eq] at good bad
  exact bad (cover w good)

#print axioms sample_avoid_normalized
end Q473Plus.Effect.FiniteProof

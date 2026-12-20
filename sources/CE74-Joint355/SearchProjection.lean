import SearchCode
import Q473Plus.Effect.FibreTower

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry
variable {K α : Type} [Field K] (family : α → Payload.GeometricFamily K)

theorem projection_sample (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (m : ℕ) (hm : (family a).occurs m) :
    sampleCheck (fun x => (family x).occurs) m (.project b fs) := by
  classical
  obtain ⟨y,hy,⟨s⟩⟩ := hm
  let T := (family a).powers
  refine ⟨Finset.range m,T.good V s,(Finset.card_range _).symm,?_,?_,?_⟩
  · intro h
    rw [base,Finset.card_range]
    refine ⟨y,⟨hy.1,hy.2,?_⟩,⟨s⟩⟩
    intro hit
    exact h ⟨by simp,by rw [Payload.GeometricFamily.Tower.tuple]; exact hit⟩
  · rintro xs hi _ ⟨h,hx⟩
    rw [fibres _ hi]
    apply T.bad_sample V s hy xs h hx
    · exact fun x ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    · exact fun x ha => (Finset.mem_filter.mp ha).2
  · rintro xs h _ ⟨hh,hit⟩
    have gen : ∀ n, n = fs.length →
        ∀ z : Spec (CommRingCat.of K) ⟶ T.W n,
        z ≫ T.q n ≫ (family a).t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ V n := by
      rintro _ rfl
      exact avoid
    exact gen _ h _ (by rw [← Category.assoc,(T.tuple s xs hh).property,hy.1]) hit

#print axioms projection_sample
end Q473Plus.Effect.FiniteProof

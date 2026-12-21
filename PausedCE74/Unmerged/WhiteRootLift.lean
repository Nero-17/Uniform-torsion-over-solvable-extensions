import WhiteRoot

namespace Q473.CE74
open Polynomial

theorem whiteRoot_lift {A K ι τ : Type*} [CommRing A] [Field K]
    [Fintype ι] [Fintype τ] [DecidableEq τ]
    (σ : A →+* K) (p : Polynomial A) (hm : p.Monic) (hd : 0 < p.natDegree)
    (C : ι → ι → ι → AdjoinRoot p) (e f H ellCoord u : ι → AdjoinRoot p)
    (z : AdjoinRoot p) (D P : τ → τ → AdjoinRoot p) (Q : τ → ι → AdjoinRoot p) (E : ι → τ → AdjoinRoot p)
    (ef : ∀ k, (∑ i, ∑ j, C k i j * e i * f j) = H k)
    (he : ∀ k, (∑ i, ∑ j, C k i j * H i * e j) = 2 * e k)
    (hf : ∀ k, (∑ i, ∑ j, C k i j * H i * f j) = -(2 * f k))
    (chosen : u = e ∨ u = f ∨ u = H)
    (inv : (∑ i, ellCoord i * u i) * z = 1)
    (split : ∀ a b, (∑ j, D a j * P j b) + (∑ i, Q a i * E i b) =
      if a = b then 1 else 0) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      ∃ φ : AdjoinRoot p →+* L,
        (∀ a : A, φ (AdjoinRoot.of p a) = algebraMap K L (σ a)) ∧
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (e i) * φ (f j)) = φ (H k)) ∧
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (H i) * φ (e j)) = 2 * φ (e k)) ∧
    (∀ k, (∑ i, ∑ j, φ (C k i j) * φ (H i) * φ (f j)) = -(2 * φ (f k))) ∧
    (∀ a b, (∑ j, φ (D a j) * φ (P j b)) + (∑ i, φ (Q a i) * φ (E i b)) =
      if a = b then 1 else 0) ∧
    (φ ∘ u = φ ∘ e ∨ φ ∘ u = φ ∘ f ∨ φ ∘ u = φ ∘ H) ∧
    (∑ i, φ (ellCoord i) * φ (u i)) * φ z = 1 ∧
    (∑ i, φ (ellCoord i) * φ (u i)) ≠ 0 := by
  obtain ⟨L, hL, φ, hφ⟩ := whiteRoot_finite σ p hm hd
  exact ⟨L, hL, φ, hφ, whiteLift_specialize φ C e f H ellCoord u z D P Q E
    ef he hf chosen inv split⟩

end Q473.CE74

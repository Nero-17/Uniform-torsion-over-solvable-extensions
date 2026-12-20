import FiniteFrame53

namespace Q473Plus.Cad

variable {G K L : Type*} [Group G] [Field K] [Field L]

theorem regularFrame53_stabilizer_iff (ι : K →+* L) (w : G → K) (g : G) :
    (∀ i : G, ι (w (i * g)) = ι (w i)) ↔ (∀ i : G, w (i * g) = w i) := by
  constructor
  · intro h i
    exact ι.injective (h i)
  · intro h i
    exact congrArg ι (h i)

theorem regularFrame53_free_iff (ι : K →+* L) (w : G → K) :
    (∀ g : G, (∀ i : G, ι (w (i * g)) = ι (w i)) → g = 1) ↔
      (∀ g : G, (∀ i : G, w (i * g) = w i) → g = 1) := by
  constructor
  · intro h g hg
    exact h g ((regularFrame53_stabilizer_iff ι w g).mpr hg)
  · intro h g hg
    exact h g ((regularFrame53_stabilizer_iff ι w g).mp hg)

theorem regularFrame53_geometric_fiber {M : Type*} (ι : K →+* L) (v : M → G → K)
    (regular : ∀ (n : M) (g : G), (∀ i, v n (i * g) = v n i) → g = 1) :
    ∀ (n : M) (g : G), (∀ i, ι (v n (i * g)) = ι (v n i)) → g = 1 := by
  intro n
  exact (regularFrame53_free_iff ι (v n)).mpr (regular n)

end Q473Plus.Cad

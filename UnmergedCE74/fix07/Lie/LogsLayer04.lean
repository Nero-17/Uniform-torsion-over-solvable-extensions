import LogsMixed04
import LogsCorrections

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Q473Plus.Exact

theorem mixedLayerExp04 {p d : ℕ} [Fact p.Prime] {T I : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (cont : Continuous ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat d p)ˣ) [CompactSpace U]
    (b : Mat d p →ₗ[ℤ_[p]] Mat d p →ₗ[ℤ_[p]] Mat d p)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (n : ℕ) (X : Subgroup.derivedSeries U n → Mat d p)
    (one : X 1 = 0) (ex : ∀ g, exp (ι (X g)) = ι g.val.val.val) :
    let M := layer b (actualLogLattice ι U) n
    (∀ x ∈ M, ∃ a, x = (p : ℤ_[p])^2 • a) →
    Submodule.span ℤ_[p] (Set.range X) = M →
    (∀ x ∈ M, ∀ y ∈ M, b x y ∈ scaled (p : ℤ_[p]) 12 M) →
    (∀ (k : ℕ) g h, ∃ (t : Mat d p) (f : I → Mat d p),
      (2 : ℤ_[p]) • t = (p : ℤ_[p])^k • b (X g) (X h) ∧
      HasSum f (X (g*h^(p^k)) - X g - (p : ℤ_[p])^k • X h - t) ∧
      ∀ i, higherWord b p M k (f i)) →
    ∀ x ∈ M, ∃ g ∈ (Subgroup.derivedSeries U n).topologicalClosure,
      ι g.val.val = exp (ι x) := by
  intro M deep span power series
  apply derived_exp_of_corrections ι cont U b n
  intro x hx k
  have step := layer_exp_corrections ι cont small M X one deep span (by
    intro a g h hg hh
    obtain ⟨t,f,half,sum,words⟩ := series a g h
    obtain ⟨z,hz,e⟩ := mixedProductModulo04 a b M (IsNoetherian.noetherian M)
      jac power _ _ _ t hg hh half f sum words
    exact ⟨z,hz,e.symm⟩)
  obtain ⟨g,z,e⟩ := step x hx k
  rw [ex] at e
  exact ⟨g.val,g.property,z,e⟩

end Q473Plus.Lie.Grid.Model

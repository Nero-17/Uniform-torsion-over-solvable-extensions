import Q473VolumeChartFraction
namespace Q473Plus.Cad

theorem volume_chart_product {F I P : Type*} [Field F] [Algebra ℂ F]
    (coord : I → F) (S : Submodule ℂ F)
    (U : P → Subring F) (d : P → F) (A : P → Submodule ℂ F)
    (glue : ∀ z, (∀ p, z ∈ A p) → z ∈ S)
    (stable : ∀ p a, a ∈ U p → ∀ q ∈ A p, a * q ∈ A p)
    (regular : ∀ i p, coord i * d p ∈ U p)
    (h : F) (factor : ∀ p, ∃ q ∈ A p, h = d p * q)
    (i : I) : coord i * h ∈ S := by
  apply glue
  intro p
  obtain ⟨q, hq, e⟩ := factor p
  rw [e, ← mul_assoc]
  exact stable p _ (regular i p) q hq

theorem volume_chart_product_generate {R F I P : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra ℂ R] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] (coord : I → R)
    (span : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (S : Submodule ℂ F) (U : P → Subring F) (d : P → F) (A : P → Submodule ℂ F)
    (glue : ∀ z, (∀ p, z ∈ A p) → z ∈ S)
    (stable : ∀ p a, a ∈ U p → ∀ q ∈ A p, a * q ∈ A p)
    (regular : ∀ i p, algebraMap R F (coord i) * d p ∈ U p)
    (h : S) (hn : h.val ≠ 0) (factor : ∀ p, ∃ q ∈ A p, h.val = d p * q) :
    IntermediateField.adjoin ℂ (Set.range fun t : S => t.val / h.val) = ⊤ := by
  apply volume_chart_fraction coord span S h.val
  intro i
  exact ⟨⟨_, volume_chart_product (fun k => algebraMap R F (coord k)) S U d A
    glue stable regular h.val factor i⟩, (mul_div_cancel_right₀ _ hn).symm⟩

#print axioms volume_chart_product_generate
end Q473Plus.Cad

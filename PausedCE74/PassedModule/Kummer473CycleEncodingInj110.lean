import Kummer473OrbitSegmentInj110
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem cycleEncodingInj110 {K : Type} [Field K] {C : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (points : Finset C) (e : C → ℕ)
    {S : Type} (loop : Equiv.Perm S)
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (minimal : ∀ x ∈ points, ∀ j, ∀ m : ℕ, 0 < m → m < e x →
      (loop ^ m) (base x j) ≠ base x j)
    (separate : ∀ x ∈ points, ∀ y ∈ points, ∀ j k, ∀ i : Fin (e x), ∀ l : Fin (e y),
      (loop ^ i.val) (base x j) = (loop ^ l.val) (base y k) →
      (⟨x,j⟩ : Σ z : C, Fin (Module.finrank K (C.residueField z))) = ⟨y,k⟩) :
    Set.InjOn (fun a : Σ x : C, Fin (e x) × Fin (Module.finrank K (C.residueField x)) =>
      (loop ^ a.2.1.val) (base a.1 a.2.2)) ↑(markedSheets106 C K points e) := by
  rintro ⟨x,i,j⟩ hx ⟨y,l,k⟩ hy eq
  have h₁ : x ∈ points := (Finset.mem_sigma.mp hx).1
  have h₂ : y ∈ points := (Finset.mem_sigma.mp hy).1
  have h := separate x h₁ y h₂ j k i l eq
  cases h
  have hi : i = l := orbitSegmentInj110 loop (base x j) (e x) (minimal x h₁ j) eq
  cases hi
  rfl

end Q473.Kummer473

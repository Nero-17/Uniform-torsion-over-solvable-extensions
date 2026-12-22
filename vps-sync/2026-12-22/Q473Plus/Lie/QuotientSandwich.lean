import Q473Plus.Lie.SandwichExclude
namespace Q473Plus.Lie.Nearby
open Matrix
variable {R : Type} [CommRing R] {r d n b : ℕ}

theorem sandwich_of_quotient (S : Set (Matrix (Fin d) (Fin d) R))
    (U : Subgroup (Matrix (Fin d) (Fin d) R)ˣ) (q : R)
    (inj : Function.Injective fun x : Fin r → Fin d → R => q^n • x)
    (quot : ∀ W : AddSubgroup (Fin r → Fin d → R),
      (∀ x : Fin r → Fin d → R, q^n • x ∈ W) →
      (∀ g ∈ U, ∀ x ∈ W, (fun k => g.val *ᵥ x k) ∈ W) →
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module R Y)
        (π : (Fin r → Fin d → R) →ₗ[R] Y) (t : Y →ₗ[R] (Fin r → Fin d → R))
        (α : (Fin r → Fin d → R) →ₗ[R] Y)
        (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R),
        (∀ x, x ∈ W ↔ ∃ y, π x = q^n • y) ∧
        (∀ x, t (π x) = q^n • x) ∧ (∀ y, π (t y) = q^n • y) ∧
        (∀ y, ∃ x, α x = q^b • y) ∧
        (∀ k l, f k l ∈ S) ∧ (∀ x, act f x = t (α x))) :
    Sandwich S U q n b r := by
  intro W full stable
  obtain ⟨Y,add,modY,π,t,α,f,ker,left,right,coker,blocks,comp⟩ := quot W full stable
  refine ⟨f,blocks,fun x => (ker _).mpr ⟨α x,by rw [comp,right]⟩,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := (ker x).mp hx
  have ty : t y = x := inj (by dsimp only; rw [← map_smul,← hy,left])
  obtain ⟨z,hz⟩ := coker y
  refine ⟨z,fun k i => ?_⟩
  rw [comp,hz,map_smul,ty]
  simp
end Q473Plus.Lie.Nearby

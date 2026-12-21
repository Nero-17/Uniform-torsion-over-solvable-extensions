import Frame12
import Frame28

open AlgebraicGeometry
namespace Cartier473

theorem frame30 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ι → X.presheaf.stalk x)
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {a i})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x => a i * t))
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      (∀ i j, a j = a i * (u i j : X.presheaf.stalk x)) ∧
      (∀ i j k, u i k = u i j * u j k) ∧
      (∀ i j k, ((u i k)⁻¹) ^ (2 * N) =
        ((u j k)⁻¹) ^ (2 * N) * ((u i j)⁻¹) ^ (2 * N)) ∧
      (∀ (i j : ι) (v : ι → (X.presheaf.stalk x)ˣ) (z : (X.presheaf.stalk x)ˣ),
        a j * (v j : X.presheaf.stalk x) =
          (a i * (v i : X.presheaf.stalk x)) * (z : X.presheaf.stalk x) →
        (z⁻¹) ^ (2*N) = ((v j)⁻¹) ^ (2*N) * ((u i j)⁻¹) ^ (2*N) * v i ^ (2*N)) := by
  obtain ⟨u, hu, coc, _⟩ := frame12 I x U hx a gen reg N
  refine ⟨u, hu, coc, ?_, ?_⟩
  · intro i j k
    rw [coc i j k, mul_inv_rev, mul_pow]
  · intro i j v z he
    exact frame28 (u i j) (v i) (v j) z N (reg i) (hu i j) he

end Cartier473

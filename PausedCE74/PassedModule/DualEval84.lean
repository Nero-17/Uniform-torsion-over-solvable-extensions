import DualActual80

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem dualEval84 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ∀ i, X.presheaf.obj (Opposite.op (U i).1))
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {(X.presheaf.germ (U i).1 x (hx i)).hom (a i)})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x =>
      (X.presheaf.germ (U i).1 x (hx i)).hom (a i) * t))
    (V : ι → X.Opens) (sub : ∀ i, V i ≤ (U i).1) (hv : ∀ i, x ∈ V i)
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      ∀ i j : ι,
        let K := (Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
          (I.ideal (U i))) ^ (2 * N)
        ∃ e f : K,
          (e : X.presheaf.stalk x) =
            ((X.presheaf.germ (V i) x (hv i)).hom
              ((X.presheaf.map (homOfLE (sub i)).op).hom (a i))) ^ (2 * N) ∧
          (f : X.presheaf.stalk x) =
            ((X.presheaf.germ (V j) x (hv j)).hom
              ((X.presheaf.map (homOfLE (sub j)).op).hom (a j))) ^ (2 * N) ∧
          ∀ φ : K →ₗ[X.presheaf.stalk x] X.presheaf.stalk x,
            φ e = 1 → φ f = (u i j : X.presheaf.stalk x) ^ (2 * N) ∧
            ∀ ψ : K →ₗ[X.presheaf.stalk x] X.presheaf.stalk x,
              ψ f = 1 → ψ e = (↑((u i j)⁻¹) : X.presheaf.stalk x) ^ (2 * N) := by
  obtain ⟨u, pair⟩ := dualActual80 I x U hx a gen reg V sub hv N
  refine ⟨u, ?_⟩
  intro i j
  obtain ⟨e, f, he, hf, ev⟩ := pair i j
  refine ⟨e, f, he, hf, ?_⟩
  intro φ hφ
  refine ⟨?_, ?_⟩
  · rw [(ev φ).1, hφ, mul_one]
  · intro ψ hψ
    rw [(ev ψ).2, hψ, mul_one]

end Cartier473

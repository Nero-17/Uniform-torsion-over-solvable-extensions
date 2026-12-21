import FrameNat76

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem dualNat77 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ∀ i, X.presheaf.obj (Opposite.op (U i).1))
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {(X.presheaf.germ (U i).1 x (hx i)).hom (a i)})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x =>
      (X.presheaf.germ (U i).1 x (hx i)).hom (a i) * t))
    (V : ι → X.Opens) (sub : ∀ i, V i ≤ (U i).1) (hv : ∀ i, x ∈ V i)
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      ∀ (i j : ι) (K : Ideal (X.presheaf.stalk x)) (e f : K)
        (φ : K →ₗ[X.presheaf.stalk x] X.presheaf.stalk x),
        (e : X.presheaf.stalk x) =
          ((X.presheaf.germ (V i) x (hv i)).hom
            ((X.presheaf.map (homOfLE (sub i)).op).hom (a i))) ^ (2 * N) →
        (f : X.presheaf.stalk x) =
          ((X.presheaf.germ (V j) x (hv j)).hom
            ((X.presheaf.map (homOfLE (sub j)).op).hom (a j))) ^ (2 * N) →
        φ f = (u i j : X.presheaf.stalk x) ^ (2 * N) * φ e ∧
        φ e = (↑((u i j)⁻¹) : X.presheaf.stalk x) ^ (2 * N) * φ f := by
  obtain ⟨u, _, restricted, _, _, _⟩ := frameNat76 I x U hx a gen reg V sub hv N
  refine ⟨u, ?_⟩
  intro i j K e f φ he hf
  have ef : f = (u i j : X.presheaf.stalk x) ^ (2 * N) • e := by
    apply Subtype.ext
    change (f : X.presheaf.stalk x) =
      (u i j : X.presheaf.stalk x) ^ (2 * N) * (e : X.presheaf.stalk x)
    rw [hf, he, restricted i j, mul_pow, mul_comm]
  have val : φ f = (u i j : X.presheaf.stalk x) ^ (2 * N) * φ e := by
    rw [ef, map_smul, smul_eq_mul]
  refine ⟨val, ?_⟩
  rw [val, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end Cartier473

import FrameLayers67

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem frameNat76 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
    {ι : Type*} (U : ι → X.affineOpens) (hx : ∀ i, x ∈ (U i).1)
    (a : ∀ i, X.presheaf.obj (Opposite.op (U i).1))
    (gen : ∀ i, Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
      (I.ideal (U i)) = Ideal.span {(X.presheaf.germ (U i).1 x (hx i)).hom (a i)})
    (reg : ∀ i, Function.Injective (fun t : X.presheaf.stalk x =>
      (X.presheaf.germ (U i).1 x (hx i)).hom (a i) * t))
    (V : ι → X.Opens) (sub : ∀ i, V i ≤ (U i).1) (hv : ∀ i, x ∈ V i)
    (N : ℕ) :
    ∃ u : ι → ι → (X.presheaf.stalk x)ˣ,
      (∀ i j, (X.presheaf.germ (U j).1 x (hx j)).hom (a j) =
        (X.presheaf.germ (U i).1 x (hx i)).hom (a i) * (u i j : X.presheaf.stalk x)) ∧
      (∀ i j, (X.presheaf.germ (V j) x (hv j)).hom
          ((X.presheaf.map (homOfLE (sub j)).op).hom (a j)) =
        (X.presheaf.germ (V i) x (hv i)).hom
          ((X.presheaf.map (homOfLE (sub i)).op).hom (a i)) *
          (u i j : X.presheaf.stalk x)) ∧
      (∀ i j (z : (X.presheaf.stalk x)ˣ),
        (X.presheaf.germ (V j) x (hv j)).hom
          ((X.presheaf.map (homOfLE (sub j)).op).hom (a j)) =
        (X.presheaf.germ (V i) x (hv i)).hom
          ((X.presheaf.map (homOfLE (sub i)).op).hom (a i)) *
          (z : X.presheaf.stalk x) →
        z = u i j ∧ (z⁻¹) ^ (2 * N) = ((u i j)⁻¹) ^ (2 * N)) ∧
      (∀ i j k, ((u i k)⁻¹) ^ (2 * N) =
        ((u j k)⁻¹) ^ (2 * N) * ((u i j)⁻¹) ^ (2 * N)) ∧
      (∀ (i j : ι) (s : X.presheaf.obj (Opposite.op (U j).1))
          (t : X.presheaf.obj (Opposite.op (U i).1)),
        (X.presheaf.germ (U j).1 x (hx j)).hom (a j ^ (2 * N) * s) -
          (X.presheaf.germ (U i).1 x (hx i)).hom (a i ^ (2 * N) * t) ∈
          (Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
            (I.ideal (U i))) ^ (2 * N + 1) ↔
        (u i j : X.presheaf.stalk x) ^ (2 * N) *
          (X.presheaf.germ (U j).1 x (hx j)).hom s -
          (X.presheaf.germ (U i).1 x (hx i)).hom t ∈
          Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom (I.ideal (U i))) := by
  obtain ⟨u, hu, dual, layer⟩ := frameLayers67 I x U hx
    (fun i => (X.presheaf.germ (U i).1 x (hx i)).hom (a i)) gen reg N
  have res (i : ι) :
      (X.presheaf.germ (V i) x (hv i)).hom
        ((X.presheaf.map (homOfLE (sub i)).op).hom (a i)) =
        (X.presheaf.germ (U i).1 x (hx i)).hom (a i) :=
    X.presheaf.germ_res_apply (homOfLE (sub i)) x (hv i) (a i)
  refine ⟨u, hu, ?_, ?_, dual, ?_⟩
  · intro i j
    rw [res j, res i]
    exact hu i j
  · intro i j z hz
    rw [res j, res i] at hz
    have eq : z = u i j := by
      apply Units.ext
      apply reg i
      exact hz.symm.trans (hu i j)
    exact ⟨eq, by rw [eq]⟩
  intro i j s t
  simpa only [map_mul, map_pow] using layer i j
    ((X.presheaf.germ (U j).1 x (hx j)).hom s)
    ((X.presheaf.germ (U i).1 x (hx i)).hom t)

end Cartier473

import DualNat77

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem dualActual80 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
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
            φ f = (u i j : X.presheaf.stalk x) ^ (2 * N) * φ e ∧
            φ e = (↑((u i j)⁻¹) : X.presheaf.stalk x) ^ (2 * N) * φ f := by
  obtain ⟨u, dual⟩ := dualNat77 I x U hx a gen reg V sub hv N
  refine ⟨u, ?_⟩
  intro i j
  have mem (k : ι) :
      ((X.presheaf.germ (V k) x (hv k)).hom
        ((X.presheaf.map (homOfLE (sub k)).op).hom (a k))) ^ (2 * N) ∈
      (Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom
        (I.ideal (U i))) ^ (2 * N) := by
    have res := X.presheaf.germ_res_apply (homOfLE (sub k)) x (hv k) (a k)
    rw [I.cartier473_germ_eq (U := U i) (V := U k) (hx i) (hx k),
      gen k, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_of_eq (congrArg (fun z : X.presheaf.stalk x => z ^ (2 * N)) res.symm)
  exact ⟨⟨_, mem i⟩, ⟨_, mem j⟩, rfl, rfl, fun φ =>
    dual i j _ ⟨_, mem i⟩ ⟨_, mem j⟩ φ rfl rfl⟩

end Cartier473

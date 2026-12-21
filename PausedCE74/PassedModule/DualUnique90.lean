import DualEval84
import RankUnit

open AlgebraicGeometry CategoryTheory
namespace Cartier473

theorem dualUnique90 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X)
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
          ∃ φ : K →ₗ[X.presheaf.stalk x] X.presheaf.stalk x,
            φ e = 1 ∧ φ f = (u i j : X.presheaf.stalk x) ^ (2 * N) ∧
            ∃! w : (X.presheaf.stalk x)ˣ, φ f = (w : X.presheaf.stalk x) := by
  obtain ⟨u, pair⟩ := dualEval84 I x U hx a gen reg V sub hv N
  refine ⟨u, ?_⟩
  intro i j
  obtain ⟨e, f, he, hf, ev⟩ := pair i j
  refine ⟨e, f, he, hf, ?_⟩
  let b := (X.presheaf.germ (U i).1 x (hx i)).hom (a i)
  have inj (n : ℕ) : Function.Injective (fun t : X.presheaf.stalk x => b ^ n * t) := by
    induction n with
    | zero =>
      intro r s h
      simpa using h
    | succ n ih =>
      intro r s h
      apply ih
      apply reg i
      simpa only [b, pow_succ', mul_assoc] using h
  obtain ⟨E, hE⟩ := regularIdealFrame
    ((Ideal.map (X.presheaf.germ (U i).1 x (hx i)).hom (I.ideal (U i))) ^ (2 * N))
    (b ^ (2 * N)) (by change _ = Ideal.span {((X.presheaf.germ (U i).1 x (hx i)).hom (a i)) ^ (2 * N)}; rw [gen i, Ideal.span_singleton_pow]) (inj (2 * N))
  have one : E 1 = e := by
    apply Subtype.ext
    rw [hE, mul_one, he]
    have res := X.presheaf.germ_res_apply (homOfLE (sub i)) x (hv i) (a i)
    exact congrArg (fun z : X.presheaf.stalk x => z ^ (2 * N)) res.symm
  have norm : E.symm.toLinearMap e = 1 := by
    change E.symm e = 1
    rw [← one, E.symm_apply_apply]
  have val := (ev E.symm.toLinearMap norm).1
  refine ⟨E.symm.toLinearMap, norm, val, ?_⟩
  obtain ⟨w, hw⟩ := (u i j).isUnit.pow (2 * N)
  refine ⟨w, val.trans hw.symm, ?_⟩
  intro z hz
  exact Units.ext (hz.symm.trans (val.trans hw.symm))

end Cartier473

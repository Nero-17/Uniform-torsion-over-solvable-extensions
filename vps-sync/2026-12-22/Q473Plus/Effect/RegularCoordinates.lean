import Q473Plus.Effect.CanonicalForms
import Q473Plus.Effect.Differentials

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes Module KaehlerDifferential
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n m : ℕ}

theorem derivations_repr (z : Fin n → F) (d : Fin n → Derivation k F F)
    (hd : Matrix.of (fun i j => d i (z j)) = 1)
    (b : Basis (Fin n) F (KaehlerDifferential k F))
    (hb : ∀ i, D k F (z i) = b i) (i : Fin n) (x : F) :
    d i x = b.repr (D k F x) i := by
  have h : (d i).liftKaehlerDifferential = b.coord i := by
    apply b.ext
    intro j
    have eq := congrArg (fun A : Matrix (Fin n) (Fin n) F => A i j) hd
    rw [← hb,Derivation.liftKaehlerDifferential_comp_D]
    by_cases hji : i = j
    · subst j; simpa [hb,Basis.coord_apply,Basis.repr_self_apply,Finsupp.single_apply,Matrix.one_apply] using eq
    simpa [hji,Ne.symm hji,hb,Basis.coord_apply,Basis.repr_self_apply,Finsupp.single_apply,Matrix.one_apply] using eq
  change d i x = b.coord i (D k F x)
  rw [← h,Derivation.liftKaehlerDifferential_comp_D]

theorem regular_coordinates (z : Fin n → F) (d : Fin n → Derivation k F F)
    (hd : Matrix.of (fun i j => d i (z j)) = 1)
    (b : Basis (Fin n) F (KaehlerDifferential k F))
    (hb : ∀ i, D k F (z i) = b i) {g : F} (reg : Regular d m g)
    (O : ValuationSubring F) (disc : O = ⊤ ∨ IsDiscreteValuationRing O)
    (hc : ∀ c : k, algebraMap k F c ∈ O) :
    ∃ (a : O) (u : Fin n → O), g = a *
      (Matrix.of fun i j => b.repr (D k F (u j)) i).det ^ m := by
  obtain ⟨a,u,h⟩ : ∃ (a : O) (u : Fin n → O), g = a *
      (Matrix.of fun i j => d i (u j)).det ^ m := by
    rcases disc with ht | ht
    · subst O
      exact ⟨⟨g,trivial⟩, fun j => ⟨z j,trivial⟩, by
        change g = g * (Matrix.of fun i j => d i (z j)).det ^ m
        rw [hd, Matrix.det_one, one_pow, mul_one]⟩
    · exact reg O ht hc
  exact ⟨a,u,by simpa only [derivations_repr z d hd b hb] using h⟩
end Q473Plus.Effect.Degree

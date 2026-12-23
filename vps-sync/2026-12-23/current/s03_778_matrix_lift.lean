import s03_778_equiv
import s03_778_reduce
import s03_778_realize
import s03_778_action
import s03_778_conditional

namespace Q473.CE74.MatrixLift778
open Matrix Q473Plus.Surface778 Q473.CE74.Action778

theorem altJ {R : Type} [CommRing R] (x : I₄ → R) :
    (J (Fin 2) R).toBilin' x x = 0 := by
  rw [Matrix.toBilin'_apply', J, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib, mul_comm]

theorem mapPair {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) (x y : I₄ → R) :
    r (x ⬝ᵥ (J (Fin 2) R *ᵥ y)) =
      (r ∘ x) ⬝ᵥ (J (Fin 2) S *ᵥ (r ∘ y)) := by
  simp [J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, dotProduct,
    Fintype.sum_sum_type, Function.comp_def, map_sum]

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem liftVector (x : I₄ → ZMod ℓ) :
    ∃ y : I₄ → PadicInt ℓ, Reduction.r ℓ ∘ y = x := by
  choose y hy using fun i => Reduction.hr ℓ (x i)
  exact ⟨y, funext hy⟩

theorem matrix_lift (w : I₄ → ZMod ℓ) (b : ZMod ℓ) :
    ∃ g : symplecticGroup (Fin 2) (PadicInt ℓ), ∀ x : I₄ → ZMod ℓ,
      (reduction (Reduction.r ℓ) g).val *ᵥ x =
        x + (b * (x ⬝ᵥ (J (Fin 2) (ZMod ℓ) *ᵥ w))) • w := by
  obtain ⟨v, hv⟩ := liftVector ℓ w
  obtain ⟨a, ha⟩ := Reduction.hr ℓ b
  let B := (J (Fin 2) (PadicInt ℓ)).toBilin'
  let e := transEquiv B v a altJ
  have he : ∀ x y, e x ⬝ᵥ (J (Fin 2) (PadicInt ℓ) *ᵥ e y) =
      x ⬝ᵥ (J (Fin 2) (PadicInt ℓ) *ᵥ y) := by
    intro x y
    rw [← Matrix.toBilin'_apply', ← Matrix.toBilin'_apply']
    exact preserves B altJ v a x y
  obtain ⟨g, hg⟩ := symplectic_realize_778 e he
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨u, hu⟩ := liftVector ℓ x
  rw [← hu, ← compatible, hg]
  change Reduction.r ℓ ∘ (u + (a * (J (Fin 2) (PadicInt ℓ)).toBilin' u v) • v) = _
  rw [Matrix.toBilin'_apply', ← hv]
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, ha, mapPair]

theorem mem_range (w : I₄ → ZMod ℓ) (b : ZMod ℓ)
    (A : symplecticGroup (Fin 2) (ZMod ℓ))
    (hA : ∀ x : I₄ → ZMod ℓ, A.val *ᵥ x =
      x + (b * (x ⬝ᵥ (J (Fin 2) (ZMod ℓ) *ᵥ w))) • w) :
    A ∈ (reduction (Reduction.r ℓ)).range := by
  obtain ⟨g, hg⟩ := matrix_lift ℓ w b
  exact ⟨g, faithful _ _ (fun x => (hg x).trans (hA x).symm)⟩

end Q473.CE74.MatrixLift778

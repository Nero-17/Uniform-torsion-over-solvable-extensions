import Mathlib

noncomputable section
namespace Q473.CE74.DecodeBlocks991

variable {k A : Type*} [Field k] [Field A] [Algebra k A]
variable {N : ℕ} {E M H S : Type*}

/-- The four index families may repeat a coefficient even across blocks. -/
def address (e : E → Fin N) (m : M → Fin N) (h : H → Fin N) (s : S → Fin N) :
    E ⊕ M ⊕ H ⊕ S → Fin N :=
  Sum.elim e (Sum.elim m (Sum.elim h s))

theorem read_blocks (F : IntermediateField k A) (v : Fin N → F)
    (e : E → Fin N) (m : M → Fin N) (h : H → Fin N) (s : S → Fin N) :
    (∀ i, v (address e m h s (.inl i)) = v (e i)) ∧
    (∀ i, v (address e m h s (.inr (.inl i))) = v (m i)) ∧
    (∀ i, v (address e m h s (.inr (.inr (.inl i)))) = v (h i)) ∧
    (∀ i, v (address e m h s (.inr (.inr (.inr i)))) = v (s i)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem reflect_zero {ι : Type*} (F : IntermediateField k A)
    (v : ι → F) (p : MvPolynomial ι k) :
    MvPolynomial.aeval v p = 0 ↔
      MvPolynomial.aeval (fun i => (v i : A)) p = 0 := by
  let inclusion : F →ₐ[k] A := IsScalarTower.toAlgHom k F A
  have eq : inclusion.comp (MvPolynomial.aeval v) =
      (MvPolynomial.aeval (fun i => (v i : A)) : MvPolynomial ι k →ₐ[k] A) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X] <;> rfl
  have he : inclusion (MvPolynomial.aeval v p) =
      MvPolynomial.aeval (fun i => (v i : A)) p :=
    DFunLike.congr_fun eq p
  rw [← he]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact inclusion.injective (h.trans (map_zero inclusion).symm)

theorem decode_joint (F : IntermediateField k A) [FiniteDimensional k F]
    (v : Fin N → F) (e : E → Fin N) (m : M → Fin N) (h : H → Fin N) (s : S → Fin N)
    {I J : Type*} [Finite I] [Finite J]
    (equations : I → MvPolynomial (E ⊕ M ⊕ H ⊕ S) k)
    (inequations : J → MvPolynomial (E ⊕ M ⊕ H ⊕ S) k) :
    (∀ i j, address e m h s i = address e m h s j →
      v (address e m h s i) = v (address e m h s j)) ∧
    (((∀ i, MvPolynomial.aeval (v ∘ address e m h s) (equations i) = 0) ∧
      (∀ j, MvPolynomial.aeval (v ∘ address e m h s) (inequations j) ≠ 0)) ↔
     ((∀ i, MvPolynomial.aeval (fun a => (v (address e m h s a) : A)) (equations i) = 0) ∧
      (∀ j, MvPolynomial.aeval (fun a => (v (address e m h s a) : A)) (inequations j) ≠ 0))) := by
  refine ⟨fun _ _ hij => congrArg v hij, and_congr ?_ ?_⟩
  · exact forall_congr' fun i => reflect_zero F (v ∘ address e m h s) (equations i)
  · exact forall_congr' fun j => not_congr (reflect_zero F (v ∘ address e m h s) (inequations j))

end Q473.CE74.DecodeBlocks991
#print axioms Q473.CE74.DecodeBlocks991.read_blocks
#print axioms Q473.CE74.DecodeBlocks991.reflect_zero
#print axioms Q473.CE74.DecodeBlocks991.decode_joint

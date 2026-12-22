import Q473Plus.Effect.AssignmentGate
import Q473Plus.Effect.JointGraph
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
open scoped TensorProduct
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [CommRing L] [Algebra K L] {n m : ℕ}

def tensorGenerators (x : Fin n → R) (y : Fin m → L) : Fin (n+m) → R ⊗[K] L :=
  Fin.append (fun i => x i ⊗ₜ[K] (1:L)) (fun j => (1:R) ⊗ₜ[K] y j)

def tensorEquations (E : List (Formula K (Fin n))) (F : List (Formula K (Fin m))) :=
  E.map (Formula.relabel (Fin.castAdd m)) ++ F.map (Formula.relabel (Fin.natAdd n))

theorem tensor_generates (x : Fin n → R) (y : Fin m → L)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (hy : Algebra.adjoin K (Set.range y) = ⊤) :
    Algebra.adjoin K (Set.range (tensorGenerators (K := K) x y)) = ⊤ := by
  let A := Algebra.adjoin K (Set.range (tensorGenerators (K := K) x y))
  have left : ⊤ ≤ A.comap (Algebra.TensorProduct.includeLeft : R →ₐ[K] R ⊗[K] L) := by
    rw [← hx]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨Fin.castAdd m i, Fin.append_left _ _ _⟩
  have right : ⊤ ≤ A.comap (Algebra.TensorProduct.includeRight : L →ₐ[K] R ⊗[K] L) := by
    rw [← hy]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨Fin.natAdd n i, Fin.append_right _ _ _⟩
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => exact A.add_mem h k
  | tmul r l =>
    have hr : r ⊗ₜ[K] (1:L) ∈ A := @left r trivial
    have hl : (1:R) ⊗ₜ[K] l ∈ A := @right l trivial
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using A.mul_mem hr hl

theorem relations_of_assignments (x : Fin n → R) (E : List (Formula K (Fin n)))
    (h : ∀ (B : Type) [CommRing B] [Algebra K B] (z : Fin n → B),
      (∀ p ∈ E, chartExpression z p = 0) ↔ ∃ v : R →ₐ[K] B, ∀ i, v (x i) = z i) :
    relations x E := by
  let I := Ideal.span ((fun p : Formula K (Fin n) => p.poly id) '' {p | p ∈ E})
  let q := Ideal.Quotient.mkₐ K I
  apply le_antisymm
  · have eq : aeval (R := K) (fun i => q (X i)) = q := by ext; simp
    obtain ⟨v,hv⟩ := (h _ (fun i => q (X i))).mp (by
      intro p hp
      rw [← expression_aeval,eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p,hp,rfl⟩))
    have ev : v.comp (aeval x) = q := by ext; simp [hv]
    intro p hp
    change p ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← ev, AlgHom.comp_apply, show aeval (R := K) x p = 0 from hp,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact RingHom.mem_ker.mpr ((expression_aeval x p).trans
      ((h R x).mpr ⟨AlgHom.id K R, fun _ => rfl⟩ p hp))

theorem tensor_relabel (z : Fin m → L) (f : Fin n → Fin m) (p : Formula K (Fin n)) :
    chartExpression z (p.relabel f) = chartExpression (z ∘ f) p := by
  induction p <;> simp_all [Formula.relabel,chartExpression]

theorem tensor_relations (x : Fin n → R) (y : Fin m → L)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (E : List (Formula K (Fin n))) (F : List (Formula K (Fin m)))
    (he : relations x E) (hf : relations y F) :
    relations (tensorGenerators (K := K) x y) (tensorEquations E F) := by
  apply relations_of_assignments
  intro B _ _ z
  have split : (∀ p ∈ tensorEquations E F, chartExpression z p = 0) ↔
      (∀ p ∈ E, chartExpression (z ∘ Fin.castAdd m) p = 0) ∧
      (∀ p ∈ F, chartExpression (z ∘ Fin.natAdd n) p = 0) := by
    rw [tensorEquations,List.forall_mem_append]
    simp only [List.forall_mem_map,tensor_relabel]
  rw [split, algebra_assignment x hx E he, algebra_assignment y hy F hf]
  constructor
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    refine ⟨Algebra.TensorProduct.lift v w (fun _ _ => Commute.all _ _),?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [tensorGenerators,Fin.append_left,Algebra.TensorProduct.lift_tmul,hv]
    · simp [tensorGenerators,Fin.append_right,Algebra.TensorProduct.lift_tmul,hw]
  · rintro ⟨v,hv⟩
    refine ⟨⟨v.comp Algebra.TensorProduct.includeLeft,fun i => ?_⟩,
      ⟨v.comp Algebra.TensorProduct.includeRight,fun i => ?_⟩⟩
    · simpa [tensorGenerators,Fin.append_left] using hv (Fin.castAdd m i)
    · simpa [tensorGenerators,Fin.append_right] using hv (Fin.natAdd n i)
end Q473Plus.Effect.Payload

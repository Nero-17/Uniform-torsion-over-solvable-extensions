import Q473Plus.Effect.PrimitiveDegree
import Q473Plus.Effect.ResidueCoordinates
import Q473Plus.Effect.ResidueEquations
import Q473Plus.Effect.RootInterpolation
import Q473Plus.Effect.RootInjective
import Q473Plus.Effect.SplitRoots

namespace Q473Plus.Effect.Degree
open Polynomial
variable {K L ι : Type} [Field K] [Field L] {e : ℕ}

def fibre (f : Polynomial K) (E : Set (MvPolynomial ι K)) :=
  {p : ι → Polynomial K // (∀ i, (p i).degree < f.degree) ∧
    ∀ F ∈ E, (MvPolynomial.aeval p F) %ₘ f = 0}

def points (E : Set (MvPolynomial ι K)) (L : Type) [Field L] [Algebra K L] :=
  {x : ι → L // ∀ F ∈ E, MvPolynomial.aeval x F = 0}

theorem field_fibre [Algebra K L] [FiniteDimensional K L] [CharZero K]
    (E : Set (MvPolynomial ι K)) :
    ∃ f : Polynomial K, f.Monic ∧ f.Separable ∧ f.natDegree = Module.finrank K L ∧
      Nonempty (points E L ↪ fibre f E) := by
  obtain ⟨a,ha,hm,hs,hd⟩ := exists_primitive_degree (K := K) (L := L)
  choose rep deg ev using exists_coordinate a ha
  refine ⟨_,hm,hs,hd,⟨⟨fun x => ⟨fun i => rep (x.val i), fun _ => deg _, ?_⟩, ?_⟩⟩⟩
  · intro F hF
    rw [residue_zero_iff a]
    simp only [ev]
    exact x.property F hF
  · intro x y h
    apply Subtype.ext
    funext i
    have eq : rep (x.val i) = rep (y.val i) := congrFun (congrArg Subtype.val h) i
    exact (ev _).symm.trans ((congrArg (Polynomial.aeval a) eq).trans (ev _))

theorem split_fibre [IsAlgClosed K] (f : Polynomial K) (hm : f.Monic)
    (hs : f.Separable) (hd : f.natDegree = e) (E : Set (MvPolynomial ι K)) :
    Nonempty (fibre f E ≃ (Fin e → points E K)) := by
  obtain ⟨r,hr,hf⟩ := split_roots f hm hs hd
  have deg : f.degree = e := by rw [degree_eq_natDegree hm.ne_zero,hd]
  have test (p : ι → Polynomial K) (F : MvPolynomial ι K) :
      (MvPolynomial.aeval p F) %ₘ f = 0 ↔
        ∀ i, MvPolynomial.aeval (fun j => (p j).eval (r i)) F = 0 := by
    have eq (i) : ((MvPolynomial.aeval p F) %ₘ f).eval (r i) =
        MvPolynomial.aeval (fun j => (p j).eval (r i)) F := by
      have comp : (Polynomial.aeval (r i)).comp (MvPolynomial.aeval p) =
          MvPolynomial.aeval (fun j => (p j).eval (r i)) := by
        ext j
        simp
      rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,hf,zero_mul,sub_zero,
        ← comp,AlgHom.comp_apply]
      simp
    constructor
    · intro h i
      rw [← eq, h, eval_zero]
    · intro h
      apply roots_injective r hr
      · rw [← deg]; exact degree_modByMonic_lt _ hm
      · simp
      · intro i; rw [eval_zero,eq,h]
  let φ : fibre f E → Fin e → points E K := fun p i =>
    ⟨fun j => (p.val j).eval (r i),fun F hF => (test _ _).mp (p.property.2 F hF) i⟩
  refine ⟨Equiv.ofBijective φ ⟨?_,?_⟩⟩
  · intro p q h
    apply Subtype.ext
    funext j
    apply roots_injective r hr
    · rw [← deg]; exact p.property.1 j
    · rw [← deg]; exact q.property.1 j
    · intro i; exact congrFun (congrArg Subtype.val (congrFun h i)) j
  · intro y
    choose p hp ev using fun j => interpolate r hr (fun i => (y i).val j)
    refine ⟨⟨p, fun j => deg.symm ▸ hp j, ?_⟩,?_⟩
    · intro F hF
      apply (test _ _).mpr
      intro i
      simp only [ev]
      exact (y i).property F hF
    · funext i
      apply Subtype.ext
      funext j
      exact ev j i

end Q473Plus.Effect.Degree

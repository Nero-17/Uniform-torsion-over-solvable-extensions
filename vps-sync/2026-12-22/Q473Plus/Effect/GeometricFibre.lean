import Q473Plus.Effect.AlgebraResidue
import Q473Plus.Effect.AlgebraNaturality
import Q473Plus.Effect.RootAlgebraInterp
import Q473Plus.Effect.RootAlgebraInj
import Q473Plus.Effect.SplitRoots

namespace Q473Plus.Effect.Degree
open Polynomial
variable {K R S ι : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {e : ℕ}

def algebraFibre (f : Polynomial K) (E : Set (MvPolynomial ι K)) (R : Type)
    [CommRing R] [Algebra K R] :=
  {p : ι → Polynomial R // (∀ j, (p j).degree < f.degree) ∧
    ∀ F ∈ E, (MvPolynomial.aeval p F) %ₘ f.map (algebraMap K R) = 0}

def algebraPoints (E : Set (MvPolynomial ι K)) (R : Type) [CommRing R] [Algebra K R] :=
  {x : ι → R // ∀ F ∈ E, MvPolynomial.aeval x F = 0}

variable (f : Polynomial K) (E : Set (MvPolynomial ι K))
    (r : Fin e → K) (hr : Function.Injective r) (hf : ∀ i, f.eval (r i) = 0)

def rootValues (hf : ∀ i, f.eval (r i) = 0) (p : algebraFibre f E R) :
    Fin e → algebraPoints E R := fun i =>
  ⟨fun j => (p.val j).eval (algebraMap K R (r i)),fun F hF => by
    rw [← algebra_residue _ _ (hf i) p.val F,p.property.2 F hF,eval_zero]⟩

include hr in
theorem rootValues_bijective (hf : ∀ i, f.eval (r i) = 0) (hm : f.Monic)
    (hd : f.natDegree = e) :
    Function.Bijective (rootValues (R := R) f E r hf) := by
  have deg : f.degree = e := by rw [degree_eq_natDegree hm.ne_zero,hd]
  constructor
  · intro p q h
    apply Subtype.ext
    funext j
    apply algebra_inj r hr
    · rw [← deg]; exact p.property.1 j
    · rw [← deg]; exact q.property.1 j
    · intro i; exact congrFun (congrArg Subtype.val (congrFun h i)) j
  · intro y
    choose p hp ev using fun j => algebra_interp r hr (fun i => (y i).val j)
    refine ⟨⟨p,fun j => deg.symm ▸ hp j,?_⟩,?_⟩
    · intro F hF
      by_cases nz : Nontrivial R
      · letI := nz
        apply algebra_inj r hr
        · rw [← deg,← hm.degree_map (algebraMap K R)]
          exact degree_modByMonic_lt _ (hm.map _)
        · simp
        · intro i
          rw [algebra_residue _ _ (hf i),eval_zero]
          simp only [ev]
          exact (y i).property F hF
      · letI := not_nontrivial_iff_subsingleton.mp nz
        exact Subsingleton.elim _ _
    · funext i
      apply Subtype.ext
      funext j
      exact ev j i

noncomputable def fibreMap (hm : f.Monic) (φ : R →ₐ[K] S) (p : algebraFibre f E R) :
    algebraFibre f E S :=
  ⟨fun j => (p.val j).map φ.toRingHom,fun j => (degree_map_le).trans_lt (p.property.1 j),
    fun F hF => by rw [← algebra_naturality φ f hm p.val F,p.property.2 F hF,Polynomial.map_zero]⟩

theorem rootValues_natural (hf : ∀ i, f.eval (r i) = 0) (hm : f.Monic)
    (φ : R →ₐ[K] S) (p : algebraFibre f E R) (i : Fin e) (j : ι) :
    (rootValues f E r hf (fibreMap f E hm φ p) i).val j =
      φ ((rootValues f E r hf p i).val j) := by
  change ((p.val j).map φ.toRingHom).eval (algebraMap K S (r i)) =
    φ ((p.val j).eval (algebraMap K R (r i)))
  rw [← φ.commutes]
  exact Polynomial.eval_map_apply φ.toRingHom _

end Q473Plus.Effect.Degree

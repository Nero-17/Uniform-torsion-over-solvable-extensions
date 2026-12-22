import Q473Plus.Effect.ErasedJacobian
import Q473Plus.Effect.NonemptyTest
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

namespace Q473Plus.Effect.Payload
open Atlas TensorProduct

theorem smooth_field_reduced (K S : Type) [Field K] [CommRing S] [Algebra K S]
    [Algebra.Smooth K S] : IsReduced S := by
  constructor
  intro x hx
  by_contra nz
  let I : Ideal S :=
    { carrier := {a | a * x = 0}
      zero_mem' := zero_mul _
      add_mem' := fun {a b} ha hb => by
        change (a+b)*x = 0
        rw [add_mul, show a*x = 0 from ha, show b*x = 0 from hb, add_zero]
      smul_mem' := fun a b h => by
        change a * b * x = 0
        rw [mul_assoc, show b*x = 0 from h, mul_zero] }
  have ne : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    exact fun h => nz ((one_mul x).symm.trans h)
  obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal I ne
  obtain ⟨f,hf,n,alg,tower,et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  let R := MvPolynomial (Fin n) K
  let B := Localization.Away f
  have : IsReduced (FractionRing R ⊗[R] B) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  have : IsReduced B := isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[R] FractionRing R ⊗[R] B)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))
  have hz : algebraMap S B x = 0 := (hx.map (algebraMap S B)).eq_zero
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B x).mp hz
  exact hf (hp.isPrime.mem_of_pow_mem m (le (show f^m ∈ I from hm)))

open MvPolynomial

theorem geometric_radical {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (E : List (Formula K (Fin n)))
    (smooth : Algebra.Smooth K (MvPolynomial (Fin n) K ⧸ equationIdeal E)) :
    (Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω))).IsRadical := by
  let R := MvPolynomial (Fin n) K
  let f := Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K Ω).toRingEquiv
  have eq (u : Formula K (Fin n)) : e (f (u.poly id)) = u.poly (algebraMap K Ω) := by
    change MvPolynomial.algebraTensorAlgEquiv K Ω ((1 : Ω) ⊗ₜ[K] u.poly id) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    induction u <;> simp_all only [Formula.poly, id_eq, map_C, map_X, map_add, map_sub, map_mul]
  have he : ((equationIdeal E).map f).map e = Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω)) := by
    rw [equationIdeal, Ideal.map_span, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,(eq _).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨_,⟨E.get j,List.get_mem E j,rfl⟩,rfl⟩,eq _⟩
  have : IsReduced (Ω ⊗[K] (R ⧸ equationIdeal E)) :=
    smooth_field_reduced Ω (Ω ⊗[K] (R ⧸ equationIdeal E))
  let iso := (Algebra.TensorProduct.tensorQuotientEquiv (R := K) Ω R Ω
    (equationIdeal E)).toRingEquiv.trans (Ideal.quotientEquiv _ _ e he.symm)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective iso.symm iso.symm.injective

end Q473Plus.Effect.Payload

import TowerCad20Twist

namespace Q473Plus.Cad
open MvPolynomial

variable {k : Type} [Field k] {N : ℕ}

noncomputable def cadProjectiveCoordinates
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime]
    (b : Fin (N+1)) (hb : X b ∉ I) (j : Fin (N+1)) :
    cadProjectiveField I :=
  let A := MvPolynomial (Fin (N+1)) k ⧸ I
  let x := fun i => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X i))
  ⟨x j / x b, IntermediateField.subset_adjoin _ _ ⟨j,b,hb,rfl⟩⟩

theorem cad_projective_coordinates_base
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime]
    (b : Fin (N+1)) (hb : X b ∉ I) :
    cadProjectiveCoordinates I b hb b = 1 := by
  let A := MvPolynomial (Fin (N+1)) k ⧸ I
  have h : algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X b)) ≠ 0 := by
    intro he
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A (FractionRing A) (he.trans (map_zero _).symm)))
  exact Subtype.ext (div_self h)

def cadTwistedLocal {F ι : Type} [Field F] [Algebra k F] {n m : ℕ}
    (x : ι → F) (v : CadForm k F n m) : Prop :=
  ∀ a, x a ≠ 0 → x a • v ∈ Submodule.span (cadAffineRing k x a)
    (Set.range (cadLocalTensor k (cadAffineRing k x a) n m))

theorem cad_transfer_to_closed_set [NumberField k] (lang : cadProjectiveLang)
    {R S B : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Algebra k S]
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime]
    (hom : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (b : Fin (N+1)) (hb : X b ∉ I)
    (n m : ℕ) (hn : 0 < n)
    (indices : Fin n → Fin (N+1))
    (ht : IsTranscendenceBasis k (fun j => cadProjectiveCoordinates I b hb (indices j)))
    (v : CadForm k (cadProjectiveField I) n m) (hv : v ≠ 0)
    (hs : cadTwistedLocal (cadProjectiveCoordinates I b hb) v)
    (z : Fin (N+1) → S)
    (dom : ∀ (G : MvPolynomial (Fin (N+1)) k) (e : ℕ), G.IsHomogeneous e →
      (aeval z G = 0 ↔ G ∈ I))
    (eqs : ∀ G ∈ I, aeval z G = 0)
    (base : B → R →+* k) (Z : ℕ → Set B)
    (hz : ∀ r : R, r ≠ 0 → ∃ l, ∀ x, base x r = 0 → x ∈ Z l)
    (lift : B → Prop)
    (hl : ∀ x, lift x → ∃ y : S →ₐ[k] k,
      ∀ r, y (algebraMap R S r) = base x r) :
    ∃ l, ∀ x, lift x → x ∈ Z l := by
  have hbase := cad_projective_coordinates_base I b hb
  have hne : cadProjectiveCoordinates I b hb b ≠ 0 := hbase.symm ▸ one_ne_zero
  have gt := cad_general_of_twisted_section (cadProjectiveCoordinates I b hb)
    b hne indices (by simpa only [hbase,div_one] using ht) v hv hs
  have hz' : z b ≠ 0 := by
    intro he
    apply hb
    apply (dom (X b) 1 (isHomogeneous_X _ _)).mp
    simpa using he
  exact cad_arithmetic_input lang I hom n hn gt z dom eqs b hz' base Z hz lift hl

end Q473Plus.Cad

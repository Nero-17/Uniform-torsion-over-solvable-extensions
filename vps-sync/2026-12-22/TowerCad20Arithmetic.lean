import TowerCad20General
import TowerCad20Pull

namespace Q473Plus.Cad
open MvPolynomial

/- Mathematical transcription of the first conjunct of the project-05
BombieriLangBound, specialized to the base field. Source: Sutherland archive,
statements/BombieriLangConjecture.lean, lines 28–52 and 65–98. -/
variable {k : Type} [Field k] {N : ℕ}

noncomputable def cadProjectiveField
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime] :
    IntermediateField k (FractionRing (MvPolynomial (Fin (N+1)) k ⧸ I)) :=
  let A := MvPolynomial (Fin (N+1)) k ⧸ I
  let x := fun i => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X i))
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ I ∧ y = x i / x j}

def cadDivisorial (k F : Type) [Field k] [Field F] [Algebra k F]
    (n : ℕ) (O : ValuationSubring F) : Prop :=
  (∀ a : k, algebraMap k F a ∈ O) ∧ O ≠ ⊤ ∧
    ∃ z : Fin (n-1) → F, (∀ i, z i ∈ O) ∧
      ∀ p : MvPolynomial (Fin (n-1)) k, p ≠ 0 → O.valuation (aeval z p) = 1

def cadGeneralType (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ) : Prop :=
  (∃ t : Fin n → F, IsTranscendenceBasis k t) ∧
    ∃ (m : ℕ) (ω : Fin (n+1) → CadForm k F n m),
      (ω 0 ≠ 0 ∧ ∃ g : Fin n → F, AlgebraicIndependent k g ∧
        ∀ j, ω j.succ = g j • ω 0) ∧
      ∀ j (O : ValuationSubring F), cadDivisorial k F n O →
        ∃ (l : ℕ) (d : Fin l → F) (z : Fin l → Fin m → Fin n → F),
          (∀ u, d u ∈ O) ∧ (∀ u e i, z u e i ∈ O) ∧
          ω j = ∑ u, d u • cadPure k (z u)

def cadProjectiveLang : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (M : ℕ)
    (J : Ideal (MvPolynomial (Fin (M+1)) L)) [J.IsPrime],
    (∀ p ∈ J, ∀ d, homogeneousComponent d p ∈ J) →
    (∃ b, X b ∉ J) → ∀ n : ℕ, 0 < n →
    cadGeneralType L (cadProjectiveField J) n →
    ∃ (G : MvPolynomial (Fin (M+1)) L) (e : ℕ), G.IsHomogeneous e ∧ G ∉ J ∧
      ∀ v : Fin (M+1) → L, (v ≠ 0 ∧ ∀ p ∈ J, aeval v p = 0) → aeval v G = 0

theorem cad_general_type_of_spans
    {F ι : Type} [Field F] [Algebra k F] [Finite ι]
    {n m : ℕ} (x : ι → F) (hx : x ≠ 0)
    (t : Fin n → F) (ht : IsTranscendenceBasis k t)
    (v : CadForm k F n m) (hv : v ≠ 0)
    (c : Fin (n+1) → F) (hc : c 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun j : Fin n => c j.succ / c 0))
    (hs : ∀ b, x b ≠ 0 → ∀ j,
      c j • v ∈ Submodule.span (cadAffineRing k x b)
        (Set.range (cadLocalTensor k (cadAffineRing k x b) n m))) :
    cadGeneralType k F n := by
  obtain ⟨hd, r, ω, hi, hr⟩ := cad_general_from_affine_spans k x hx t ht v hv c hc ha hs
  exact ⟨hd, r, ω, hi, fun j O h => hr j O h.1⟩

theorem cad_arithmetic_input [NumberField k] (lang : cadProjectiveLang)
    {R S B : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Algebra k S]
    (I : Ideal (MvPolynomial (Fin (N+1)) k)) [I.IsPrime]
    (hom : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (n : ℕ) (hn : 0 < n) (gt : cadGeneralType k (cadProjectiveField I) n)
    (z : Fin (N+1) → S)
    (dom : ∀ (G : MvPolynomial (Fin (N+1)) k) (e : ℕ), G.IsHomogeneous e →
      (aeval z G = 0 ↔ G ∈ I))
    (eqs : ∀ G ∈ I, aeval z G = 0) (b : Fin (N+1)) (hb : z b ≠ 0)
    (base : B → R →+* k) (Z : ℕ → Set B)
    (hz : ∀ r : R, r ≠ 0 → ∃ l, ∀ x, base x r = 0 → x ∈ Z l)
    (lift : B → Prop)
    (hl : ∀ x, lift x → ∃ y : S →ₐ[k] k,
      ∀ r, y (algebraMap R S r) = base x r) :
    ∃ l, ∀ x, lift x → x ∈ Z l := by
  have hrel : X b ∉ I := fun h => hb (by simpa using eqs (X b) h)
  exact cad_pull_projective_form I (lang k N I hom ⟨b,hrel⟩ n hn gt)
    z dom eqs b hb base Z hz lift hl

end Q473Plus.Cad

import Q473Plus.Effect.RelationDecision
import Q473Plus.Effect.OpenChart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
variable {K R : Type} [Field K] [Encodable K] [DecidableEq K]
  [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}

omit [Encodable K] [DecidableEq K] in theorem generic_relations (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E) :
    relations (algebraMap R (FractionRing R) ∘ x) E := by
  unfold relations at *
  rw [← rel]
  have e : aeval (R := K) (algebraMap R (FractionRing R) ∘ x) =
      (IsScalarTower.toAlgHom K R (FractionRing R)).comp (aeval x) := by
    ext; simp
  rw [e]
  ext p
  simp only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    AlgHom.comp_apply,IsScalarTower.coe_toAlgHom',map_eq_zero_iff _
      (IsFractionRing.injective R (FractionRing R))]

def livePatch (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E)
    (q : Formula K (Fin n)) : {b : Bool // b = true ↔ aeval x (q.poly id) ≠ 0} := by
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun z => ⟨Encodable.encode z,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check : C → Bool := Sum.elim (zeroCheck E q) (matrixCheck E q)
  have yes : (∃ c, zeroCheck E q c = true) ↔ aeval x (q.poly id) = 0 := by
    rw [zeroCheck_spec,← rel,RingHom.mem_ker]; rfl
  have no : (∃ c, matrixCheck E q c = true) ↔ aeval x (q.poly id) ≠ 0 := by
    rw [matrixCheck_iff _ E (generic_relations x E rel),← expression_aeval]
    have e : aeval (R := K) (algebraMap R (FractionRing R) ∘ x) =
        (IsScalarTower.toAlgHom K R (FractionRing R)).comp (aeval x) := by ext; simp
    simp only [e,AlgHom.comp_apply,IsScalarTower.coe_toAlgHom']
    exact not_congr (map_eq_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R)))
  have hit : ∃ z, check z = true := by
    by_cases h : aeval x (q.poly id) = 0
    · obtain ⟨z,hz⟩ := yes.mpr h
      exact ⟨.inl z,hz⟩
    · obtain ⟨z,hz⟩ := no.mpr h
      exact ⟨.inr z,hz⟩
  obtain ⟨z,hz⟩ := certificate decode onto check hit
  cases z with
  | inl t => exact ⟨false,iff_of_false Bool.false_ne_true (not_not.mpr (yes.mp ⟨t,hz⟩))⟩
  | inr t => exact ⟨true,iff_of_true rfl (no.mp ⟨t,hz⟩)⟩
theorem livePatch_iff {X : Scheme.{0}} (j : Spec (CommRingCat.of R) ⟶ X)
    (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E)
    (q : Formula K (Fin n)) :
    (livePatch x E rel q).val = true ↔ (patchOpen j (aeval x (q.poly id))).Nonempty := by
  rw [(livePatch x E rel q).property]
  have im : (patchOpen j (aeval x (q.poly id))).Nonempty ↔
      (PrimeSpectrum.basicOpen (aeval x (q.poly id)) : Set (PrimeSpectrum R)).Nonempty :=
    Set.image_nonempty
  rw [im,← not_iff_not,not_not,Set.not_nonempty_iff_eq_empty]
  change _ ↔ (PrimeSpectrum.basicOpen (aeval x (q.poly id)) : Set (PrimeSpectrum R)) =
      ((⊥ : TopologicalSpace.Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R))
  rw [SetLike.coe_set_eq,PrimeSpectrum.basicOpen_eq_bot_iff,isNilpotent_iff_eq_zero]
end Q473Plus.Effect.Payload



import Q473Plus.Effect.GateRequest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
variable {L Ω S R J : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Countable L] [Encodable L] [Field S] [Algebra L S] [DecidableEq S]
    [Fintype J] [Encodable J] [CommRing R] [Algebra L R] [DecidableEq R] {d p l : ℕ}
    (A : J → Subalgebra L S) (f : ℕ → S) (g : ∀ j, ℕ → A j)
    (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (solve : Query L Empty → Bool)
    (E : List (Formula L (Fin d))) (r : Fin p → R) (F : List (Formula L (Fin p)))
    (emit : SectionWitness A l → (Fin d → Formula L (Fin p)) → RawRequest)

set_option maxHeartbeats 1700000 in
theorem gateRequest_exists [DecidableEq L] [DecidableEq J]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin L (Set.range (gens j)) = ⊤)
    (j₀ : J)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (aux : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin L (insert (((aux j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra L S)
    (coord : ∀ q, B q = Algebra.adjoin L (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin L (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
 (hf : Function.Surjective f) (hg : ∀ j, Function.Surjective (g j))
    (large : ℵ₀ < #Ω) (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T : Scheme.{0}} [IsIntegral T] (i : J)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k]
    (x : Fin d → A i) (full : Algebra.adjoin L (Set.range x) = ⊤) (source : relations x E)
    (span : Algebra.adjoin L (Set.range r) = ⊤) (rel : relations r F)
    (σ : A i →ₐ[L] R) [IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k)] :
    ∃ code b, gateRequest A f g h t H solve E r F emit code = some b := by
  obtain ⟨e,b,c,s,W,V,inv,pass⟩ := sectionGate_exists A gens generates h t j₀ H mem pivot
    aux δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart big
  let G := fun j => (localFormula r span (σ (x j))).val
  let w : SectionWitness A l := ⟨e,b,c,s,W,inv,V⟩
  have h := (gateRequest_iff A f g h t H solve E r F emit hf hg large correct i k x full source
    span rel (emit w G)).mpr ⟨w,G,pass,⟨σ,fun j => (localFormula r span (σ (x j))).property.symm,
      inferInstance⟩,rfl⟩
  obtain ⟨code,hc⟩ := h
  exact ⟨code,_,hc⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

import Q473Plus.Effect.PresentedEmpty
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K I : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype I] (π : X ⟶ Spec (CommRingCat.of K))

def onEmptyPatch (D : X.Modules) (g : X ⟶ projective I)
    (solver : Input × ℤ →. Cut) : Prop :=
    ∀ {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
      [IsOpenImmersion j], j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      IsIso ((𝟙 X) ∣_ (j ''ᵁ ⊤)) → ((j ''ᵁ ⊤) : Set X).Nonempty →
    ∀ {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
      (field : Coeff) (patch : EqPatch) (p : Packet)
      {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z'),
      Algebra.adjoin K (Set.range x) = ⊤ →
      presentedEmpty π j D g e α x field patch p P Q →
      ∀ N : ℤ, ∃ out ∈ solver (request field patch p,N), solvedEmpty π j α x P Q N out m

variable {S J : Type} [Field S] [Algebra K S] [Fintype J] [Encodable J]
  (A : J → Subalgebra K S) {l b c m n : ℕ}
  (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
  (i : J) (j : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion j]

theorem patch_return (D : X.Modules) (g : X ⟶ projective I) (e : Fin m ≃ I)
    (solver : Input × ℤ →. Cut) (applySolver : onEmptyPatch π D g solver)
    (ext : NormalizedExtension) (α : K) (field : Coeff) (hf : Represents field α)
    (x : Fin n → A i) (eqs : List (Atlas.Formula K (Fin n))) (rel : relations x eqs)
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i))))
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (p : Packet) (pair : realizesPair A H T α b c i x p.1)
    (P : ChartSystem j (posCoords A H i b c)) (Q : ChartSystem j (negCoords A H T i c))
    (laws : presentedEmpty π j D g e α x field (equations α hf.2 eqs) p P Q)
    (N : ℤ) :
    ∃ out ∈ solver (request field (equations α hf.2 eqs) p,N),
      returnLaw α (equations α hf.2 eqs) p N out := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of (A i))))
  have ne : ((j ''ᵁ ⊤) : Set X).Nonempty := ⟨j y,y,trivial,rfl⟩
  obtain ⟨out,mem,zero,closed,proper,W,G,ord,v,norm,prim,coords,valid⟩ :=
    applySolver j base (identity_over _) ne e α x field _ p P Q full laws N
  letI := ord
  exact ⟨out,mem,empty_return A H T i j π ext α hf.2 x eqs rel base full p N out pair P Q
    ⟨i,by rw [zero];rfl,closed,proper⟩ v norm prim coords valid⟩
end
end Q473Plus.Effect.Payload

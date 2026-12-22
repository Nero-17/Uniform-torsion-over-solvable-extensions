import Q473Plus.Effect.SingletonPatch
import Q473Plus.Effect.GeneralTypeEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K I : Type} [Field K] [NumberField K]
  (π : X ⟶ Spec (CommRingCat.of K))

/-- The two presentations can use identical generators even if the empty
log-canonical bundle is only isomorphic to the chosen canonical bundle. -/
def logInput (L D : X.Modules) (g : X ⟶ projective I)
    {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion j] {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (input : Input) : Prop :=
  Nonempty (tensorLine ((Scheme.Modules.pullback (𝟙 X)).obj L) Q.M ≅ P.M) ∧
  Nonempty (tensorLine ((Scheme.Modules.pullback (𝟙 X)).obj D) Q.M ≅ P.M) ∧
  isLineModule P.M ∧ isLineModule Q.M ∧
  (∀ y : X, ∃ k, spansAt P.M (P.s k) y trivial) ∧
  (∀ y : X, ∃ k, spansAt Q.M (Q.s k) y trivial) ∧
  Represents input.1.1 α ∧ input.2.1 = 1 ∧
  (input.2.2.1 : ℚ) / input.2.2.2 = 1 / 2 ∧
  List.Forall₂ (fun (_ : Unit) (item : EqPatch × Packet) =>
    patchCode π j α x item.1 ∧
    (generatorLaw π j P α x item.2.1.1 ∧ generatorLaw π j Q α x item.2.1.2) ∧
    (generatorLaw π j P α x item.2.2.1.1 ∧ generatorLaw π j Q α x item.2.2.1.2) ∧
    contactLaw π j g e α x item.2.2.2) [()] input.1.2

theorem logInput_of_presented {L D : X.Modules} (iso : L ≅ D) (g : X ⟶ projective I)
    {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion j] {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (field : Coeff) (patch : EqPatch) (p : Packet)
    (h : presentedEmpty π j D g e α x field patch p P Q) :
    logInput π L D g j e α x P Q (request field patch p) := by
  obtain ⟨rep,code,_,present,lp,lq,sp,sq,canonical,err,contact⟩ := h
  refine ⟨?_,present,lp,lq,sp,sq,rep,rfl,?_,List.Forall₂.cons ?_ List.Forall₂.nil⟩
  · obtain ⟨f⟩ := present
    exact ⟨tensorTransport ((Scheme.Modules.pullback (𝟙 X)).mapIso iso) Q.M ≪≫ f⟩
  · norm_num [request]
  · exact ⟨code,canonical,err,contact⟩

/-- Specialization of the external solver to an empty divisor, identity
modification, one patch, degree one and epsilon one half. L is fixed by
the external log-canonical construction. -/
def prescribedLog (L D : X.Modules) (g : X ⟶ projective I) (solver : Input × ℤ →. Cut) : Prop :=
  IsProper π → Smooth π → IsIntegral X →
  IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) →
  (∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ crossing (idealStalk ((⊤ : X.IdealSheafData).comap p) y)) →
  isLineModule D → bigLine π D →
  ∀ {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
      [IsOpenImmersion j], j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      IsIso ((𝟙 X) ∣_ (j ''ᵁ ⊤)) → ((j ''ᵁ ⊤) : Set X).Nonempty →
    ∀ {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
      {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
      (input : Input),
      (∀ p ∈ [(1 : MvPolynomial (Fin m) K)], ∃ d, p.IsHomogeneous d) →
      (∀ (F : Type) [Field F] (r : K →+* F) (a : X) (v : Fin m → F),
        (a ∈ (⊤ : X.IdealSheafData).support ↔
          ∀ p ∈ [(1 : MvPolynomial (Fin m) K)], p.eval₂ r v = 0)) →
      Algebra.adjoin K (Set.range x) = ⊤ →
      logInput π L D g j e α x P Q input → 0 < topologicalKrullDim X →
      ∀ N : ℤ, ∃ out ∈ solver (input,N), singletonSolved π j α x P Q N out m

theorem prescribedEmpty_of_log {L D : X.Modules} (iso : L ≅ D)
    (g : X ⟶ projective I) (solver : Input × ℤ →. Cut)
    (correct : prescribedLog π L D g solver) (n : ℕ) :
    prescribedEmpty (n := n) π D g solver := by
  intro proper smooth integral closed nc line big positive _ _
  apply onEmptyPatch_of_singleton
  intro R _ _ j _ base isoOver ne m k u w e α x field patch p z z' P Q full h
  have contact := empty_cuts (X := X) m K
  exact correct proper smooth integral closed nc line big j base isoOver ne e α x P Q _
    contact.1 contact.2 full (logInput_of_presented π iso g j e α x P Q field patch p h) positive
end
end Q473Plus.Effect.Payload


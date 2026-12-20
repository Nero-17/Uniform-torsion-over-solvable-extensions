import HilbertLocal
import Q473Plus.Effect.CheckOrbit

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {n : ℕ}

theorem checked_hilbert_orbit (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (q : Y ⟶ Spec (.of K)) (f : ∀ i, U.X i ⟶ Y)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n)) (D : PresentationCode R n)
    (ok : Query.checkOrbit solve one valid orbit D = true)
    (encode : markedPoints p L → Fin D.1 → L)
    (inj : Function.Injective encode)
    (image : ∀ x : Fin D.1 → L, D.2.2.1.holds c x → ∃ y, encode y = x)
    (data : hilbertChartPoints U p L → Fin n → L)
    (rel : ∀ a, Joint.relation D.2.2.2 c (data a) (encode (chartImage U p a)))
    (classify : {x : Fin n → L // Query.holds c valid x} → markedPoints q L)
    (framed : Function.Surjective classify)
    (comparison : ∀ a b : {x : Fin n → L // Query.holds c valid x},
      Query.holds c orbit (Sum.elim a.val b.val) ↔ classify a = classify b)
    (evaluation : ∀ (a : hilbertChartPoints U p L) h, a.2.val ≫ f a.1 = (classify ⟨data a,h⟩).val) :
    Nonempty (HilbertOrbitData U p q f L) := by
  have check := (Query.orbitSentence_spec c one valid orbit D (Empty.elim : Empty → L)).mp
    ((correct _).mp ok)
  let presented := fun a => (⟨data a,check.source _ _ (rel a)⟩ :
    {x : Fin n → L // Query.holds c valid x})
  refine ⟨{
    Presentation := {x : Fin n → L // Query.holds c valid x}
    classify := classify
    framed := framed
    equivalent := fun a b => Query.holds c orbit (Sum.elim a.val b.val)
    comparison := comparison
    data := presented
    evaluation := fun a => evaluation a _
    overlap := ?_
    test := ?_
  }⟩
  · intro a b eq
    have h := rel a
    rw [eq] at h
    exact check.fiber _ _ _ h (rel b)
  · intro a
    obtain ⟨z,hz⟩ := check.full a.val a.property
    obtain ⟨x,hx⟩ := image z (check.target _ _ hz)
    subst z
    obtain ⟨i,y,hy⟩ := hilbert_lift_field_point U x.val
    have base : y ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [← Category.assoc,hy,x.property]
    let b : hilbertChartPoints U p L := ⟨i,y,base⟩
    have eb : chartImage U p b = x := Subtype.ext hy
    have hb := rel b
    rw [eb] at hb
    refine ⟨x,⟨b,eb,check.fiber _ _ _ hb hz⟩,?_⟩
    rintro t ⟨d,rfl,eq⟩
    exact inj (check.single _ _ _ (check.transport _ _ _ (rel d) eq) hz)

end Q473Plus.Effect.Payload

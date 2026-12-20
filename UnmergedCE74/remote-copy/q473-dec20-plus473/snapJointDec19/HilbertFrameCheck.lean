import HilbertOrbitCheck

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K L R : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {n : ℕ}

theorem hilbert_frame_check (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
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
    {W : Type} [AddCommGroup W] [Module L W]
    {V : markedPoints q L → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]
    (embed : ∀ y, (V y ≃ₗ[L] W) → Fin n → L)
    (frames : ∀ y, Nonempty (V y ≃ₗ[L] W))
    (change : ∀ y a (b : W ≃ₗ[L] W),
      Query.holds c orbit (Sum.elim (embed y a) (embed y (a.trans b))))
    (reflect : ∀ y a z, Query.holds c orbit (Sum.elim (embed y a) z) →
      ∃ b : W ≃ₗ[L] W, embed y (a.trans b) = z)
    (forget : ∀ y z a b, embed y a = embed z b → y = z)
    (complete : ∀ z : Fin n → L, Query.holds c valid z ↔ ∃ y a, embed y a = z)
    (evaluation : ∀ a : hilbertChartPoints U p L,
      ∃ (y : markedPoints q L) (b : V y ≃ₗ[L] W), embed y b = data a ∧ a.2.val ≫ f a.1 = y.val) :
    Nonempty (HilbertOrbitData U p q f L) := by
  classical
  let P := {x : Fin n → L // Query.holds c valid x}
  have ex : ∀ z : P, ∃ y a, embed y a = z.val := fun z => (complete _).mp z.property
  choose classify basis rep using ex
  refine checked_hilbert_orbit U p q f c one solve correct valid orbit D ok encode inj image
    data rel classify ?_ ?_ ?_
  · intro y
    obtain ⟨a⟩ := frames y
    let z : P := ⟨embed y a,(complete _).mpr ⟨y,a,rfl⟩⟩
    exact ⟨z,forget _ _ _ _ (rep z)⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨u,hu⟩ := reflect (classify a) (basis a) b.val (by rw [rep]; exact h)
      exact forget _ _ _ _ (hu.trans (rep b).symm)
    · intro eq
      have aux : ∀ y (s t : V y ≃ₗ[L] W),
          Query.holds c orbit (Sum.elim (embed y s) (embed y t)) := by
        intro y s t
        have hh := change y s (s.symm.trans t)
        have he : s.trans (s.symm.trans t) = t := by ext x; simp
        rwa [he] at hh
      obtain ⟨t,ht⟩ : ∃ t : V (classify a) ≃ₗ[L] W, embed (classify a) t = b.val := by
        rw [eq]
        exact ⟨basis b,rep b⟩
      have hh := aux _ (basis a) t
      rwa [rep,ht] at hh
  · intro a h
    obtain ⟨y,b,hb,hy⟩ := evaluation a
    let z : P := ⟨data a,h⟩
    have he : classify z = y := forget _ _ _ _ ((rep z).trans hb.symm)
    exact hy.trans (congrArg Subtype.val he.symm)

end Q473Plus.Effect.Payload

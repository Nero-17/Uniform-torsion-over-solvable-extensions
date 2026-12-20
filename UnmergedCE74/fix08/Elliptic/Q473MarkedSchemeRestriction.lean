import Q473MarkedCartierLocal

open CategoryTheory AlgebraicGeometry Set

namespace Q473Plus.Volume

variable {X Y : Scheme} {I : Type*} [Finite I]

theorem marked_scheme_restriction (g : X ⟶ Y)
    (e : ∀ y : Y, Y.presheaf.stalk y)
    (C : I → Set X) (m : Set I)
    (closed : ∀ i, IsClosed (C i))
    (cover : ∀ x : X, ¬ IsUnit (g.stalkMap x (e (g x))) → ∃ i, x ∈ C i)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (reg : ∀ x : X, Function.Injective
      (fun a : X.presheaf.stalk x => g.stalkMap x (e (g x)) * a)) :
    ∃ U V : X.Opens, U ⊔ V = ⊤ ∧
      (∀ x : X, ¬ IsUnit (g.stalkMap x (e (g x))) →
        (x ∈ U ↔ ∃ i : m, x ∈ C i.val)) ∧
      (∀ x : X, x ∈ U → x ∈ V → IsUnit (g.stalkMap x (e (g x)))) ∧
      ∃ b : ∀ x : X, Ideal (X.presheaf.stalk x),
        (∀ x : X, x ∈ U → ∀ n : ℕ,
          b x ^ n = (Ideal.span ({e (g x)} : Set (Y.presheaf.stalk (g x))) ^ n).map
            (g.stalkMap x).hom) ∧
        (∀ x : X, x ∈ V → b x = ⊤) ∧
        (∀ x : X, ∃ a : X.presheaf.stalk x, b x = Ideal.span {a} ∧
          Function.Injective (fun z => a * z)) := by
  classical
  let D : Set X := {x | ¬ IsUnit (g.stalkMap x (e (g x)))}
  obtain ⟨U, V, hu, hv, huv, hm, hd, _⟩ :=
    marked_cartier_opens D C m closed cover sep
  have unit (x : X) (h : x ∈ U) (k : x ∈ V) : IsUnit (g.stalkMap x (e (g x))) :=
    Classical.byContradiction fun hn => Set.disjoint_left.mp hd ⟨h, k⟩ hn
  let b (x : X) : Ideal (X.presheaf.stalk x) :=
    if x ∈ U then Ideal.span {g.stalkMap x (e (g x))} else ⊤
  refine ⟨⟨U, hu⟩, ⟨V, hv⟩, ?_, ?_, unit, b, ?_, ?_, ?_⟩
  · exact SetLike.ext' huv
  · intro x hx
    change x ∈ U ↔ _
    have h := Set.ext_iff.mp hm (⟨x, hx⟩ : D)
    simpa only [mem_preimage, markedPullbackPart, mem_iUnion] using h
  · intro x hx n
    change x ∈ U at hx
    rw [show b x = Ideal.span {g.stalkMap x (e (g x))} from if_pos hx,
      Ideal.map_pow, Ideal.map_span, Set.image_singleton] <;> rfl
  · intro x hx
    change x ∈ V at hx
    by_cases h : x ∈ U
    · exact (if_pos h : b x = Ideal.span {g.stalkMap x (e (g x))}).trans
        (Ideal.span_singleton_eq_top.mpr (unit x h hx))
    · exact if_neg h
  · intro x
    by_cases h : x ∈ U
    · exact ⟨_, if_pos h, reg x⟩
    · refine ⟨1, ?_, ?_⟩
      · exact (if_neg h : b x = ⊤).trans (Ideal.span_singleton_eq_top.mpr isUnit_one).symm
      · intro a c h'
        simpa only [one_mul] using h'

end Q473Plus.Volume


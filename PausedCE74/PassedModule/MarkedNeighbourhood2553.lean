import MarkedIdealPullback2553

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Volume.MarkedIdeal
universe u
variable {X Y D E B : Scheme.{u}}

theorem marked_neighbourhood (d : D ⟶ X) [IsClosedImmersion d]
    (a : B ⟶ D) [IsOpenImmersion a] [IsClosedImmersion a] :
    ∃ U : X.Opens, d ⁻¹ᵁ U = a.opensRange := by
  have hc : IsClosed (d '' (Set.range a)ᶜ) :=
    d.isClosedEmbedding.isClosedMap _ (a.opensRange.isOpen.isClosed_compl)
  refine ⟨⟨_, hc.isOpen_compl⟩, ?_⟩
  ext z
  change d z ∉ d '' (Set.range a)ᶜ ↔ z ∈ Set.range a

  constructor
  · intro h
    by_contra hn
    exact h ⟨z, hn, rfl⟩
  · rintro hz ⟨w,hw,e⟩
    exact hw ((d.isClosedEmbedding.injective e).symm ▸ hz)

theorem marked_neighbourhood_kernel (i : E ⟶ Y) [IsClosedImmersion i]
    (g : X ⟶ Y) (d : D ⟶ X) [IsClosedImmersion d] (q : D ⟶ E)
    (hd : IsPullback d q g i)
    (a : B ⟶ D) [IsOpenImmersion a] [IsClosedImmersion a] :
    ∃ U : X.Opens, d ⁻¹ᵁ U = a.opensRange ∧
      (marked (a ≫ d)).comap U.ι = (i.ker.comap g).comap U.ι := by
  obtain ⟨U, hu⟩ := marked_neighbourhood d a
  have hh : Set.range (a ≫ d) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : a x ∈ d ⁻¹ᵁ U := by
      rw [hu]
      exact ⟨x, rfl⟩
    exact ⟨⟨d (a x), hx⟩, rfl⟩
  let j := IsOpenImmersion.lift U.ι (a ≫ d) hh
  have hj : j ≫ U.ι = a ≫ d := IsOpenImmersion.lift_fac _ _ _
  have ha : IsPullback j a U.ι d := by
    apply IsOpenImmersion.isPullback j a U.ι d hj.symm
    simpa using hu
  have hb : IsPullback j (𝟙 B) U.ι (a ≫ d) := by
    apply IsOpenImmersion.isPullback j (𝟙 B) U.ι (a ≫ d) (by simp [hj])
    ext x
    constructor
    · intro _
      exact ⟨x, rfl⟩
    · intro _
      exact hh ⟨x, rfl⟩
  exact ⟨U, hu, marked_restriction i g (a ≫ d) U.ι j (𝟙 B) (a ≫ q) hb
    (ha.paste_vert hd)⟩

theorem marked_neighbourhood_all_powers (i : E ⟶ Y) [IsClosedImmersion i]
    (g : X ⟶ Y) (d : D ⟶ X) [IsClosedImmersion d] (q : D ⟶ E)
    (hd : IsPullback d q g i)
    (a : B ⟶ D) [IsOpenImmersion a] [IsClosedImmersion a] :
    ∃ U : X.Opens, d ⁻¹ᵁ U = a.opensRange ∧
      ∀ n : ℕ, ((marked (a ≫ d)).comap U.ι) ^ n = ((i.ker.comap g).comap U.ι) ^ n ∧
        ∀ V : U.toScheme.affineOpens,
          (((marked (a ≫ d)).comap U.ι) ^ n).ideal V =
            (((i.ker.comap g).comap U.ι) ^ n).ideal V := by
  obtain ⟨U,hU,h⟩ := marked_neighbourhood_kernel i g d q hd a
  refine ⟨U,hU,fun n => ?_⟩
  rw [h]
  exact ⟨rfl, fun _ => rfl⟩

end Q473Plus.Volume.MarkedIdeal



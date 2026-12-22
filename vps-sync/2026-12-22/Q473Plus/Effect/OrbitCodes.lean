import Q473Plus.Effect.ModuliCount
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {R k : Type} [Encodable R] [Field k] [CharZero k] [IsAlgClosed k] {p m d : ℕ}

theorem orbit_codes {T : Type} {Γ : Type*} [Finite Γ]
    (count : Count) (c : R → k) (one : R) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode R p → Bool) (witness : ∃ c, check c = true)
    (e : ℕ) (he : e ≤ d)
    (ρ : Γ → Fin (2*m) → Fin (2*m) → ZMod (level m)) (hρ : Function.Injective ρ)
    (degree : Module.finrank ℚ K ≤ e * Nat.card Γ)
    (valid : (Fin p → k) → Prop) (orbit : (Fin p → k) → (Fin p → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (present : T → Fin p → k) (hp : ∀ y, valid (present y))
    (fixed : ∀ y (σ : k ≃ₐ[K] k), orbit (σ ∘ present y) (present y))
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin p → Ω) → Prop) (o : (Fin p → Ω) → (Fin p → Ω) → Prop)
        (B : PresentationCode R p),
        (∀ A, check A = true → acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ t y, Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W) :
    ∃ code : T → Fin (presentationBound one check witness m d),
      ∀ x y, code x = code y ↔ orbit (present x) (present y) := by
  classical
  let A := findPresentation one check witness
  have ok := (qe A.val).mp A.property
  unfold acceptable at ok
  choose f hf using fun x => ok.full _ (hp x)
  have sep : ∀ x y, f x = f y ↔ orbit (present x) (present y) :=
    fun x y => ok.separates _ _ _ _ (hf x) (hf y)
  choose r hr using fun x : Set.range f => x.property
  have inj (x y : Set.range f) (h : orbit (present (r x)) (present (r y))) : x = y := by
    apply Subtype.ext
    exact (hr x).symm.trans (((sep _ _).mpr h).trans (hr y))
  obtain ⟨fin,bound⟩ := count_moduli count c one hone K hc check witness e he ρ hρ
    degree valid orbit qe (present ∘ r) (fun x => hp _) inj (fun x => fixed _) geometry
  letI := Fintype.ofFinite (Set.range f)
  rw [Nat.card_eq_fintype_card] at bound
  let g := (Fintype.equivFin (Set.range f)).toEmbedding.trans (Fin.castLEEmb bound)
  refine ⟨fun x => g ⟨f x,x,rfl⟩,fun x y => ?_⟩
  rw [g.injective.eq_iff,← sep]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
end Q473Plus.Effect.Atlas

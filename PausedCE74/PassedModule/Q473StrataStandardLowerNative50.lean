import Q473StrataStandardExponentNative50
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem standardLowerNative50 {σ ι : Type*} [Fintype σ]
    (m : ι → σ →₀ ℕ) (S : Finset σ)
    (hs : ∀ i, ¬ (m i).support ⊆ S) (d : ℕ) :
    (d + 1) ^ S.card ≤ Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} := by
  classical
  let E := {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e}
  let extend (a : ↥S → Fin (d + 1)) : σ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun x => if h : x ∈ S then (a ⟨x,h⟩).val else 0)
  have ev (a : ↥S → Fin (d + 1)) (x : σ) :
      extend a x = if h : x ∈ S then (a ⟨x,h⟩).val else 0 := by simp [extend]
  let f : (↥S → Fin (d + 1)) → E := fun a => ⟨extend a,by
    constructor
    · intro x
      rw [ev]
      split
      · exact Nat.le_of_lt_succ (a _).isLt
      · exact Nat.zero_le _
    · apply (standardOnNative33 m S).mpr hs
      intro x hx
      by_contra hn
      exact Finsupp.mem_support_iff.mp hx (by rw [ev,dif_neg hn])⟩
  have inj : Function.Injective f := by
    intro a b h
    funext x
    apply Fin.ext
    have he : extend a x.val = extend b x.val := congrArg (fun z : E => z.val x.val) h
    simpa only [ev,dif_pos x.property] using he
  let g : E → σ → Fin (d + 1) := fun e x => ⟨e.val x,Nat.lt_succ_of_le (e.property.1 x)⟩
  have ig : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro x
    exact congrArg Fin.val (congrFun h x)
  letI : Finite E := Finite.of_injective g ig
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at le
  exact le

theorem growthIffNative50 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (m : ι → σ →₀ ℕ) (r : ℕ) :
    (∀ S : Finset σ, (∀ i, ¬ (m i).support ⊆ S) → S.card ≤ r) ↔
    ∃ C : ℕ, ∀ d : ℕ, Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} ≤ C * (d + 1)^r := by
  refine ⟨standardGrowthNative46 m r,?_⟩
  rintro ⟨C,upper⟩ S hs
  exact growthExponentNative50 (C := C) (fun n => (standardLowerNative50 m S hs n).trans (upper n))

#print axioms growthIffNative50
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

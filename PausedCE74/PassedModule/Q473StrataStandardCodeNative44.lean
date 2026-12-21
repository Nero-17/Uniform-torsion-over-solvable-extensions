import Q473StrataStandardRankNative33
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped Classical

def exponentCodeNative44 {σ : Type*} (S : Finset σ) (t : σ → ℕ) (d : ℕ)
    (a : {a : σ →₀ ℕ // (∀ i, a i ≤ d) ∧ (∀ i ∉ S, a i < t i)}) :
    (↥S → Fin (d + 1)) × ((i : {x : σ // x ∉ S}) → Fin (t i.val)) :=
  (fun i => ⟨a.val i,Nat.lt_succ_of_le (a.property.1 i)⟩,
   fun i => ⟨a.val i,a.property.2 i i.property⟩)

theorem exponentCodeInjectiveNative44 {σ : Type*} (S : Finset σ) (t : σ → ℕ) (d : ℕ) :
    Function.Injective (exponentCodeNative44 S t d) := by
  intro a b h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ S
  · exact congrArg Fin.val (congrFun (congrArg Prod.fst h) ⟨i,hi⟩)
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) ⟨i,hi⟩)

theorem standardCodeNative44 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (m : ι → σ →₀ ℕ) (d : ℕ) :
    Nonempty ({e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ (∀ i, ¬ m i ≤ e)} ↪
      (Σ S : {S : Finset σ // ∀ i, ¬ (m i).support ⊆ S},
        (↥S.val → Fin (d + 1)) × ((x : {x : σ // x ∉ S.val}) →
          Fin (Finset.univ.sup (fun i => m i x.val))))) := by
  classical
  let E := {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ (∀ i, ¬ m i ≤ e)}
  let t := fun x : σ => Finset.univ.sup (fun i => m i x)
  have aux (e : E) : ∃ S : {S : Finset σ // ∀ i, ¬ (m i).support ⊆ S},
      ∀ x ∉ S.val, e.val x < t x := by
    obtain ⟨S,good,small⟩ := largeSupportNative33 m e.val e.property.2
    exact ⟨⟨S,good⟩,small⟩
  choose S h using aux
  refine ⟨⟨fun e => ⟨S e,exponentCodeNative44 (S e).val t d ⟨e.val,e.property.1,h e⟩⟩,?_⟩⟩
  intro a b he
  have recov : ∀ (A B : {S : Finset σ // ∀ i, ¬ (m i).support ⊆ S})
      (u : {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ (∀ x ∉ A.val, e x < t x)})
      (v : {e : σ →₀ ℕ // (∀ x, e x ≤ d) ∧ (∀ x ∉ B.val, e x < t x)}),
      (⟨A,exponentCodeNative44 A.val t d u⟩ :
        Σ T : {S : Finset σ // ∀ i, ¬ (m i).support ⊆ S},
          (↥T.val → Fin (d + 1)) × ((x : {x : σ // x ∉ T.val}) → Fin (t x.val))) =
      ⟨B,exponentCodeNative44 B.val t d v⟩ → u.val = v.val := by
    intro A B u v eq
    obtain rfl : A = B := congrArg Sigma.fst eq
    exact congrArg Subtype.val (exponentCodeInjectiveNative44 A.val t d
      (eq_of_heq (Sigma.mk.inj eq).2))
  exact Subtype.ext (recov (S a) (S b) ⟨a.val,a.property.1,h a⟩ ⟨b.val,b.property.1,h b⟩ he)

#print axioms standardCodeNative44
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

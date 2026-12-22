import Q473Plus.Effect.CandidateSections
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] {l : ℕ}

omit [Fintype J] [Encodable J] in
theorem tuple_coordinate_iff (A : J → Subalgebra K S) (h t : J → Sˣ)
    (d : ℤ × ℤ) (x : S × (∀ j, A j)) :
    x ∈ tupleSpace A h t d ↔ ∀ j, x.1 * chartFactor h t d j = (x.2 j : S) := by
  constructor
  · rintro ⟨y,rfl⟩ j
    rfl
  · intro hx
    have hm : x.1 ∈ chartSpace A h t d := by
      intro j
      rw [hx]
      exact (x.2 j).property
    refine ⟨⟨x.1,hm⟩,Prod.ext rfl ?_⟩
    exact funext fun j => Subtype.ext (hx j)

section
variable [DecidableEq S] (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (e b c : ℕ)
    (s : S × (∀ j, A j)) (W : J → S × (∀ j, A j))
    (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)

def sectionGate (inv : ∀ j, A j) : Bool :=
  decide (0 < e ∧ (∀ j, s.1 * chartFactor h t (-1,e) j = (s.2 j : S)) ∧ s ≠ 0 ∧
    (∀ j i, (W j).1 * chartFactor h t (b,-1) i = ((W j).2 i : S)) ∧
    (∀ j, (W j).2 j * inv j = 1) ∧
    ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((W j).1 * (H q).1 ^ c)^e))

omit [Encodable J] in
theorem sectionGate_iff :
    (∃ inv, sectionGate A h t H e b c s W U inv = true) ↔
    0 < e ∧ s ∈ tupleSpace A h t (-1,e) ∧ s ≠ 0 ∧
    (∀ j, W j ∈ tupleSpace A h t (b,-1)) ∧ (∀ j, IsUnit ((W j).2 j)) ∧
    ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
      s.1 * ((H i).1 * ((W j).1 * (H q).1 ^ c)^e) := by
  simp only [sectionGate, decide_eq_true_eq, tuple_coordinate_iff]
  constructor
  · rintro ⟨inv,he,hs,sn,hw,hi,eq⟩
    exact ⟨he,hs,sn,hw,fun j => IsUnit.of_mul_eq_one _ (hi j),eq⟩
  · rintro ⟨he,hs,sn,hw,hi,eq⟩
    choose v hv using hi
    refine ⟨fun j => ↑((v j)⁻¹),he,hs,sn,hw,?_,eq⟩
    intro j
    rw [← hv j, Units.mul_inv]
end

set_option maxHeartbeats 1500000 in
theorem sectionGate_exists [DecidableEq K] [DecidableEq S] [Encodable K]
    (A : J → Subalgebra K S)
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    ∃ (e b c : ℕ) (s : S × (∀ j, A j)) (W : J → S × (∀ j, A j))
      (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)
      (inv : ∀ j, A j), sectionGate A h t H e b c s W U inv = true := by
  obtain ⟨e,b,c,s,W,U,hU⟩ := candidateSections A gens generates h t j₀ H mem pivot
    f δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart big
  exact ⟨e,b,c,s,W,U,(sectionGate_iff A h t H e b c s W U).mpr hU⟩
end Q473Plus.Effect

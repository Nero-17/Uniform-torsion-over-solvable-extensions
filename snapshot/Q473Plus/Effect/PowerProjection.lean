import Q473Plus.Effect.Fibre
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable (W : ℕ → Scheme.{0}) (p : ∀ i, W (i+1) ⟶ W i) [∀ i, Smooth (p i)]

theorem projection_opens (n : ℕ) (U : Set ↥(W n)) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ V : ∀ i, Set ↥(W i), V n = U ∧ (∀ i ≤ n, IsOpen (V i) ∧ (V i).Nonempty) ∧
      ∀ i < n, V i = p i '' V (i+1) := by
  induction n with
  | zero =>
    refine ⟨fun i => if h : i = 0 then h.symm ▸ U else Set.univ, by simp, ?_, by simp⟩
    intro i hi
    by_cases h : i = 0
    · subst i; simpa using And.intro op ne
    · omega
  | succ n ih =>
    obtain ⟨V,hV,hopen,he⟩ := ih (p n '' U) ((p n).isOpenMap _ op) (ne.image _)
    let T : ∀ i, Set ↥(W i) := Function.update V (n+1) U
    have top : T (n+1) = U := Function.update_self _ _ _
    have low (i : ℕ) (hi : i ≤ n) : T i = V i := Function.update_of_ne (by omega) _ _
    refine ⟨T,top,?_,?_⟩
    · intro i hi
      by_cases h : i = n+1
      · subst i; rw [top]; exact ⟨op,ne⟩
      · rw [show T i = V i from Function.update_of_ne h _ _]
        exact hopen i (by omega)
    intro i hi
    rw [low i (by omega)]
    by_cases h : i = n
    · subst i; rw [top,hV]
    rw [low (i+1) (by omega),he i (by omega)]

theorem projected_count (n : ℕ) (U : Set ↥(W n)) (op : IsOpen U) (ne : U.Nonempty)
    : ∃ V : ∀ i, Set ↥(W i), V n = U ∧ (∀ i ≤ n, IsOpen (V i) ∧ (V i).Nonempty) ∧
      (∀ i < n, V i = p i '' V (i+1)) ∧
      ∀ {α : Type} (sample : Finset α) (t : ∀ xs : List α, ↥(W xs.length))
      (exceptional : ∀ xs : List α, ∀ h : xs.length = n, (∀ x ∈ xs, x ∈ sample) →
      (h ▸ t xs : ↥(W n)) ∉ U),
      ∀ (b : ℕ) (M : ℕ → ℕ),
      (t [] ∉ V 0 → sample.card ≤ b) →
      (∀ xs : List α, xs.length < n → t xs ∈ p xs.length '' V (xs.length+1) →
        {x : α | x ∈ sample ∧ t (x :: xs) ∉ V (xs.length+1)}.encard ≤ (M xs.length : ℕ)) →
      sample.card ≤ projectionBound b M n := by
  classical
  obtain ⟨V,top,hn,he⟩ := projection_opens W p n U op ne
  refine ⟨V,top,hn,he,?_⟩
  intro α sample t exceptional b M base fibre
  apply fibrePower_count sample (fun xs => t xs ∈ V xs.length) b n M
  · exact base
  · intro xs h hx
    rw [he xs.length h] at hx
    have hh := fibre xs h hx
    let A := {x : α | x ∈ sample ∧ t (x :: xs) ∉ V (xs.length+1)}
    have fin : A.Finite := Set.finite_of_encard_le_coe hh
    refine ⟨fin.toFinset,?_,fun x hx hz => fin.mem_toFinset.mpr ⟨hx,hz⟩⟩
    rw [fin.encard_eq_coe_toFinset_card] at hh
    exact_mod_cast hh
  · intro xs h mem hit
    apply exceptional xs h mem
    rw [← top]
    exact (show ∀ i, ∀ h : xs.length = i, (h ▸ t xs : ↥(W i)) ∈ V i from by
      intro i hi; subst i; exact hit) n h
end Q473Plus.Effect.Payload

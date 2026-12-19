import Q473Plus.Effect.PowerProjection
import Q473Plus.Effect.Family
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {Child : Type*} {W : ℕ → Scheme.{0}} (p : ∀ i, W (i+1) ⟶ W i)
theorem projected_strata (n : ℕ) (V : ∀ i, Set ↥(W i))
    (proj : ∀ i < n, V i = p i '' V (i+1))
    (occurs : Child → ℕ → Prop) (b : Child) (f : ℕ → Child)
    (s : Finset ℕ) (t : ∀ xs : List ℕ, ↥(W xs.length))
    (exceptional : ∀ xs : List ℕ, ∀ h : xs.length = n, (∀ x ∈ xs, x ∈ s) →
      (h ▸ t xs : ↥(W n)) ∉ V n)
    (base : t [] ∉ V 0 → occurs b s.card)
    (fibre : ∀ xs : List ℕ, xs.length < n → (∀ x ∈ xs, x ∈ s) → t xs ∈ p xs.length '' V (xs.length+1) →
      ∀ a : Finset ℕ, a ⊆ s → (∀ x ∈ a, t (x :: xs) ∉ V (xs.length+1)) →
        occurs (f xs.length) a.card) :
    Represents occurs (.power n b f) s.card := by
  classical
  refine Represents.power s (fun xs => (∀ x ∈ xs, x ∈ s) ∧ t xs ∈ V xs.length) (fun h => base (fun he => h ⟨by simp,he⟩)) ?_ ?_
  · rintro xs h ⟨hm,hx⟩
    rw [proj xs.length h] at hx
    let a := s.filter (fun x => t (x :: xs) ∉ V (xs.length+1))
    exact ⟨a,fibre xs h hm hx a (Finset.filter_subset _ _) (fun _ ha => (Finset.mem_filter.mp ha).2),
      fun x hs hz => Finset.mem_filter.mpr ⟨hs,fun hh => hz ⟨fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ hs) (hm y),hh⟩⟩⟩
  intro xs h mem hit
  apply exceptional xs h mem
  exact (show ∀ i, ∀ h : xs.length = i, (h ▸ t xs : ↥(W i)) ∈ V i from by
      intro i hi; subst i; exact hit.2) n h
end Q473Plus.Effect.Payload

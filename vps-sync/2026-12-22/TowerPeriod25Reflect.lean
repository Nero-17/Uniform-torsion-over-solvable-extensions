import Mathlib

namespace Q473Plus.Cad

variable {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)]

/-- A closed subgroup contains every element whose images belong to its images
at all levels. Compactness gives a finite obstruction if membership fails. -/
theorem periodReflectLE (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (fibers : ∀ n a, IsClosed {y : Δ | q n y = a})
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    {H K : Subgroup Δ} (hK : IsClosed (K : Set Δ))
    (he : ∀ n, H.map (q n) ≤ K.map (q n)) : H ≤ K := by
  classical
  intro x hx
  by_contra h
  let U := fun n : ℕ => {y : Δ | q n y = q n x}ᶜ
  have ho : ∀ n, IsOpen (U n) := fun n => (fibers n (q n x)).isOpen_compl
  have hc : (K : Set Δ) ⊆ ⋃ n, U n := by
    intro y hy
    by_contra hmiss
    have eq : y = x := sep y x (fun n => by
      by_contra hn
      exact hmiss (Set.mem_iUnion.mpr ⟨n, hn⟩))
    exact h (eq ▸ (show y ∈ K from hy))
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover U ho hc
  have hm : q (s.sup id) x ∈ K.map (q (s.sup id)) :=
    he (s.sup id) (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, htop⟩ := Subgroup.mem_map.mp hm
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hns, hne⟩ := Set.mem_iUnion.mp hn
  have lower : ∀ m : ℕ, n ≤ m → q m y = q m x → q n y = q n x := by
    intro m hnm
    induction hnm with
    | refl => exact fun e => e
    | @step m _ ih =>
      intro e
      apply ih
      exact (compat m y).symm.trans ((congrArg (π m) e).trans (compat m x))
  exact hne (lower (s.sup id) (Finset.le_sup (f := id) hns) htop)

theorem periodReflect (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (fibers : ∀ n a, IsClosed {y : Δ | q n y = a})
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    {H K : Subgroup Δ} (hH : IsClosed (H : Set Δ)) (hK : IsClosed (K : Set Δ))
    (he : ∀ n, H.map (q n) = K.map (q n)) : H = K := by
  exact le_antisymm
    (periodReflectLE π q compat fibers sep hK (fun n => (he n).le))
    (periodReflectLE π q compat fibers sep hH (fun n => (he n).ge))

theorem periodReflectContinuous [∀ n, Finite (G n)] [∀ n, TopologicalSpace (G n)]
    [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (H K : Subgroup Δ) (hH : IsClosed (H : Set Δ)) (hK : IsClosed (K : Set Δ))
    (he : ∀ n, H.map (q n) = K.map (q n)) : H = K := by
  apply periodReflect π q compat _ sep hH hK he
  intro n a
  exact (isClosed_singleton (x := a)).preimage (cont n)

end Q473Plus.Cad

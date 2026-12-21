import FactorMinor67

namespace Q473Plus.Lie.Nearby

variable {R B : Type} [CommRing R] [IsDomain R] {d : ℕ}
    {m D : B → ℕ} (e : (Σ l, Fin (m l) × Fin (D l)) ≃ Fin d)
    (Z : Matrix (Fin d) (Fin d) R)

theorem rowBlockMinor68 (l : B) (k : Fin (m l))
    (off : ∀ q, l ≠ q → ∀ h u v, Z (e ⟨l,k,u⟩) (e ⟨q,h,v⟩) = 0)
    (cross : ∀ h : Fin (m l), k ≠ h → ∀ u v, Z (e ⟨l,k,u⟩) (e ⟨l,h,v⟩) = 0)
    (same : ∀ h : Fin (m l), ∀ u v,
      Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) = Z (e ⟨l,h,u⟩) (e ⟨l,h,v⟩))
    (copies : 2 ≤ m l)
    (nz : Z.submatrix (fun u : Fin (D l) => e ⟨l,k,u⟩) id ≠ 0) :
    ∃ (h : Fin (m l)) (u v : Fin (D l)), k ≠ h ∧
      e ⟨l,k,u⟩ ≠ e ⟨l,h,u⟩ ∧ e ⟨l,k,v⟩ ≠ e ⟨l,h,v⟩ ∧
      Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) * Z (e ⟨l,h,u⟩) (e ⟨l,h,v⟩) -
      Z (e ⟨l,k,u⟩) (e ⟨l,h,v⟩) * Z (e ⟨l,h,u⟩) (e ⟨l,k,v⟩) ≠ 0 := by
  classical
  have diag : ∃ u v : Fin (D l), Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) ≠ 0 := by
    by_contra! zero
    apply nz
    ext u j
    change Z (e ⟨l,k,u⟩) j = 0
    obtain ⟨⟨q,h,v⟩, rfl⟩ := e.surjective j
    by_cases hq : l = q
    · subst q
      by_cases hk : k = h
      · subst h
        exact zero u v
      · exact cross h hk u v
    · exact off q hq h u v
  obtain ⟨u,v,huv⟩ := diag
  have other : ∃ h : Fin (m l), k ≠ h := by
    by_cases hk : k.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp [hk] at this⟩
    · exact ⟨⟨0, by omega⟩, fun he => hk (congrArg Fin.val he)⟩
  obtain ⟨h,kh⟩ := other
  exact ⟨h,u,v,kh,factorCopyMinor67 Z (e ⟨l,k,u⟩) (e ⟨l,h,u⟩)
    (e ⟨l,k,v⟩) (e ⟨l,h,v⟩) (same h u v).symm (cross h kh u v) huv⟩

end Q473Plus.Lie.Nearby

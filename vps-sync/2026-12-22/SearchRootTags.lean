import SearchProgramRootList
namespace Q473Plus.Effect.SearchProgramRoot
variable {I : Type} [Encodable I] {D : ℕ}

theorem index_label_iff (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D)
    (j : I) (e' : ℕ) (lo' : 1 ≤ e') (hi' : e' ≤ D) :
    label (index i e lo hi) = label (index j e' lo' hi') ↔ i = j ∧ e = e' := by
  constructor
  · intro h
    have hx := label_injective h
    have he : e - 1 = e' - 1 := congrArg (fun x : I × Fin D => x.2.val) hx
    exact ⟨congrArg Prod.fst hx,by omega⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem labels_length (l : List I) (D : ℕ) :
    (labels l D).length = l.length * D := by
  induction l with
  | nil => simp [labels]
  | cons i l ih =>
    change ((List.finRange D).map (fun j => label (i,j)) ++ labels l D).length = _
    simp only [List.length_append,List.length_map,List.length_finRange,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem labels_nodup (l : List I) (D : ℕ) (hl : l.Nodup) :
    (labels l D).Nodup := by
  induction l with
  | nil => simp [labels]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    change ((List.finRange D).map (fun j => label (i,j)) ++ labels l D).Nodup
    refine List.nodup_append.mpr ⟨?_,ih hl,?_⟩
    · apply List.Nodup.map _ (List.nodup_finRange D)
      intro a b hab
      exact congrArg Prod.snd (label_injective hab)
    · intro x hx y hy eq
      subst y
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨k,hk,t,heq⟩ := (mem_labels_iff l).mp hy
      have hki : k = i := congrArg Prod.fst (label_injective heq)
      exact hi (hki ▸ hk)

def normalizeRootLabel (I : Type) [Encodable I] (D n : ℕ) : Option ℕ :=
  (readRoot I D n).map label

theorem normalizeRootLabel_preserves_family {K : Type} [Field K] [CharZero K]
    {T : I → Type} [∀ i, Finite (T i)] (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D n : ℕ) :
    (normalizeRootLabel I D n).bind (rootFamily eqs D) = rootFamily eqs D n := by
  cases hx : readRoot I D n <;> simp [normalizeRootLabel,rootFamily,hx]
end Q473Plus.Effect.SearchProgramRoot

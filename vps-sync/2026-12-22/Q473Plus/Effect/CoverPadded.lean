import Q473Plus.Effect.RankDomain

namespace Q473Plus.Effect
variable {Child : Type*} {occurs other : Child → ℕ → Prop} {p : Strata Child} {k : ℕ}

theorem Represents.weaken (h : Represents occurs p k)
    (lift : ∀ b j, occurs b j → other b j) : Represents other p k := by
  induction h with
  | finite h => exact .finite h
  | recurse h => exact .recurse (lift _ _ h)
  | add _ _ h l r => exact .add l r h
  | cover parts _ h hp => exact .cover parts hp h
  | power s op base fibres top =>
    refine .power s op (fun h => lift _ _ (base h)) ?_ top
    intro xs hx ho
    obtain ⟨bad,hb,sub⟩ := fibres xs hx ho
    exact ⟨bad,lift _ _ hb,sub⟩

theorem Strata.represents_zero (p : Strata Child) (zero : ∀ b, occurs b 0) :
    Represents occurs p 0 := by
  induction p with
  | finite d => exact .finite (Nat.zero_le _)
  | recurse b => exact .recurse (zero b)
  | add _ _ l r => exact .add l r (Nat.zero_le _)
  | cover d _ ih => exact .cover (fun _ => 0) (fun _ => ih) (Nat.zero_le _)
  | power n b f =>
    exact Represents.power ∅ (fun _ => False) (fun _ => zero b)
      (fun _ _ h => h.elim) (fun _ _ _ h => h)

theorem Represents.cover_injected {ι : Type*} [Fintype ι] {d : ℕ}
    (idx : ι ↪ Fin d) (parts : ι → ℕ)
    (pieces : ∀ i, Represents occurs p (parts i)) (total : k ≤ ∑ i, parts i)
    (zero : ∀ b, occurs b 0) : Represents occurs (.cover d p) k := by
  classical
  let padded := Function.extend idx parts (fun _ => 0)
  have same (i : ι) : padded (idx i) = parts i := idx.injective.extend_apply _ _ _
  refine .cover padded ?_ (total.trans ?_)
  · intro j
    by_cases hj : ∃ i, idx i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [same]
      exact pieces i
    · simp only [padded, Function.extend, dite_eq_right hj]
      exact p.represents_zero zero
  · calc
      _ = ∑ j ∈ Finset.univ.image idx, padded j := by
        rw [Finset.sum_image idx.injective.injOn]
        exact Finset.sum_congr rfl fun i _ => (same i).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem Represents.cover_padded {m d : ℕ} (hd : m ≤ d) (parts : Fin m → ℕ)
    (pieces : ∀ i, Represents occurs p (parts i)) (total : k ≤ ∑ i, parts i) :
    Represents (fun b j => j = 0 ∨ occurs b j) (.cover d p) k :=
  Represents.cover_injected (Fin.castLEEmb hd) parts
    (fun i => (pieces i).weaken (fun _ _ h => Or.inr h)) total (fun _ => Or.inl rfl)

namespace Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

theorem count_domain_padded (split : ∀ a, Strata (Smaller (measure P) a))
    (decompose : ∀ (a : Subtype P) k, a.val.family.occurs k →
      Represents (fun b : Smaller (measure P) a => fun j => j = 0 ∨ b.val.val.family.occurs j) (split a) k)
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B} (hb : a.val.family.valid b) :
    Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
      countFamilies (measure P) split a := by
  classical
  have h (s : Finset (a.val.family.points b)) : s.card ≤ countFamilies (measure P) split a := by
    refine countFamilies_correct (measure P) split
      (fun x j => j = 0 ∨ x.val.family.occurs j) ?_ a _ (Or.inr
        (a.val.family.sample hb s Subtype.val Subtype.val_injective))
    intro x j hj
    rcases hj with rfl | occ
    · exact (split x).represents_zero (fun _ => Or.inl rfl)
    · exact decompose x j occ
  have fin : Finite (a.val.family.points b) := by
    by_contra hf
    let : Infinite (a.val.family.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (a.val.family.points b)
      (countFamilies (measure P) split a + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ h s)
  let := Fintype.ofFinite (a.val.family.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using h Finset.univ⟩
end Payload.GeometricFamily.Ranked
end Q473Plus.Effect

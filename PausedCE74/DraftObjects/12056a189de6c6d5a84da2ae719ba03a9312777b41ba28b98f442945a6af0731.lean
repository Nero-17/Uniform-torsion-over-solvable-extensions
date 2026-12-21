import Q473VolumeReturnStep
import Q473VolumeKernelIndex

namespace Q473.Volume

universe u

theorem transverse_all_sheets {L : Type u} [AddCommGroup L]
    (H : AddSubgroup L) (v : L) {e : ℕ} (he : 0 < e)
    (period : ∀ y : L ⧸ H, ∀ n : ℕ,
      (fun z : L ⧸ H => z + QuotientAddGroup.mk v)^[n] y = y ↔ e ∣ n) :
    ∃ (I : Type u) (b : I × Fin e ≃ (L ⧸ H)),
      ∀ k (i : Fin e), b (k, ⟨(i.val + 1) % e, Nat.mod_lt _ he⟩) =
        b (k, i) + QuotientAddGroup.mk v := by
  let f : (L ⧸ H) → (L ⧸ H) := fun z => z + QuotientAddGroup.mk v
  let orbit := fun x : L ⧸ H => Set.range (fun n : ℕ => f^[n] x)
  have same {x y : L ⧸ H} (h : y ∈ orbit x) : orbit y = orbit x := by
    obtain ⟨n, rfl⟩ := h
    have hn : n ≤ e * n := by simpa using Nat.mul_le_mul_right n he
    have back : f^[e * n - n] (f^[n] x) = x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
      exact (period x _).mpr (dvd_mul_right e n)
    apply Set.Subset.antisymm
    · rintro _ ⟨m, rfl⟩
      exact ⟨m + n, Function.iterate_add_apply f m n x⟩
    · rintro _ ⟨m, rfl⟩
      refine ⟨m + (e * n - n), ?_⟩
      change f^[m + (e * n - n)] (f^[n] x) = f^[m] x
      rw [Function.iterate_add_apply, back]
  let I := Set.range orbit
  choose rep hr using (fun k : I => k.property)
  choose b _hb hs using (fun k : I => transverse_coset_cycle H v (rep k) he period)
  let a : I × Fin e → L ⧸ H := fun p => (b p.1 p.2).val
  have key (k : I) (i : Fin e) : orbit (a (k,i)) = k.val :=
    (same (x := rep k) (b k i).property).trans (hr k)
  have ha : Function.Bijective a := by
    constructor
    · rintro ⟨k,i⟩ ⟨l,j⟩ h
      have hkl : k = l := Subtype.ext ((key k i).symm.trans
        ((congrArg orbit h).trans (key l j)))
      subst l
      have hij : i = j := (b k).injective (Subtype.ext h)
      rw [hij]
    · intro x
      let k : I := ⟨orbit x, x, rfl⟩
      have hx : x ∈ orbit (rep k) := by
        rw [hr k]
        exact ⟨0, rfl⟩
      obtain ⟨i, hi⟩ := (b k).surjective ⟨x,hx⟩
      exact ⟨(k,i), congrArg Subtype.val hi⟩
  exact ⟨I, Equiv.ofBijective a ha, hs⟩

end Q473.Volume

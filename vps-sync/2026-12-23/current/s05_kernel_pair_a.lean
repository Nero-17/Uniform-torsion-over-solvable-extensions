import Mathlib

namespace Q473Plus.KernelPairA

variable {V : Type*} [AddCommGroup V]

def lattice (E S : Set V) (T : V ≃+ V) : Set V := T '' E ∩ S

theorem sandwich (E : Set V) (S : AddSubgroup V) (T : V ≃+ V) (p : ℕ)
    (h : ∀ x ∈ E, p • T x ∈ E) (hi : ∀ x ∈ E, p • T.symm x ∈ E) :
    (∀ x ∈ E ∩ (S : Set V), p • x ∈ lattice E S T) ∧
    (∀ x ∈ lattice E S T, p • x ∈ E ∩ (S : Set V)) := by
  constructor
  · intro x hx
    exact ⟨⟨_, hi x hx.1, by simp⟩, S.nsmul_mem hx.2 p⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hs⟩
    exact ⟨h x hx, S.nsmul_mem hs p⟩

-- Number of distinct B-cosets represented by elements of A.
noncomputable def count (A B : Set V) : ℕ :=
  Nat.card {C : Set V // ∃ x ∈ A, C = {y | y - x ∈ B}}

noncomputable def relative (A O : Set V) : ℚ :=
  (count O A : ℚ) / count A O

theorem transport (f : V ≃+ V) {A B A' B' : Set V}
    (ha : ∀ x, f x ∈ A' ↔ x ∈ A) (hb : ∀ x, f x ∈ B' ↔ x ∈ B) :
    count A B = count A' B' := by
  unfold count
  apply Nat.card_congr
  refine ⟨fun C => ⟨f.symm ⁻¹' C.val, ?_⟩, fun D => ⟨f ⁻¹' D.val, ?_⟩, ?_, ?_⟩
  · obtain ⟨x,hx,he⟩ := C.property
    refine ⟨f x, (ha x).2 hx, ?_⟩
    rw [he]
    ext y
    change f.symm y - x ∈ B ↔ y - f x ∈ B'
    rw [← hb, map_sub, f.apply_symm_apply]
  · obtain ⟨y,hy,he⟩ := D.property
    refine ⟨f.symm y, (ha _).1 (by simpa using hy), ?_⟩
    rw [he]
    ext x
    change f x - y ∈ B' ↔ x - f.symm y ∈ B
    rw [← hb, map_sub, f.apply_symm_apply]
  · intro C
    apply Subtype.ext
    change f ⁻¹' (f.symm ⁻¹' C.val) = C.val
    ext x
    simp
  · intro D
    apply Subtype.ext
    change f.symm ⁻¹' (f ⁻¹' D.val) = D.val
    ext x
    simp

theorem removeFactor (E S : Set V) (F U : V ≃+ V)
    (e : ∀ x ∈ E, F x ∈ E) (ei : ∀ x ∈ E, F.symm x ∈ E)
    (s : ∀ x ∈ S, F x ∈ S) (si : ∀ x ∈ S, F.symm x ∈ S) :
    relative (lattice E S (U.trans F)) (E ∩ S) =
      relative (lattice E S U) (E ∩ S) := by
  have hs (x : V) : F x ∈ S ↔ x ∈ S :=
    ⟨fun h => by simpa using si _ h, s x⟩
  have ho (x : V) : F x ∈ E ∩ S ↔ x ∈ E ∩ S :=
    and_congr ⟨fun h => by simpa using ei (F x) h, e x⟩ (hs x)
  have hl (x : V) : F x ∈ lattice E S (U.trans F) ↔ x ∈ lattice E S U := by
    refine and_congr ?_ (hs x)
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,F.injective he⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,rfl⟩
  unfold relative
  rw [transport F ho hl, transport F hl ho]

end Q473Plus.KernelPairA

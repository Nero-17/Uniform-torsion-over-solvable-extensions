import Q473Plus.Effect.CutCoefficient

open Q473Plus.Effect.Degree Q473Plus.Effect.Payload.GeometricFamily

namespace Q473Plus.Effect.SearchProgramRoot

variable {I : Type} [Encodable I] {D : ℕ}

def label (x : I × Fin D) : ℕ := Encodable.encode x

def readRoot (I : Type) [Encodable I] (D n : ℕ) : Option (I × Fin D) :=
  Encodable.decode (α := I × Fin D) n

@[simp] theorem read_label (x : I × Fin D) :
    readRoot I D (label x) = some x :=
  Encodable.encodek x

theorem label_injective : Function.Injective (label (I := I) (D := D)) := by
  intro x y h
  have hr := congrArg (readRoot I D) h
  simpa only [read_label, Option.some.injEq] using hr

theorem degree_range (x : I × Fin D) :
    1 ≤ x.2.val + 1 ∧ x.2.val + 1 ≤ D :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), x.2.isLt⟩

def index (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) : I × Fin D :=
  (i, ⟨e - 1, by omega⟩)

theorem covers (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    ∃ x : I × Fin D, readRoot I D (label x) = some x ∧
      x.1 = i ∧ x.2.val + 1 = e :=
  ⟨index i e lo hi, read_label _, rfl, Nat.sub_add_cancel lo⟩

theorem no_zero_index (x : I × Fin 0) : False := Fin.elim0 x.2

variable {K : Type} [Field K] [CharZero K] {T : I → Type} [∀ i, Finite (T i)]
  (eqs : ∀ i, Set (MvPolynomial (T i) K))

noncomputable def rootFamily (D n : ℕ) : Option (Ranked K) :=
  (readRoot I D n).map fun x => cutRanked (eqs x.1) (x.2.val + 1)

theorem recover (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    rootFamily eqs D (label (index i e lo hi)) = some (cutRanked (eqs i) e) := by
  rw [rootFamily, read_label]
  change some (cutRanked (eqs i) (e - 1 + 1)) = _
  rw [Nat.sub_add_cancel lo]

end Q473Plus.Effect.SearchProgramRoot

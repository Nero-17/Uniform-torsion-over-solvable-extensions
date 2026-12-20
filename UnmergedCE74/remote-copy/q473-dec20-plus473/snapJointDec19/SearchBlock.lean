import SearchQE
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  (one : R) (step : ∀ {J : Type}, Basic R (Option J) → Test R J)

def unionTests {J : Type} : List (Test R J) → Test R J
  | [] => .neg (.zero (.sub (.coeff one) (.coeff one)))
  | a :: l => .disj a (unionTests l)

theorem unionTests_spec (c : R → F) (x : I → Ω) (l : List (Test R I)) :
    (unionTests one l).holds c x ↔ ∃ t ∈ l, t.holds c x := by
  induction l with
  | nil => simp [unionTests, Test.holds, Formula.poly]
  | cons a l ih => simp [unionTests, Test.holds, ih]

def projectOne (a : Test R (Option I)) : Test R I :=
  unionTests one ((a.charts one).map step)

variable (c : R → F) (hone : c one = 1)
  (ok : ∀ {J : Type} (b : Basic R (Option J)) (x : J → Ω),
    (step b).holds c x ↔ ∃ y : Ω, b.holds c (fun i => Option.elim i y x))
include hone ok in
theorem projectOne_spec (a : Test R (Option I)) (x : I → Ω) :
    (projectOne one step a).holds c x ↔ ∃ y : Ω, a.holds c (fun i => Option.elim i y x) := by
  rw [projectOne,unionTests_spec]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    obtain ⟨y,hy⟩ := (ok b x).mp h
    exact ⟨y,(Test.charts_spec c _ a one hone).mp ⟨b,hb,hy⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,hb,v⟩ := (Test.charts_spec c _ a one hone).mpr hy
    exact ⟨step b,List.mem_map.mpr ⟨b,hb,rfl⟩,(ok b x).mpr ⟨y,v⟩⟩

def shiftVar {n : ℕ} : Fin (n+1) ⊕ I → Option (Fin n ⊕ I) :=
  Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun i => some (.inr i))

def projectBlock : (n : ℕ) → Test R (Fin n ⊕ I) → Test R I
  | 0, a => a.relabel (Sum.elim Fin.elim0 id)
  | n+1, a => projectBlock n (projectOne one step (a.relabel shiftVar))

include hone ok in
theorem projectBlock_spec (n : ℕ) (a : Test R (Fin n ⊕ I)) (x : I → Ω) :
    (projectBlock one step n a).holds c x ↔ ∃ y, a.holds c (Sum.elim y x) := by
  induction n with
  | zero =>
    rw [projectBlock, Test.holds_relabel]
    have eq (y : Fin 0 → Ω) : x ∘ Sum.elim Fin.elim0 id = Sum.elim y x := by
      funext j; cases j with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    exact ⟨fun h => ⟨Fin.elim0,eq Fin.elim0 ▸ h⟩,fun ⟨y,h⟩ => (eq y).symm ▸ h⟩
  | succ n ih =>
    rw [projectBlock,ih]
    simp only [projectOne_spec one step c hone ok,Test.holds_relabel]
    have eq (y : Fin n → Ω) (z : Ω) :
        (fun i => Option.elim i z (Sum.elim y x)) ∘ shiftVar =
          Sum.elim (Fin.cons z y : Fin (n+1) → Ω) x := by
      funext j; cases j with
      | inl i => cases i using Fin.cases <;> simp [shiftVar,Option.elim]
      | inr i => rfl
    constructor
    · rintro ⟨y,z,h⟩
      exact ⟨_,(eq y z) ▸ h⟩
    · rintro ⟨y,h⟩
      refine ⟨fun i => y i.succ,y 0,?_⟩
      rw [eq]
      have re : (Fin.cons (y 0) (fun i : Fin n => y i.succ) : Fin (n+1) → Ω) = y := by
        funext i; cases i using Fin.cases <;> simp
      rwa [re]
#print axioms projectBlock_spec
end Q473Plus.Effect.FiniteProof

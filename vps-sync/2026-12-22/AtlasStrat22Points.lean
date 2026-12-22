import CommonAllCells
import SearchProject21Index

namespace Q473Plus.Effect.FiniteProof
open Extend19 Project19

variable {I : Type} (J : I → Type) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {x : WidthKey I D}

theorem wideCellRows (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a) :
    v.1 = a.1 ∧ a.2.1 ⊆ v.2.1 ∧ a.2.2 ⊆ v.2.2 := by
  induction qs generalizing a with
  | nil =>
    have eq : v = a := List.mem_singleton.mp hv
    subst v
    exact ⟨rfl,fun _ h => h,fun _ h => h⟩
  | cons q qs ih =>
    rw [wideCells] at hv
    rcases List.mem_append.mp hv with hl | hr
    · obtain ⟨he,hc,ho⟩ := ih (a.1,q :: a.2.1,a.2.2) hl
      exact ⟨he,fun _ h => hc (List.mem_cons_of_mem _ h),ho⟩
    · obtain ⟨he,hc,ho⟩ := ih (a.1,a.2.1,q :: a.2.2) hr
      exact ⟨he,hc,fun _ h => ho (List.mem_cons_of_mem _ h)⟩

theorem wideCellPoint (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a : wideTables J x)
    (rows : List (EquationCode (baseIndex x ⊕ pointIndex J x)) ×
      List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (hv : (a.1,rows) ∈ wideCells J D (x := x) qs a)
    (base : baseIndex x → F a.1) (point : pointIndex J x → F a.1)
    (h : widePoint J F cs f N (D := D) ⟨x,a.1,rows⟩ base point) :
    widePoint J F cs f N (D := D) ⟨x,a⟩ base point := by
  obtain ⟨_,hc,ho⟩ := wideCellRows J D qs a (a.1,rows) hv
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h.1 _ (List.mem_map.mpr ⟨q,hc hq,rfl⟩)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h.2 _ (List.mem_map.mpr ⟨q,ho hq,rfl⟩)

theorem wideCellPromise (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a)
    (P : ∀ n, (baseIndex x → F n) → (pointIndex J x → F n) → Prop)
    (ha : ∀ b y, widePoint J F cs f N (D := D) ⟨x,a⟩ b y → P a.1 b y) :
    ∀ b y, widePoint J F cs f N (D := D) ⟨x,v⟩ b y → P v.1 b y := by
  obtain ⟨n,rows⟩ := v
  have hn : n = a.1 := (wideCellRows J D qs a (n,rows) hv).1
  subst n
  exact fun b y h => ha b y (wideCellPoint J D F cs f N qs a rows hv b y h)

#print axioms wideCellRows
#print axioms wideCellPoint
#print axioms wideCellPromise
end Q473Plus.Effect.FiniteProof

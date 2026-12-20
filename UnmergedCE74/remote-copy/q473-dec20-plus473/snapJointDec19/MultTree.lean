import B1192
import MultResidue
import MultBinary

namespace Q473Plus.Effect.Payload.HilbertSingle

variable {R : Type} [CommRing R]

def branchTests (test : List Bool → R) (l : List Bool) (b : Bool) : Set R :=
  {x | ∃ u v : List Bool, l = u ++ b :: v ∧ x = test u}

theorem branchTests_step (test : List Bool → R) (l : List Bool) (b c : Bool) :
    branchTests test l b ⊆ branchTests test (l ++ [c]) b := by
  rintro x ⟨u,v,rfl,rfl⟩
  exact ⟨u,v ++ [c], by simp, rfl⟩

def followsTests {K : Type} [Field K] (f : R →+* K)
    (test : List Bool → R) (l : List Bool) : Prop :=
  (∀ x ∈ branchTests test l true, f x = 0) ∧
  (∀ x ∈ branchTests test l false, f x ≠ 0)

theorem symbolic_tests_bound (test : List Bool → R) (running : List Bool → Prop)
    (down : ∀ l b, running (l ++ [b]) → running l)
    (halts : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : R →+* K) (a : ℕ → Bool),
      ∃ n : ℕ, let l := List.ofFn (fun i : Fin n => a i.val)
               ¬ (running l ∧ followsTests f test l)) :
    ∃ n : ℕ, ∀ l, running l →
      (∃ (K : Type) (_ : Field K) (f : R →+* K), followsTests f test l) → l.length ≤ n := by
  let P := fun l => running l ∧
    ∃ (K : Type) (_ : Field K) (f : R →+* K), followsTests f test l
  have hp : ∀ l b, P (l ++ [b]) → P l := by
    rintro l b ⟨h,K,k,f,hz,hn⟩
    exact ⟨down l b h,K,k,f,fun x hx => hz x (branchTests_step test l true b hx),
      fun x hx => hn x (branchTests_step test l false b hx)⟩
  suffices hn : ∀ a : ℕ → Bool, ∃ n, ¬ P (List.ofFn (fun i : Fin n => a i.val)) by
    obtain ⟨n,h⟩ := binary_bound P hp hn
    exact ⟨n,fun l hr hf => h l ⟨hr,hf⟩⟩
  intro a
  by_contra! ha
  let path := fun n : ℕ => List.ofFn (fun i : Fin n => a i.val)
  have step (b : Bool) : Monotone (fun n => branchTests test (path n) b) := by
    apply monotone_nat_of_le_succ
    intro n
    change branchTests test (path n) b ⊆ branchTests test (path (n+1)) b
    unfold path
    rw [List.ofFn_succ', List.concat_eq_append]
    exact branchTests_step test _ _ _
  let I := fun n => Ideal.span (branchTests test (path n) true)
  let S := fun n => Submonoid.closure (branchTests test (path n) false)
  have hi : Monotone I := fun _ _ h => Ideal.span_mono (step true h)
  have hs : Monotone S := fun _ _ h => Submonoid.closure_mono (step false h)
  have disj : Disjoint ((⨆ n, I n : Ideal R) : Set R) ((⨆ n, S n : Submonoid R) : Set R) := by
    apply branch_disjoint I S hi hs
    intro n
    obtain ⟨K,k,f,hz,hn⟩ := (ha n).2
    have iz : I n ≤ RingHom.ker f := Ideal.span_le.mpr (fun x hx => hz x hx)
    let nz : Submonoid R :=
      { carrier := {x | f x ≠ 0}
        one_mem' := by simp
        mul_mem' := by
          intro x y hx hy
          change f (x * y) ≠ 0
          rw [map_mul]
          exact mul_ne_zero hx hy }
    have sn : S n ≤ nz := Submonoid.closure_le.mpr (fun x hx => hn x hx)
    exact ⟨K,k,f,fun _ hx => iz hx,fun _ hx => sn hx⟩
  obtain ⟨K,k,ka,f,hz,hn⟩ := realize_disjoint _ _ disj
  obtain ⟨n,h⟩ := halts K f a
  apply h
  exact ⟨(ha n).1,fun x hx => hz x (le_iSup I n (Ideal.subset_span hx)),
    fun x hx => hn x (le_iSup S n (Submonoid.subset_closure hx))⟩

#print axioms symbolic_tests_bound
end Q473Plus.Effect.Payload.HilbertSingle

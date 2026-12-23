import Mathlib
namespace Q473.CE74.ValidErasure1064
structure Rules (A : Type) where
  Prep : A → Type
  children : ∀ a, Prep a → List A
  Cert : A → Type
  combine : ∀ a (p : Prep a),
    ((i : Fin (children a p).length) → Cert ((children a p).get i)) → Cert a

/-- The index records the root, the exact certificate and the node count.
A preparation is internal to one node, so only recursive children enter the sum. -/
inductive Valid {A : Type} (R : Rules A) : (a : A) → R.Cert a → ℕ → Prop
  | node (a : A) (p : R.Prep a)
      (c : (i : Fin (R.children a p).length) → R.Cert ((R.children a p).get i))
      (n : Fin (R.children a p).length → ℕ)
      (sub : ∀ i, Valid R ((R.children a p).get i) (c i) (n i)) :
      Valid R a (R.combine a p c) ((∑ i, n i) + 1)
abbrev Bits := List Bool

inductive Tree where
  | node (rule : Fin 5) (family payload : Bits) (children : List Tree)

def rootFamily : Tree → Bits
  | .node _ f _ _ => f

def forestCount : List Tree → ℕ
  | [] => 0
  | .node _ _ _ cs :: ts => (forestCount cs + 1) + forestCount ts
termination_by xs => sizeOf xs
decreasing_by all_goals simp <;> omega

def nodeCount : Tree → ℕ
  | .node _ _ _ cs => forestCount cs + 1

lemma forestCount_sum (ts : List Tree) :
    forestCount ts = (ts.map nodeCount).sum := by
  induction ts with
  | nil => simp [forestCount]
  | cons t ts ih =>
    cases t with
    | node r f d cs =>
      rw [forestCount, ih, List.map_cons, List.sum_cons, nodeCount]

variable {A : Type}

inductive Realizes (R : Rules A) (family : A → Bits)
    (tag : ∀ a, R.Prep a → Fin 5) (payload : ∀ a, R.Prep a → Bits) :
    (a : A) → R.Cert a → ℕ → Tree → Prop
  | node (a : A) (p : R.Prep a)
      (c : (i : Fin (R.children a p).length) → R.Cert ((R.children a p).get i))
      (n : Fin (R.children a p).length → ℕ)
      (ts : Fin (R.children a p).length → Tree)
      (sub : ∀ i, Realizes R family tag payload ((R.children a p).get i) (c i) (n i) (ts i)) :
      Realizes R family tag payload a (R.combine a p c) ((∑ i, n i) + 1)
        (.node (tag a p) (family a) (payload a p) (List.ofFn ts))

variable {R : Rules A} {family : A → Bits}
  {tag : ∀ a, R.Prep a → Fin 5} {payload : ∀ a, R.Prep a → Bits}
  {a : A} {c : R.Cert a} {n : ℕ} {t : Tree}

theorem Realizes.valid (h : Realizes R family tag payload a c n t) : Valid R a c n := by
  induction h with
  | node a p c n ts sub ih => exact Valid.node a p c n ih

theorem Realizes.root (h : Realizes R family tag payload a c n t) :
    rootFamily t = family a := by cases h; rfl

theorem Realizes.count (h : Realizes R family tag payload a c n t) :
    nodeCount t = n := by
  induction h with
  | node a p c n ts sub ih =>
    rw [nodeCount, forestCount_sum, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, ih]

theorem Realizes.ordered (h : Realizes R family tag payload a c n t) :
    ∃ (p : R.Prep a) (cs : List Tree),
      t = .node (tag a p) (family a) (payload a p) cs ∧
      cs.map rootFamily = (R.children a p).map family := by
  cases h with
  | node a p c n ts sub =>
    refine ⟨p, List.ofFn ts, rfl, ?_⟩
    rw [List.map_ofFn]
    have e : rootFamily ∘ ts = fun i => family ((R.children a p).get i) :=
      funext fun i => (sub i).root
    rw [e, List.ofFn_comp', List.ofFn_get]

theorem erase (family : A → Bits) (tag : ∀ b, R.Prep b → Fin 5)
    (payload : ∀ b, R.Prep b → Bits) (h : Valid R a c n) :
    ∃ t, Realizes R family tag payload a c n t ∧ rootFamily t = family a ∧ nodeCount t = n := by
  classical
  induction h with
  | node a p c n sub ih =>
    choose ts hts using ih
    have hr := Realizes.node (R := R) (family := family) (tag := tag) (payload := payload)
      a p c n ts (fun i => (hts i).1)
    exact ⟨_, hr, hr.root, hr.count⟩

end Q473.CE74.ValidErasure1064

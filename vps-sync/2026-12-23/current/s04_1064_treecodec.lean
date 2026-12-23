import Mathlib

namespace Q473.CE74.TreeCodec1064

abbrev Bits := List Bool

inductive Tree where
  | node (rule : Fin 5) (family payload : Bits) (children : List Tree)

def rootFamily : Tree → Bits
  | .node _ f _ _ => f

def word : Bits → Bits
  | [] => [false]
  | b :: bs => true :: b :: word bs

def readWord : Bits → Bits × Bits
  | true :: b :: bs =>
    let r := readWord bs
    (b :: r.1, r.2)
  | false :: bs => ([], bs)
  | _ => ([], [])

theorem read_word (w tail : Bits) : readWord (word w ++ tail) = (w, tail) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [word, List.cons_append, readWord, ih]

def ruleOf (bs : Bits) : Fin 5 :=
  if h : bs.length < 5 then ⟨bs.length, h⟩ else 0

theorem rule_code (r : Fin 5) : ruleOf (List.replicate r.val true) = r := by
  apply Fin.ext
  simp [ruleOf, r.isLt]

def pack : List Tree → Bits
  | [] => [false]
  | .node r f d cs :: ts =>
    true :: (word (List.replicate r.val true) ++
      (word f ++ (word d ++ (pack cs ++ pack ts))))
termination_by xs => sizeOf xs
decreasing_by all_goals simp <;> omega

def parse : ℕ → Bits → List Tree × Bits
  | 0, bs => ([], bs)
  | _ + 1, [] => ([], [])
  | _ + 1, false :: bs => ([], bs)
  | n + 1, true :: bs =>
    let tag := readWord bs
    let fam := readWord tag.2
    let dat := readWord fam.2
    let children := parse n dat.2
    let siblings := parse n children.2
    (.node (ruleOf tag.1) fam.1 dat.1 children.1 :: siblings.1, siblings.2)

theorem parse_pack (n : ℕ) (xs : List Tree) (tail : Bits)
    (enough : (pack xs).length ≤ n) : parse n (pack xs ++ tail) = (xs, tail) := by
  induction n generalizing xs tail with
  | zero =>
    cases xs with
    | nil => simp [pack] at enough
    | cons t ts => cases t; simp [pack] at enough
  | succ n ih =>
    cases xs with
    | nil => simp [pack, parse]
    | cons t ts =>
      cases t with
      | node r f d cs =>
        rw [pack] at enough ⊢
        simp only [List.length_cons, List.length_append] at enough
        have hc : (pack cs).length ≤ n := by omega
        have ht : (pack ts).length ≤ n := by omega
        simp only [List.cons_append, List.append_assoc, parse, read_word, rule_code,
          ih cs (pack ts ++ tail) hc, ih ts tail ht]

def encode (t : Tree) : Bits := pack [t]

def candidate (bs : Bits) : Option Tree := (parse bs.length bs).1.head?

def decode (bs : Bits) : Option Tree :=
  match candidate bs with
  | none => none
  | some t => if encode t = bs then some t else none

theorem decode_encode (t : Tree) : decode (encode t) = some t := by
  have h := parse_pack (pack [t]).length [t] [] le_rfl
  rw [List.append_nil] at h
  have c : candidate (encode t) = some t := by
    unfold candidate encode
    rw [h]
    rfl
  simp [decode, c]

theorem encode_decode {bs : Bits} {t : Tree} (h : decode bs = some t) :
    encode t = bs := by
  unfold decode at h
  cases c : candidate bs with
  | none => simp [c] at h
  | some u =>
    by_cases e : encode u = bs
    · have eq : u = t := by simpa [c, e] using h
      exact eq ▸ e
    · simp [c, e] at h

theorem reject (bs : Bits) : decode bs = none ↔ ¬ ∃ t, encode t = bs := by
  constructor
  · rintro h ⟨t, rfl⟩
    rw [decode_encode] at h
    contradiction
  · intro h
    cases e : decode bs with
    | none => rfl
    | some t => exact (h ⟨t, encode_decode e⟩).elim

def rootTest (family : Bits) (t : Tree) : Bool := decide (rootFamily t = family)

theorem rootTest_spec (family : Bits) (t : Tree) :
    rootTest family t = true ↔ rootFamily t = family := by simp [rootTest]

def accepts (family bs : Bits) : Bool :=
  match decode bs with
  | none => false
  | some t => rootTest family t

theorem accepts_spec (family bs : Bits) :
    accepts family bs = true ↔ ∃ t, encode t = bs ∧ rootFamily t = family := by
  constructor
  · intro h
    cases e : decode bs with
    | none => simp [accepts, e] at h
    | some t => exact ⟨t, encode_decode e, (rootTest_spec _ _).mp (by simpa [accepts, e] using h)⟩
  · rintro ⟨t, rfl, h⟩
    simp [accepts, decode_encode, rootTest_spec, h]

theorem bit_witness (t : Tree) :
    ∃ bs : Bits, bs.length = (encode t).length ∧ decode bs = some t ∧
      accepts (rootFamily t) bs = true :=
  ⟨encode t, rfl, decode_encode t, (accepts_spec _ _).mpr ⟨t, rfl, rfl⟩⟩

end Q473.CE74.TreeCodec1064

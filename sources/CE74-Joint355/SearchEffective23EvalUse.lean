import SearchEffective23EvalCode
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Atlas
variable {d : ℕ}

def instr (k : ℕ) : Instr := (k, ((0,0),0), 0)
def postfixRows : Formula Code (Fin d) → List Instr
  | .coeff r => [(0,r,0)]
  | .var i => [(1,((0,0),0),i.val)]
  | .sub p q => postfixRows p ++ postfixRows q ++ [instr 2]
  | .add p q => postfixRows p ++ postfixRows q ++ [instr 3]
  | .mul p q => postfixRows p ++ postfixRows q ++ [instr 4]

def interpreted : Formula Code (Fin d) → Formula ℚ (Fin d)
  | .coeff r => .coeff (value r)
  | .var i => .var i
  | .sub p q => .sub (interpreted p) (interpreted q)
  | .add p q => .add (interpreted p) (interpreted q)
  | .mul p q => .mul (interpreted p) (interpreted q)

def unpack (c : Context) (r : Row) : Fin c.1 → ℚ := fun i => value (readRow r i.val)
def decodedTable (c : Context) (i j k : Fin c.1) := value (entry c i.val j.val k.val)
def semantic (c : Context) (p : Formula Code (Fin d)) :=
  scalarEval (unpack c c.2.1) (decodedTable c)
    (fun i : Fin d => unpack c (c.2.2.2.getD i.val [])) (interpreted p)

theorem unpack_map (c : Context) (f : ℕ → Code) (i : Fin c.1) :
    unpack c ((List.range c.1).map f) i = value (f i.val) := by
  simp [unpack, readRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem,
    i.isLt]

def joinRow (c : Context) (k : ℕ) (x y : Row) : Row :=
  (List.range c.1).map (binaryRow (c,[y,x],instr k))

theorem join_sub (c : Context) (x y : Row) :
    unpack c (joinRow c 2 x y) = unpack c x - unpack c y := by
  funext i
  rw [joinRow, unpack_map, Pi.sub_apply]
  change value (sub (readRow x i.val) (readRow y i.val)) = _
  exact value_sub _ _

theorem join_add (c : Context) (x y : Row) :
    unpack c (joinRow c 3 x y) = unpack c x + unpack c y := by
  funext i
  rw [joinRow, unpack_map, Pi.add_apply]
  change value (add (readRow x i.val) (readRow y i.val)) = _
  exact value_add _ _

theorem join_mul (c : Context) (x y : Row) :
    unpack c (joinRow c 4 x y) =
      multiplyCoordinates (decodedTable c) (unpack c x) (unpack c y) := by
  funext i
  rw [joinRow, unpack_map]
  exact weighted_decode (readRow x) (readRow y) (entry c) c.1 i

set_option maxHeartbeats 1200000
theorem postfix_correct (c : Context) (p : Formula Code (Fin d)) :
    ∃ r, unpack c r = semantic c p ∧
      ∀ s, (postfixRows p).foldl (advance c) s = r :: s := by
  induction p with
  | coeff a =>
    refine ⟨(List.range c.1).map (fun k => mul a (readRow c.2.1 k)), ?_, fun _ => rfl⟩
    funext i
    rw [unpack_map, value_mul]
    rfl
  | var i => exact ⟨c.2.2.2.getD i.val [], rfl, fun _ => rfl⟩
  | sub p q hp hq =>
    obtain ⟨x,hx,px⟩ := hp
    obtain ⟨y,hy,py⟩ := hq
    refine ⟨joinRow c 2 x y, by rw [join_sub, hx, hy]; rfl, ?_⟩
    intro s
    rw [postfixRows, List.foldl_append, List.foldl_append, px, py]
    rfl
  | add p q hp hq =>
    obtain ⟨x,hx,px⟩ := hp
    obtain ⟨y,hy,py⟩ := hq
    refine ⟨joinRow c 3 x y, by rw [join_add, hx, hy]; rfl, ?_⟩
    intro s
    rw [postfixRows, List.foldl_append, List.foldl_append, px, py]
    rfl
  | mul p q hp hq =>
    obtain ⟨x,hx,px⟩ := hp
    obtain ⟨y,hy,py⟩ := hq
    refine ⟨joinRow c 4 x y, by rw [join_mul, hx, hy]; rfl, ?_⟩
    intro s
    rw [postfixRows, List.foldl_append, List.foldl_append, px, py]
    rfl

theorem executeRows_correct (c : Context) (p : Formula Code (Fin d)) :
    ∃ r, executeRows c (postfixRows p) = [r] ∧ unpack c r = semantic c p := by
  obtain ⟨r,h,applyStack⟩ := postfix_correct c p
  exact ⟨r,applyStack [],h⟩

#print axioms executeRows_correct
end Q473Plus.Effect.FiniteProof.RationalCode

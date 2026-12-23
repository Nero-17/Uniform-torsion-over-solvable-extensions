import Mathlib
namespace Q473.Block1930
variable {X G : Type*} [AddCommGroup X] [Group G] {r : ℕ}

def singleMap (j : Fin r) : X →+ (Fin r → X) where
  toFun x i := if i = j then x else 0
  map_zero' := by ext i; by_cases h : i = j <;> simp [h]
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h]

variable (F : (Fin r → X) →+ (Fin r → X))

def block (i j : Fin r) : X →+ X where
  toFun x := F (singleMap j x) i
  map_zero' := by simp
  map_add' x y := by simp

theorem equivariant [DistribMulAction G X]
    (hF : ∀ (g : G) x, F (g • x) = g • F x) (i j : Fin r) (g : G) (x : X) :
    block F i j (g • x) = g • block F i j x := by
  have h : singleMap j (g • x) = g • singleMap j x := by
    ext k
    change (if k = j then g • x else 0) = g • (if k = j then x else 0)
    by_cases e : k = j <;> simp [e]
  change F (singleMap j (g • x)) i = g • F (singleMap j x) i
  rw [h, hF]
  rfl

theorem recover (x : Fin r → X) (i : Fin r) :
    F x i = ∑ j, block F i j (x j) := by
  have hx : (∑ j, singleMap j (x j)) = x := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · change (if k = k then x k else 0) = x k
      simp
    · intro j _ hj
      change (if k = j then x j else 0) = 0
      simp [Ne.symm hj]
    · simp
  calc
    F x i = F (∑ j, singleMap j (x j)) i := congrArg (fun y => F y i) hx.symm
    _ = _ := by rw [map_sum, Finset.sum_apply]; rfl

def torsion (X : Type*) [AddCommGroup X] (l : ℕ) : AddSubgroup X where
  carrier := {x | l • x = 0}
  zero_mem' := smul_zero l
  add_mem' := by
    intro a b ha hb
    change l • a = 0 at ha
    change l • b = 0 at hb
    change l • (a+b) = 0
    rw [smul_add, ha, hb, zero_add]
  neg_mem' := by
    intro a ha
    change l • a = 0 at ha
    change l • (-a) = 0
    rw [smul_neg, ha, neg_zero]

variable (l : ℕ)

def restrictedBlock (i j : Fin r) : torsion X l →+ torsion X l where
  toFun x := ⟨block F i j x.val, by
    change l • block F i j x.val = 0
    rw [← map_nsmul, show l • x.val = 0 from x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (block F i j))
  map_add' x y := Subtype.ext (map_add (block F i j) x.val y.val)

theorem recover_torsion (x : Fin r → torsion X l) (i : Fin r) :
    F (fun j => (x j).val) i ∈ torsion X l ∧
    F (fun j => (x j).val) i = (∑ j, restrictedBlock F l i j (x j)).val := by
  have h : F (fun j => (x j).val) i =
      (torsion X l).subtype (∑ j, restrictedBlock F l i j (x j)) := by
    rw [map_sum]
    exact recover F (fun j => (x j).val) i
  exact ⟨h.symm ▸ (show (torsion X l).subtype (∑ j, restrictedBlock F l i j (x j)) ∈
    torsion X l from (∑ j, restrictedBlock F l i j (x j)).property), h⟩

end Q473.Block1930

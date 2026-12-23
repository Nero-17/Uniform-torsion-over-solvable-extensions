import SearchPost

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]

theorem post_origin_1021 (verify : α → Instruction α → ℕ → Bool)
    (t : List ℕ) (x : α) (b : ℕ) (h : (x,b) ∈ post (parseCode verify) t []) :
    ∃ (pre : List ℕ) (j : ℕ) (tail : List ℕ) (u : Instruction α) (cert : ℕ),
      pre ++ (j :: tail) = t ∧
      Encodable.decode (α := α × Instruction α × ℕ) j = some (x,u,cert) ∧
      verify x u cert = true ∧
      let s := post (parseCode verify) pre []
      (∀ y ∈ (plans u).flatMap support, (y,value y s) ∈ s) ∧
      b = maximum (fun y => value y s) (plans u) := by
  induction t using List.reverseRecOn with
  | nil => simp [post] at h
  | append_singleton t j ih =>
    rw [post_append, post, post] at h
    let s := post (parseCode verify) t []
    have step : (x,b) ∈ s ∨
        ∃ (u : Instruction α) (cert : ℕ),
          Encodable.decode (α := α × Instruction α × ℕ) j = some (x,u,cert) ∧
          verify x u cert = true ∧
          (∀ y ∈ (plans u).flatMap support, (y,value y s) ∈ s) ∧
          b = maximum (fun y => value y s) (plans u) := by
      change (x,b) ∈ postStep (parseCode verify) j s at h
      unfold postStep at h
      cases hp : parseCode verify j with
      | none => rw [hp] at h; exact Or.inl h
      | some pair =>
        obtain ⟨a,ps⟩ := pair
        rw [hp] at h
        change (x,b) ∈ (if ∀ y ∈ ps.flatMap support, y ∈ s.map Prod.fst then
          (a,maximum (fun y => value y s) ps) :: s else s) at h
        split at h
        · rename_i ready
          rcases List.mem_cons.mp h with he | old
          · obtain ⟨ha,hb⟩ := Prod.mk.inj he
            subst a
            unfold parseCode at hp
            obtain ⟨⟨z,u,c⟩,hd,ok⟩ := Option.bind_eq_some_iff.mp hp
            change (if verify z u c then some (z,plans u) else none) = some (x,ps) at ok
            split at ok
            · rename_i yes
              obtain ⟨hz,hps⟩ := Prod.mk.inj (Option.some.inj ok)
              subst z
              subst ps
              exact Or.inr ⟨u,c,hd,yes,fun y hy => value_mem y s (ready y hy),hb⟩
            · contradiction
          · exact Or.inl old
        · exact Or.inl h
    rcases step with old | ⟨u,c,hd,yes,ready,hb⟩
    · obtain ⟨pre,k,tail,u,c,eq,hd,yes,hrest⟩ := ih old
      refine ⟨pre,k,tail ++ [j],u,c,?_,hd,yes,hrest⟩
      rw [← eq, List.append_assoc, List.cons_append]
    · exact ⟨t,j,[],u,c,rfl,hd,yes,ready,hb⟩

end Q473Plus.Effect.FiniteProof

import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

private theorem use_lastReset_ge (sl sl' : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse sl a n = .ok sl') : sl.lastReset ≤ sl'.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hc : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hc, ↓reduceIte] at h
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      dsimp only
      omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      exact Nat.le_refl _

private theorem use_remaining_eq (sl sl' : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse sl a n = .ok sl')
    (hs : sl'.lastReset = sl.lastReset) :
    sl'.remainingAmount + a = sl.remainingAmount := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hc : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hc, ↓reduceIte] at h
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      dsimp only at hs
      have hcd := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcd
      obtain ⟨hp, _, hlt⟩ := hcd
      have hpos : 0 < (n - sl.lastReset) / sl.periodSeconds := Nat.div_pos (Nat.le_of_lt hlt) hp
      have hmul : 0 < ((n - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds := Nat.mul_pos hpos hp
      omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases h
      dsimp only at hs ⊢
      omega

theorem spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have main : ∀ (l : List (Nat × Nat)) (a b : SpendingLimit),
      l.foldlM (fun s u => spendingLimitUse s u.1 u.2) a = .ok b →
      (a.lastReset ≤ b.lastReset ∧
        (b.lastReset = a.lastReset →
          (l.map Prod.fst).sum + b.remainingAmount = a.remainingAmount)) := by
    intro l
    induction l with
    | nil =>
      intro a b hb
      simp only [List.foldlM_nil] at hb
      cases hb
      exact ⟨Nat.le_refl _, by intro _; simp⟩
    | cons u us ih =>
      intro a b hb
      rw [List.foldlM_cons] at hb
      cases hstep : spendingLimitUse a u.1 u.2 with
      | error e =>
        rw [hstep] at hb
        have hbad : (Except.error e : Except MultisigError SpendingLimit) = Except.ok b := hb
        cases hbad
      | ok a' =>
        rw [hstep] at hb
        simp only [Bind.bind, Except.bind] at hb
        have ⟨h1, h2⟩ := ih a' b hb
        have hge := use_lastReset_ge a a' u.1 u.2 hstep
        refine ⟨Nat.le_trans hge h1, ?_⟩
        intro hsame'
        have heq : a'.lastReset = a.lastReset := by omega
        have hstep2 := h2 (hsame'.trans heq.symm)
        have hrem := use_remaining_eq a a' u.1 u.2 hstep heq
        simp only [List.map_cons, List.sum_cons]
        omega
  have ⟨_, h2⟩ := main uses sl sl' h
  have := h2 hsame
  omega

import Target

private def transpose {n k : ℕ} (A : Fin n × Fin k → Bool) (p : Fin k × Fin n) : Bool :=
  A p.swap

private theorem transpose_eqNbrs {n k : ℕ} (A : Fin n × Fin k → Bool)
    (p : Fin k × Fin n) : eqNbrs (transpose A) p = eqNbrs A p.swap := by
  unfold eqNbrs
  apply Finset.card_nbij' Prod.swap Prod.swap
  · intro q h
    change _ ∈ Finset.filter _ Finset.univ at h ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    simpa [transpose, gridAdj, or_comm] using h
  · intro q h
    change _ ∈ Finset.filter _ Finset.univ at h ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    simpa [transpose, gridAdj, or_comm] using h
  · intro q _
    rfl
  · intro q _
    rfl

private theorem arrCount_transpose (n k : ℕ) : arrCount n k = arrCount k n := by
  unfold arrCount
  apply Finset.card_nbij' transpose transpose
  · intro A h
    change _ ∈ Finset.filter _ Finset.univ at h ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun p hp hq => h.1 p.swap hq hp, fun p => by rw [transpose_eqNbrs]; exact h.2 p.swap⟩
  · intro A h
    change _ ∈ Finset.filter _ Finset.univ at h ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun p hp hq => h.1 p.swap hq hp, fun p => by rw [transpose_eqNbrs]; exact h.2 p.swap⟩
  · intro A _
    rfl
  · intro A _
    rfl

private def NoTriple {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ i : ℕ, ∀ h : i + 2 < n,
    ¬ (w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ ∧
       w ⟨i + 2, h⟩ = w ⟨i + 1, by omega⟩)

private def StartsWith {n : ℕ} (b : Bool) (w : Fin n → Bool) : Prop :=
  ∀ i : Fin n, i.val = 0 → w i = b

private def Words (n : ℕ) (b : Bool) :=
  { w : Fin n → Bool // StartsWith b w ∧ NoTriple w }

private theorem startsWith_succ {n : ℕ} {b : Bool} {w : Fin (n + 1) → Bool} :
    StartsWith b w ↔ w 0 = b := by
  constructor
  · intro h
    exact h 0 rfl
  · intro h i hi
    rw [show i = 0 from Fin.ext hi]
    exact h

private theorem cons_val {n : ℕ} (b : Bool) (w : Fin n → Bool) (i : ℕ)
    (h : i + 1 < n + 1) :
    (@Fin.cons n (fun _ => Bool) b w) ⟨i + 1, h⟩ = w ⟨i, by omega⟩ :=
  @Fin.cons_succ n (fun _ => Bool) b w ⟨i, by omega⟩

private theorem cons_val_zero {n : ℕ} (b : Bool) (w : Fin n → Bool)
    (h : 0 < n + 1) : (@Fin.cons n (fun _ => Bool) b w) ⟨0, h⟩ = b :=
  Fin.cons_zero _ _

private theorem noTriple_cons {n : ℕ} {b : Bool} {w : Fin n → Bool} :
    NoTriple (Fin.cons b w) ↔
      NoTriple w ∧ (∀ h : 1 < n, ¬ (b = w ⟨0, by omega⟩ ∧ w ⟨1, h⟩ = w ⟨0, by omega⟩)) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hi => ?_⟩
    · simpa only [cons_val, Nat.add_right_comm i 1 2] using h (i + 1) (by omega)
    · simpa only [Nat.zero_add, cons_val_zero, cons_val] using h 0 (by omega)
  · rintro ⟨h, hb⟩ i hi
    cases i with
    | zero =>
      simpa only [Nat.zero_add, cons_val_zero, cons_val] using hb (by omega)
    | succ i =>
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm i 1 2, cons_val] using h i (by omega)

private theorem startsWith_tail {n : ℕ} {b : Bool} {w : Fin (n + 1) → Bool}
    (h : w 0 = b) : Fin.cons b (Fin.tail w) = w := by
  rw [← h, Fin.cons_self_tail]

private theorem widthOne_adj {n : ℕ} (p q : Fin n × Fin 1) :
    gridAdj p q = true ↔ p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val := by
  simp [gridAdj]

private theorem column_eq {n : ℕ} (p : Fin n × Fin 1) : p = (p.1, 0) :=
  Prod.ext rfl (Subsingleton.elim _ _)

private theorem widthOne_noTriple {n : ℕ} (A : Fin n × Fin 1 → Bool) :
    (∀ p, eqNbrs A p ≠ 2) ↔ NoTriple (fun i => A (i, 0)) := by
  constructor
  · intro good i hi equal
    let p : Fin n × Fin 1 := (⟨i + 1, by omega⟩, 0)
    let l : Fin n × Fin 1 := (⟨i, by omega⟩, 0)
    let r : Fin n × Fin 1 := (⟨i + 2, hi⟩, 0)
    apply good p
    unfold eqNbrs
    apply Finset.card_eq_two.mpr
    refine ⟨l, r, ?_, ?_⟩
    · intro h
      have := congrArg (fun q : Fin n × Fin 1 => q.1.val) h
      change i = i + 2 at this
      omega
    · ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, widthOne_adj]
      change ((i + 1 + 1 = q.1.val ∨ q.1.val + 1 = i + 1) ∧ A q = A p) ↔
        q = l ∨ q = r
      constructor
      · rintro ⟨hq | hq, _⟩
        · right
          exact Prod.ext (Fin.ext (by change q.1.val = i + 2; omega)) (Subsingleton.elim _ _)
        · left
          exact Prod.ext (Fin.ext (by change q.1.val = i; omega)) (Subsingleton.elim _ _)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr rfl, equal.1⟩
        · exact ⟨Or.inl rfl, equal.2⟩
  · intro good p hp
    obtain ⟨q, r, hqr, hset⟩ := Finset.card_eq_two.mp hp
    have memq := (Finset.ext_iff.mp hset q).mpr (by simp)
    have memr := (Finset.ext_iff.mp hset r).mpr (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, widthOne_adj] at memq memr
    have different : q.1.val ≠ r.1.val := fun h =>
      hqr (Prod.ext (Fin.ext h) (Subsingleton.elim _ _))
    suffices contradict : ∀ l r : Fin n × Fin 1,
        l.1.val + 1 = p.1.val → p.1.val + 1 = r.1.val →
        A l = A p → A r = A p → False by
      rcases memq.1 with hq | hq <;> rcases memr.1 with hr | hr
      · exact different (by omega)
      · exact contradict r q hr hq memr.2 memq.2
      · exact contradict q r hq hr memq.2 memr.2
      · exact different (by omega)
    intro l r hl hr hel her
    have hi : l.1.val + 2 < n := by have := r.1.isLt; omega
    apply good l.1.val hi
    have hleft : (⟨l.1.val, by omega⟩, (0 : Fin 1)) = l := (column_eq l).symm
    have hmid : (⟨l.1.val + 1, by omega⟩, (0 : Fin 1)) = p :=
      Prod.ext (Fin.ext hl) (Subsingleton.elim _ _)
    have hright : (⟨l.1.val + 2, hi⟩, (0 : Fin 1)) = r :=
      Prod.ext (Fin.ext (by change l.1.val + 2 = r.1.val; omega)) (Subsingleton.elim _ _)
    change A _ = A _ ∧ A _ = A _
    rw [hleft, hmid, hright]
    exact ⟨hel, her⟩

private theorem arrCount_words (n : ℕ) : arrCount n 1 = Nat.card (Words n false) := by
  classical
  unfold arrCount
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (β := Words n false) {
    toFun := fun ⟨A, hA⟩ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact ⟨fun i => A (i, 0), fun i hi => hA.1 (i, 0) hi rfl,
        (widthOne_noTriple A).mp hA.2⟩
    invFun := fun ⟨w, hw⟩ => by
      refine ⟨fun p => w p.1, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun p hp _ => hw.1 p.1 hp, (widthOne_noTriple _).mpr hw.2⟩
    left_inv := by
      rintro ⟨A, _⟩
      apply Subtype.ext
      funext p
      exact congrArg A (column_eq p).symm
    right_inv := fun _ => rfl
  }

private theorem cons_flip_noTriple {n : ℕ} {b : Bool} {w : Fin (n + 1) → Bool}
    (hw : w 0 = !b) (hn : NoTriple w) : NoTriple (Fin.cons b w) := by
  apply noTriple_cons.mpr
  refine ⟨hn, fun h bad => ?_⟩
  have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  rw [h0, hw] at bad
  cases b <;> simp at bad

private theorem cons_twice_noTriple {n : ℕ} {b : Bool} {w : Fin (n + 1) → Bool}
    (hw : w 0 = !b) (hn : NoTriple w) : NoTriple (Fin.cons b (Fin.cons b w)) := by
  apply noTriple_cons.mpr
  refine ⟨cons_flip_noTriple hw hn, fun h bad => ?_⟩
  have hzero : (⟨0, by omega⟩ : Fin (n + 2)) = 0 := rfl
  have hone : (⟨1, h⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
  rw [hzero, hone, Fin.cons_zero, Fin.cons_succ, hw] at bad
  cases b <;> simp at bad

private theorem tail_noTriple {n : ℕ} {w : Fin (n + 1) → Bool}
    (h : NoTriple w) : NoTriple (Fin.tail w) :=
  (noTriple_cons.mp (startsWith_tail (rfl : w 0 = w 0) ▸ h)).1

private theorem flip_eq_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private def firstRun {n : ℕ} {b : Bool} (x : Words (n + 3) b) :
    Words (n + 2) (!b) ⊕ Words (n + 1) (!b) := by
  let w := x.val
  have hw : w 0 = b := startsWith_succ.mp x.property.1
  by_cases h : Fin.tail w 0 = b
  · apply Sum.inr
    refine ⟨Fin.tail (Fin.tail w), startsWith_succ.mpr (flip_eq_of_ne ?_),
      tail_noTriple (tail_noTriple x.property.2)⟩
    intro ht
    apply x.property.2 0 (by omega)
    change w 0 = Fin.tail w 0 ∧ Fin.tail (Fin.tail w) 0 = Fin.tail w 0
    exact ⟨hw.trans h.symm, ht.trans h.symm⟩
  · exact Sum.inl ⟨Fin.tail w, startsWith_succ.mpr (flip_eq_of_ne h),
      tail_noTriple x.property.2⟩

private def prependFirstRun {n : ℕ} {b : Bool} :
    Words (n + 2) (!b) ⊕ Words (n + 1) (!b) → Words (n + 3) b
  | .inl x => ⟨Fin.cons b x.val, startsWith_succ.mpr (Fin.cons_zero _ _),
      cons_flip_noTriple (startsWith_succ.mp x.property.1) x.property.2⟩
  | .inr x => ⟨Fin.cons b (Fin.cons b x.val), startsWith_succ.mpr (Fin.cons_zero _ _),
      cons_twice_noTriple (startsWith_succ.mp x.property.1) x.property.2⟩

private noncomputable def firstRunEquiv (n : ℕ) (b : Bool) :
    Words (n + 3) b ≃ (Words (n + 2) (!b) ⊕ Words (n + 1) (!b)) where
  toFun := firstRun
  invFun := prependFirstRun
  left_inv := by
    intro x
    have hw := startsWith_succ.mp x.property.1
    by_cases h : Fin.tail x.val 0 = b
    · simp only [firstRun, h, dite_true]
      apply Subtype.ext
      change Fin.cons b (Fin.cons b (Fin.tail (Fin.tail x.val))) = x.val
      rw [startsWith_tail h, startsWith_tail hw]
    · simp only [firstRun, h, dite_false]
      apply Subtype.ext
      exact startsWith_tail hw
  right_inv := by
    intro x
    cases x with
    | inl w =>
      have h : (!b) ≠ b := by cases b <;> decide
      have hw := startsWith_succ.mp w.property.1
      have hdiff : Fin.tail (prependFirstRun (Sum.inl w)).val 0 ≠ b := by
        change (@Fin.cons (n + 2) (fun _ => Bool) b w.val) (0 : Fin (n + 2)).succ ≠ b
        rw [Fin.cons_succ, hw]
        exact h
      unfold firstRun
      rw [dite_eq_right hdiff]
      congr 2
    | inr w =>
      have heq : Fin.tail (prependFirstRun (Sum.inr w)).val 0 = b := by
        change (@Fin.cons (n + 2) (fun _ => Bool) b (Fin.cons b w.val)) (0 : Fin (n + 2)).succ = b
        rw [Fin.cons_succ, Fin.cons_zero]
      unfold firstRun
      rw [dite_eq_left heq]
      congr 2

private theorem words_one (b : Bool) : Nat.card (Words 1 b) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨fun _ => b, fun _ _ => rfl, fun i hi => by omega⟩, fun w => ?_⟩
  apply Subtype.ext
  funext i
  exact w.property.1 i (by have := i.isLt; omega)

private theorem words_two (b : Bool) : Nat.card (Words 2 b) = 2 := by
  calc
    Nat.card (Words 2 b) = Nat.card Bool := Nat.card_congr {
      toFun := fun w => w.val 1
      invFun := fun c => ⟨Fin.cons b (fun _ => c), startsWith_succ.mpr (Fin.cons_zero _ _),
        fun i hi => by omega⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        fin_cases i
        · exact (startsWith_succ.mp w.property.1).symm
        · rfl
      right_inv := fun _ => rfl
    }
    _ = 2 := by simp [Nat.card_eq_fintype_card]

private theorem words_fib (n : ℕ) : ∀ b, Nat.card (Words (n + 1) b) = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro b
    exact words_one b
  | one =>
    intro b
    exact words_two b
  | more n ih0 ih1 =>
    intro b
    let _ : Finite (Words (n + 2) (!b)) := inferInstanceAs (Finite (Subtype _))
    let _ : Finite (Words (n + 1) (!b)) := inferInstanceAs (Finite (Subtype _))
    rw [Nat.card_congr (firstRunEquiv n b), Nat.card_sum, ih0, ih1]
    exact (Nat.add_comm _ _).trans (Nat.fib_add_two (n := n + 2)).symm

private theorem arrCount_widthOne (n : ℕ) (hn : 1 ≤ n) : arrCount n 1 = Nat.fib (n + 1) := by
  cases n with
  | zero => omega
  | succ n => exact (arrCount_words (n + 1)).trans (words_fib n false)

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hn _
  exact ⟨arrCount_transpose n k, rfl, arrCount_transpose 2 n, arrCount_widthOne n hn,
    (arrCount_transpose 1 n).trans (arrCount_widthOne n hn)⟩

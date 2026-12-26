import Mathlib

/-!
# Continuations of alternating paths, and the upper bound

Vertices are natural numbers `0, 1, 2, …`.  A colouring without a red `S₃` is given by `ρ : ℕ → ℕ`:
the edge `x < y` is red iff `ρ x = y` (so `ρ x ≤ x` means "no red edge to the right of `x`").
-/

namespace OrdRam

/-- `Comp ρ x y n`: a blue alternating path whose last vertex so far is the right vertex `y`
can be continued by `n` more vertices, all of them in `[x, y)`. -/
inductive Comp (ρ : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | nil {x y : ℕ} (h : x ≤ y) : Comp ρ x y 0
  | skip {x y n : ℕ} (h : Comp ρ (x + 1) y n) : Comp ρ x y n
  | last {x y : ℕ} (h : x < y) (hb : ρ x ≠ y) : Comp ρ x y 1
  | cons {x w y n : ℕ} (hx : x < w) (hy : w < y) (hb : ρ x ≠ y) (hb' : ρ x ≠ w)
      (h : Comp ρ (x + 1) w n) : Comp ρ x y (n + 2)

variable {ρ : ℕ → ℕ}

/-- loss table: `W ρ N x t` is the value sitting on position `t` after the first `x` steps -/
def W (ρ : ℕ → ℕ) (N : ℕ) : ℕ → ℤ → ℕ
  | 0, t => t.natAbs
  | x + 1, t =>
    if x < ρ x ∧ t = x + ρ x + 1 - N then W ρ N x (t + 1) + 1
    else if x < ρ x ∧ t = x + ρ x + 2 - N then W ρ N x (t - 1) + 1
    else W ρ N x t

lemma W_ge (N x : ℕ) (t : ℤ) : t.natAbs ≤ W ρ N x t := by
  induction x generalizing t with
  | zero => simp [W]
  | succ x ih =>
    have h1 := ih (t + 1); have h2 := ih (t - 1); have h3 := ih t
    unfold W; split_ifs <;> omega

lemma W_parity (N x : ℕ) (t : ℤ) : (2 : ℤ) ∣ (W ρ N x t : ℤ) + t := by
  induction x generalizing t with
  | zero => simp only [W]; omega
  | succ x ih =>
    have h1 := ih (t + 1); have h2 := ih (t - 1); have h3 := ih t
    unfold W; split_ifs <;> push_cast <;> omega

lemma W_unborn {N : ℕ} (hρ : ∀ x, ρ x < N) (x : ℕ) (t : ℤ) (ht : (x : ℤ) < t) :
    W ρ N x t = t.natAbs := by
  induction x generalizing t with
  | zero => simp [W]
  | succ x ih =>
    have h := hρ x
    have h3 := ih t (by push_cast at ht; omega)
    push_cast at ht
    unfold W
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h3]

/-- the path invariant (proof of Lemma 6 of the note) -/
def Inv (ρ : ℕ → ℕ) (N k x : ℕ) (t : ℤ) : Prop :=
  (∀ y n : ℕ, (y : ℤ) = N - 1 + t - x → x ≤ y → Comp ρ x y n → n + x + N + k ≤ N + y + W ρ N x t) ∧
  ((N : ℤ) - 1 + t - x < x → k ≤ W ρ N x t)

lemma comp_zero {x y n : ℕ} (h : Comp ρ x y n) : Comp ρ 0 y n := by
  induction x with
  | zero => exact h
  | succ x ih => exact ih h.skip

lemma inv {N k : ℕ} (hN : 0 < N) (hρ : ∀ x, ρ x < N)
    (hk : ∀ y n, y < N → Comp ρ 0 y n → n + 1 + k ≤ N) (x : ℕ) :
    ∀ t : ℤ, t ≤ x → Inv ρ N k x t := by
  have hkN : 1 + k ≤ N := by simpa using hk 0 0 hN (.nil le_rfl)
  induction x with
  | zero =>
    intro t ht
    refine ⟨fun y n hy _ hc => ?_, fun h => ?_⟩
    · have := hk y n (by push_cast at *; omega) hc
      simp only [W]; push_cast at *; omega
    · simp only [W]; push_cast at *; omega
  | succ x ih =>
    intro t ht
    have hr := hρ x
    push_cast at ht
    unfold Inv W
    push_cast
    by_cases h1 : x < ρ x ∧ t = x + ρ x + 1 - N
    · -- the vertex `ρ x` is skipped
      rw [ite_eq_left h1]
      obtain ⟨hx, rfl⟩ := h1
      by_cases hb : ρ x + 1 < N
      · obtain ⟨h, -⟩ := ih (x + ρ x + 1 - N + 1) (by omega)
        refine ⟨fun y n hy hxy hc => ?_, fun hy => ?_⟩
        · have := h (ρ x + 1) (n + 2) (by push_cast; omega) (by omega)
            (.cons (w := y) (by omega) (by omega) (by omega) (by omega) hc)
          omega
        · have := h (ρ x + 1) 1 (by push_cast; omega) (by omega) (.last (by omega) (by omega))
          omega
      · have hw := W_unborn hρ x (x + ρ x + 1 - N + 1) (by omega)
        rw [hw]
        refine ⟨fun y n hy hxy hc => ?_, fun hy => by omega⟩
        have := hk y n (by omega) (comp_zero hc)
        omega
    rw [ite_eq_right h1]
    by_cases h2 : x < ρ x ∧ t = x + ρ x + 2 - N
    · -- the vertex `x` is skipped
      rw [ite_eq_left h2]
      obtain ⟨hx, rfl⟩ := h2
      obtain ⟨h, -⟩ := ih (x + ρ x + 2 - N - 1) (by omega)
      refine ⟨fun y n hy hxy hc => ?_, fun hy => by omega⟩
      have := h y n (by omega) (by omega) hc.skip
      omega
    rw [ite_eq_right h2]
    by_cases h3 : t = x + 1
    · -- a new position enters
      have hw := W_unborn hρ x t (by omega)
      rw [hw]
      refine ⟨fun y n hy hxy hc => ?_, fun hy => by omega⟩
      have := hk y n (by omega) (comp_zero hc)
      omega
    obtain ⟨h, h'⟩ := ih t (by omega)
    refine ⟨fun y n hy hxy hc => ?_, fun hy => ?_⟩
    · have := h (y + 1) (n + 2) (by push_cast; omega) (by omega)
        (.cons (w := y) (by omega) (by omega) (by omega) (by omega) hc)
      omega
    · rcases lt_trichotomy ((N : ℤ) - 1 + t - x) x with hlt | heq | hgt
      · exact h' hlt
      · have := h x 0 (by omega) le_rfl (.nil le_rfl)
        omega
      · have := h (x + 1) 1 (by push_cast; omega) (by omega) (.last (by omega) (by omega))
        omega

/-! ### Counting (Lemma 7 of the note) -/

/-- deficit of a value -/
def c (k v : ℕ) : ℕ := (k + 1 - v) / 2

/-- total deficit -/
def C (ρ : ℕ → ℕ) (N k x : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc (-((N + k : ℕ) : ℤ)) (N + k : ℕ), c k (W ρ N x t)

lemma sum_Icc_symm (F : ℤ → ℕ) (M : ℕ) :
    ∑ t ∈ Finset.Icc (-(M : ℤ)) M, F t = F 0 + ∑ i ∈ Finset.range M, (F (i + 1) + F (-(i + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [this, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma C_zero (N k : ℕ) : k * (k + 1) ≤ 2 * C ρ N k 0 := by
  unfold C
  rw [sum_Icc_symm]
  simp only [W]
  have h1 : ∀ k : ℕ, k * (k + 1) = 2 * (c k 0 + ∑ i ∈ Finset.range k, (c k (i + 1) + c k (i + 1))) := by
    intro k
    have key : ∀ n : ℕ, 2 * ((∑ i ∈ Finset.range (n + 1), i / 2) + ∑ i ∈ Finset.range (n + 2), i / 2)
        = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp [Finset.sum_range_succ]
      | succ n ih =>
        rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 2)]
        have h2 : (n + 1) / 2 + (n + 2) / 2 = n + 1 := by omega
        nlinarith
    have hr : ∑ i ∈ Finset.range k, c k (i + 1) = ∑ i ∈ Finset.range (k + 1), i / 2 := by
      rw [Finset.sum_range_succ', ← Finset.sum_range_reflect]
      simp only [Nat.zero_div, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      unfold c; congr 1; omega
    rw [← key k, Finset.sum_add_distrib, hr, Finset.sum_range_succ (n := k + 1)]
    unfold c; simp only [Nat.sub_zero]; ring
  rw [h1 k]
  refine Nat.mul_le_mul_left 2 (Nat.add_le_add (by simp) ?_)
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left k N))).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have e1 : ((i : ℤ) + 1).natAbs = i + 1 := by omega
  have e2 : (-((i : ℤ) + 1)).natAbs = i + 1 := by omega
  rw [e1, e2]

lemma C_step {N k : ℕ} (hρ : ∀ x, ρ x < N) (x : ℕ) :
    C ρ N k x ≤ C ρ N k (x + 1) + (if 2 * x + 3 ≤ N + k then 1 else 0) := by
  by_cases hx : x < ρ x
  swap
  · have : C ρ N k (x + 1) = C ρ N k x := by
      unfold C; refine Finset.sum_congr rfl fun t _ => ?_
      rw [W, ite_eq_right (by tauto), ite_eq_right (by tauto)]
    omega
  have hr := hρ x
  set r : ℤ := x + ρ x + 1 - N with hrdef
  have m1 : r ∈ Finset.Icc (-((N + k : ℕ) : ℤ)) (N + k : ℕ) := by
    rw [Finset.mem_Icc]; push_cast; omega
  have m2 : r + 1 ∈ (Finset.Icc (-((N + k : ℕ) : ℤ)) (N + k : ℕ)).erase r := by
    rw [Finset.mem_erase, Finset.mem_Icc]; push_cast; omega
  unfold C
  rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2,
    ← Finset.add_sum_erase _ (fun t => c k (W ρ N (x + 1) t)) m1,
    ← Finset.add_sum_erase _ (fun t => c k (W ρ N (x + 1) t)) m2]
  have hrest : ∑ t ∈ ((Finset.Icc (-((N + k : ℕ) : ℤ)) (N + k : ℕ)).erase r).erase (r + 1),
      c k (W ρ N (x + 1) t) =
      ∑ t ∈ ((Finset.Icc (-((N + k : ℕ) : ℤ)) (N + k : ℕ)).erase r).erase (r + 1),
      c k (W ρ N x t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_erase] at ht
    rw [W, ite_eq_right (by omega), ite_eq_right (by omega)]
  have w1 : W ρ N (x + 1) r = W ρ N x (r + 1) + 1 := by rw [W, ite_eq_left ⟨hx, rfl⟩]
  have w2 : W ρ N (x + 1) (r + 1) = W ρ N x r + 1 := by
    rw [W, ite_eq_right (by omega), ite_eq_left ⟨hx, by omega⟩, add_sub_cancel_right]
  have p1 := W_parity (ρ := ρ) N x r
  have p2 := W_parity (ρ := ρ) N x (r + 1)
  have g1 := W_ge (ρ := ρ) N x r
  have g2 := W_ge (ρ := ρ) N x (r + 1)
  simp only [hrest, w1, w2]
  unfold c
  split_ifs <;> omega

/-- **Proposition 3 of the note.** If `N ≤ k²`, some blue path missing at most `k - 1` vertices starts at a right vertex. -/
theorem upper {N k : ℕ} (hN : 0 < N) (hρ : ∀ x, ρ x < N) (hNk : N ≤ k ^ 2) :
    ∃ y n, y < N ∧ Comp ρ 0 y n ∧ N + 1 ≤ n + 1 + k := by
  by_contra hcon
  push Not at hcon
  have hk : ∀ y n, y < N → Comp ρ 0 y n → n + 1 + k ≤ N := fun y n h1 h2 => by
    have := hcon y n h1 h2; omega
  have hend : C ρ N k N = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have : k ≤ W ρ N N t := by
      by_cases ht : t ≤ N
      · exact (inv hN hρ hk N t ht).2 (by omega)
      · have := W_ge (ρ := ρ) N N t
        have := hk 0 0 hN (.nil le_rfl)
        omega
    unfold c; omega
  have hsteps : ∀ x, C ρ N k 0 ≤ C ρ N k x + min x ((N + k - 1) / 2) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      have := C_step (k := k) hρ x
      split_ifs at this <;> omega
  have h1 := hsteps N
  have h2 := C_zero (ρ := ρ) N k
  have h3 : 2 * C ρ N k 0 ≤ N + k - 1 := by omega
  have h4 : k * (k + 1) ≤ N + k - 1 := h2.trans h3
  have h5 : k ^ 2 + k ≤ N + k - 1 := by nlinarith
  omega

end OrdRam

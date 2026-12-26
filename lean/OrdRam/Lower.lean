import OrdRam.Upper

/-!
# The extremal colouring

`code k x = (i, j)` says that `x` is the `j`-th element (from 0) of the block `B_i`, `|B_i| = k - i`.
-/

namespace OrdRam

/-- block number and offset of the vertex `x` -/
def code (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 => if (code k x).1 + (code k x).2 + 1 < k then ((code k x).1, (code k x).2 + 1)
      else ((code k x).1 + 1, 0)

/-- the red right neighbour in the extremal colouring of `{0, …, N-1}` (`0` if there is none) -/
def ext (N k x : ℕ) : ℕ :=
  if (code k x).1 + (code k x).2 < k then N - 1 + (code k x).1 - ((code k x).2 + x) else 0

lemma comp_le {ρ : ℕ → ℕ} {x y n : ℕ} (h : Comp ρ x y n) : n + x ≤ y := by
  induction h <;> omega

/-- the closing computation of the note -/
lemma close {N k x i j s : ℕ} (hN : k ^ 2 + 1 ≤ N) (hij : i + j < k)
    (hx : 2 * x + i * i = i * (2 * k + 1) + 2 * j) (hs : i ≤ s) (hsx : s ≤ x) :
    2 * (x - s) + 1 + k ≤ N := by
  obtain ⟨e, rfl⟩ : ∃ e, k = i + j + 1 + e := ⟨k - (i + j + 1), by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = s + d := ⟨x - s, by omega⟩
  have : s + d - s = d := by omega
  rw [this]
  nlinarith [Nat.zero_le (j * j), Nat.zero_le (e * e), Nat.zero_le (j * e), Nat.zero_le (i * j),
    Nat.zero_le (i * e), Nat.le_mul_self j]

/-- Lemma 8 of the note, in the form used for the induction: `s` vertices were missed on the left, `u` on the
right. -/
lemma lower_aux {N k : ℕ} (hN : k ^ 2 + 1 ≤ N) {x y n : ℕ} (h : Comp (ext N k) x y n) :
    ∀ s u i j : ℕ, code k x = (i, j) → i + j < k → 2 * x + i * i = i * (2 * k + 1) + 2 * j →
      s ≤ x → x + 1 + u + y = N + s → (i + 1 ≤ s ∨ s = i ∧ j ≤ u) →
      n + 2 * (x - s) + 1 + k ≤ N := by
  -- a used left vertex `x`: what happens to the invariant
  have used : ∀ x y s u i j : ℕ, x < y → ext N k x ≠ y → code k x = (i, j) → i + j < k →
      2 * x + i * i = i * (2 * k + 1) + 2 * j → s ≤ x → x + 1 + u + y = N + s →
      (i + 1 ≤ s ∨ s = i ∧ j ≤ u) → k ≤ s + u ∨
      ∃ i' j', code k (x + 1) = (i', j') ∧ i' + j' < k ∧
        2 * (x + 1) + i' * i' = i' * (2 * k + 1) + 2 * j' ∧ (i' + 1 ≤ s ∨ s = i' ∧ j' ≤ u) := by
    intro x y s u i j hxy hb hc hij hx hsx hsum hst
    have hst' : i + 1 ≤ s ∨ s = i ∧ j + 1 ≤ u := by
      rcases hst with h | ⟨rfl, h⟩
      · exact .inl h
      · refine .inr ⟨rfl, ?_⟩
        rcases h.lt_or_eq with h | rfl
        · exact h
        · exact absurd (by unfold ext; rw [hc]; dsimp only; rw [ite_eq_left hij]; omega) hb
    by_cases hj : i + j + 1 < k
    · exact .inr ⟨i, j + 1, by rw [code, hc]; simp [hj], by omega, by linarith, by omega⟩
    · by_cases hk : k ≤ s + u
      · exact .inl hk
      · refine .inr ⟨i + 1, 0, by rw [code, hc]; simp [hj], by omega, ?_, by omega⟩
        have : k = i + j + 1 := by omega
        subst this; nlinarith
  induction h with
  | nil hxy =>
    intro s u i j hc hij hx hsx hsum hst
    have := close hN hij hx (by omega) hsx
    omega
  | @skip x y n h ih =>
    intro s u i j hc hij hx hsx hsum hst
    have hle := comp_le h
    by_cases hk : k ≤ s + 1
    · omega
    by_cases hj : i + j + 1 < k
    · have := ih (s + 1) u i (j + 1) (by rw [code, hc]; simp [hj]) (by omega) (by linarith)
        (by omega) (by omega) (by omega)
      omega
    · have := ih (s + 1) u (i + 1) 0 (by rw [code, hc]; simp [hj]) (by omega)
        (by have : k = i + j + 1 := by omega
            subst this; nlinarith) (by omega) (by omega) (by omega)
      omega
  | @last x y hxy hb =>
    intro s u i j hc hij hx hsx hsum hst
    rcases used x y s u i j hxy hb hc hij hx hsx hsum hst with hk | ⟨i', j', -, hij', hx', hst'⟩
    · omega
    · have := close hN hij' hx' (by omega) (by omega : s ≤ x + 1)
      omega
  | @cons x w y n hxw hwy hb _ h ih =>
    intro s u i j hc hij hx hsx hsum hst
    have hle := comp_le h
    rcases used x y s u i j (by omega) hb hc hij hx hsx hsum hst with
      hk | ⟨i', j', hc', hij', hx', hst'⟩
    · omega
    · have := ih s (u + (y - w - 1)) i' j' hc' hij' hx' (by omega) (by omega) (by omega)
      omega

/-- **Proposition 4 of the note.** Every blue path of the extremal colouring that starts at a right vertex misses at
least `k` vertices. -/
theorem lower {N k : ℕ} (hk : 0 < k) (hN : k ^ 2 + 1 ≤ N) {y n : ℕ} (hy : y < N)
    (h : Comp (ext N k) 0 y n) : n + 1 + k ≤ N := by
  have := lower_aux hN h 0 (N - 1 - y) 0 0 rfl (by omega) (by ring) le_rfl (by omega) (by omega)
  omega

lemma code_spec (k : ℕ) (hk : 0 < k) (x : ℕ) :
    ((code k x).1 + (code k x).2 < k ∧
      2 * x + (code k x).1 * (code k x).1 = (code k x).1 * (2 * k + 1) + 2 * (code k x).2) ∨
    k ≤ (code k x).1 := by
  induction x with
  | zero => left; simp [code, hk]
  | succ x ih =>
    rw [code]
    generalize code k x = p at *
    obtain ⟨i, j⟩ := p
    dsimp only at *
    split_ifs with h
    · rcases ih with ih | ih
      · left; dsimp only; exact ⟨by omega, by linarith⟩
      · omega
    · dsimp only
      rcases ih with ih | ih
      · by_cases h' : i + 1 < k
        · left
          have : k = i + j + 1 := by omega
          subst this
          exact ⟨by omega, by nlinarith [ih.2]⟩
        · right; omega
      · right; omega

lemma ext_lt {N k : ℕ} (hk : 0 < k) (hN : k ^ 2 + 1 ≤ N) (x : ℕ) : ext N k x < N := by
  unfold ext
  rcases code_spec k hk x with ⟨h1, h2⟩ | h
  · rw [ite_eq_left h1]
    have : (code k x).1 ≤ (code k x).2 + x := by nlinarith
    omega
  · rw [ite_eq_right (by omega)]; omega

/-- only the smallest vertex is joined in red to the largest one -/
lemma ext_eq_last {N k : ℕ} (hk : 0 < k) (hN : k ^ 2 + 1 ≤ N) {x : ℕ} (h : ext N k x = N - 1) :
    x = 0 := by
  unfold ext at h
  have hk2 : 0 < k ^ 2 := by positivity
  rcases code_spec k hk x with ⟨h1, h2⟩ | h'
  · rw [ite_eq_left h1] at h
    have h3 : (code k x).1 = (code k x).2 + x := by omega
    by_contra hx
    have hx' : 1 ≤ x := by omega
    generalize (code k x).1 = i at *
    generalize (code k x).2 = j at *
    have : 1 ≤ i := by omega
    nlinarith
  · rw [ite_eq_right (by omega)] at h; omega

lemma ext_zero {N k : ℕ} (hk : 0 < k) : ext N k 0 = N - 1 := by
  simp [ext, code, hk]

end OrdRam

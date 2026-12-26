import OrdRam.Lower

/-!
# Ordered Ramsey numbers of the 3-vertex star versus alternating paths

Definitions follow arXiv:2604.16188: graphs live on `{0, …, n-1}` with the natural order, and copies
have to preserve the order.
-/

namespace OrdRam

/-- `G` contains an order-preserving copy of `H` -/
def OrdCopy {a N : ℕ} (H : SimpleGraph (Fin a)) (G : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin a ↪o Fin N, ∀ u v, H.Adj u v → G.Adj (f u) (f v)

/-- every red/blue colouring of the edges of `K_N` (`R` is the red graph, `Rᶜ` the blue one)
has an ordered red copy of `H₁` or an ordered blue copy of `H₂` -/
def Arrows {a b : ℕ} (N : ℕ) (H₁ : SimpleGraph (Fin a)) (H₂ : SimpleGraph (Fin b)) : Prop :=
  ∀ R : SimpleGraph (Fin N), OrdCopy H₁ R ∨ OrdCopy H₂ Rᶜ

/-- the ordered Ramsey number -/
noncomputable def ordRamsey {a b : ℕ} (H₁ : SimpleGraph (Fin a)) (H₂ : SimpleGraph (Fin b)) : ℕ :=
  sInf {N | Arrows N H₁ H₂}

/-- the start-central star: the smallest vertex `0` is joined to all others -/
def startStar (a : ℕ) : SimpleGraph (Fin a) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- the `m`-th vertex (from 0) visited by the alternating path `0, b-1, 1, b-2, 2, …` -/
def altVisit (b m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else b - 1 - m / 2

/-- the alternating path on `b` vertices: consecutive vertices of `0, b-1, 1, b-2, …` are joined -/
def altPath (b : ℕ) : SimpleGraph (Fin b) where
  Adj u v := ∃ m, m + 1 < b ∧ ((u.val = altVisit b m ∧ v.val = altVisit b (m + 1)) ∨
    (v.val = altVisit b m ∧ u.val = altVisit b (m + 1)))
  symm := ⟨fun _ _ ⟨m, h, h'⟩ => ⟨m, h, h'.symm⟩⟩
  loopless := ⟨fun u ⟨m, h, h'⟩ => by unfold altVisit at h'; split_ifs at h' <;> omega⟩

/-- the reverse alternating path `b-1, 0, b-2, 1, …`: the mirror image of `altPath b` -/
def revAltPath (b : ℕ) : SimpleGraph (Fin b) := (altPath b).comap Fin.rev

/- sanity checks: the orders in which the two paths visit their vertices -/
example : (List.range 5).map (altVisit 5) = [0, 4, 1, 3, 2] := by decide
example : (List.range 6).map (altVisit 6) = [0, 5, 1, 4, 2, 3] := by decide
example : (List.range 6).map (fun m => 6 - 1 - altVisit 6 m) = [5, 0, 4, 1, 3, 2] := by decide

lemma altPath_adj {b : ℕ} (u v : Fin b) :
    (altPath b).Adj u v ↔ u.val ≠ v.val ∧ (u.val + v.val + 1 = b ∨ u.val + v.val = b) := by
  have hu := u.2; have hv := v.2
  constructor
  · rintro ⟨m, h, h'⟩
    unfold altVisit at h'; split_ifs at h' <;> omega
  · rintro ⟨hne, h | h⟩
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨2 * u.val, by omega, by unfold altVisit; split_ifs <;> omega⟩
      · exact ⟨2 * v.val, by omega, by unfold altVisit; split_ifs <;> omega⟩
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨2 * u.val - 1, by omega, by unfold altVisit; split_ifs <;> omega⟩
      · exact ⟨2 * v.val - 1, by omega, by unfold altVisit; split_ifs <;> omega⟩

lemma revAltPath_adj {b : ℕ} (u v : Fin b) :
    (revAltPath b).Adj u v ↔ u.val ≠ v.val ∧ (u.val + v.val + 1 = b ∨ u.val + v.val + 2 = b) := by
  have hu := u.2; have hv := v.2
  unfold revAltPath
  rw [SimpleGraph.comap_adj, altPath_adj, Fin.val_rev, Fin.val_rev]
  omega

/-! ### Continuations and embeddings -/

variable {ρ : ℕ → ℕ}

lemma comp_trunc {x y n : ℕ} (h : Comp ρ x y n) : ∀ m ≤ n, Comp ρ x y m := by
  induction h with
  | nil h => intro m hm; obtain rfl : m = 0 := by omega
             exact .nil h
  | skip _ ih => exact fun m hm => (ih m hm).skip
  | last h hb =>
    intro m hm
    rcases m with _ | _ | m
    · exact .nil h.le
    · exact .last h hb
    · omega
  | cons hx hy hb hb' _ ih =>
    intro m hm
    rcases m with _ | _ | m
    · exact .nil (by omega)
    · exact .last (by omega) hb
    · exact .cons hx hy hb hb' (ih m (by omega))

/-- the vertices of a continuation, listed in increasing order (`f n = y` is the start) -/
lemma comp_fun {x y n : ℕ} (h : Comp ρ x y n) : ∃ f : ℕ → ℕ, f n = y ∧
    (∀ i j, i < j → j ≤ n → f i < f j) ∧ (∀ i < n, x ≤ f i) ∧
    ∀ i j, i < j → j ≤ n → (i + j = n ∨ i + j + 1 = n) → ρ (f i) ≠ f j := by
  induction h with
  | @nil x y h => exact ⟨fun _ => y, rfl, by omega, by omega, by omega⟩
  | skip _ ih =>
    obtain ⟨f, h1, h2, h3, h4⟩ := ih
    exact ⟨f, h1, h2, fun i hi => by have := h3 i hi; omega, h4⟩
  | @last x y h hb =>
    refine ⟨fun i => if i = 0 then x else y, by simp, fun i j hij hj => ?_, fun i hi => ?_,
      fun i j hij hj _ => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simpa using h
    · obtain rfl : i = 0 := by omega
      simp
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simpa using hb
  | @cons x w y n hx hy hb hb' _ ih =>
    obtain ⟨f, h1, h2, h3, h4⟩ := ih
    have hfw : ∀ i, i ≤ n → f i ≤ w := fun i hi => by
      rcases hi.lt_or_eq with h | rfl
      · exact h1 ▸ (h2 i n h le_rfl).le
      · exact h1.le
    have hxf : ∀ i, i ≤ n → x < f i := fun i hi => by
      rcases hi.lt_or_eq with h | rfl
      · exact h3 i h
      · omega
    refine ⟨fun i => if i = 0 then x else if i = n + 2 then y else f (i - 1), by simp,
      fun i j hij hj => ?_, fun i hi => ?_, fun i j hij hj hs => ?_⟩
    · have a1 := hfw (i - 1); have a2 := hxf (j - 1); have a3 := h2 (i - 1) (j - 1)
      dsimp only
      split_ifs <;> omega
    · have a2 := hxf (i - 1)
      dsimp only
      split_ifs <;> omega
    · dsimp only
      rw [ite_eq_right (by omega : j ≠ 0)]
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        by_cases hj' : j = n + 2
        · rwa [ite_eq_left hj']
        · rw [ite_eq_right hj', (by omega : j - 1 = n), h1]; exact hb'
      · rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h4 _ _ (by omega) (by omega) (by omega)

lemma skip_to {x z y n : ℕ} (hxz : x ≤ z) (h : Comp ρ z y n) : Comp ρ x y n := by
  induction hxz with
  | refl => exact h
  | step _ ih => exact ih h.skip

lemma fun_comp : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i j, i < j → j ≤ n → f i < f j) →
    (∀ i j, i < j → j ≤ n → (i + j = n ∨ i + j + 1 = n) → ρ (f i) ≠ f j) →
    ∀ x ≤ f 0, Comp ρ x (f n) n
  | 0, f, _, _, x, hx => .nil hx
  | 1, f, h, hb, x, hx => skip_to hx
      (.last (h 0 1 (by omega) (by omega)) (hb 0 1 (by omega) (by omega) (by omega)))
  | n + 2, f, h, hb, x, hx => by
    refine skip_to hx (.cons (w := f (n + 1)) (h _ _ (by omega) (by omega))
      (h _ _ (by omega) (by omega)) (hb _ _ (by omega) (by omega) (by omega))
      (hb _ _ (by omega) (by omega) (by omega)) ?_)
    exact fun_comp n (fun i => f (i + 1)) (fun i j hij hj => h _ _ (by omega) (by omega))
      (fun i j hij hj hs => hb _ _ (by omega) (by omega) (by omega)) _ (h 0 1 (by omega) (by omega))

/-! ### Colourings and `ρ` -/

/-- the red graph on `{0, …, N-1}` given by `ρ` -/
def redGraph (ρ : ℕ → ℕ) (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := (u < v ∧ ρ u = v) ∨ (v < u ∧ ρ v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

lemma redGraph_noStar (ρ : ℕ → ℕ) (N : ℕ) : ¬ OrdCopy (startStar 3) (redGraph ρ N) := by
  rintro ⟨f, hf⟩
  have h1 := hf 0 1 ⟨by decide, .inl rfl⟩
  have h2 := hf 0 2 ⟨by decide, .inl rfl⟩
  have l1 : f 0 < f 1 := f.lt_iff_lt.2 (by decide)
  have l2 : f 0 < f 2 := f.lt_iff_lt.2 (by decide)
  have l3 : f 1 < f 2 := f.lt_iff_lt.2 (by decide)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · have : (f 1 : ℕ) = f 2 := h1.2.symm.trans h2.2
      exact absurd (Fin.ext this) l3.ne
    · exact absurd h2.1 l2.asymm
  · exact absurd h1.1 l1.asymm

/-- a colouring without a red start-central `S₃` is described by some `ρ` -/
lemma exists_rho {N : ℕ} (hN : 0 < N) (R : SimpleGraph (Fin N)) (h : ¬ OrdCopy (startStar 3) R) :
    ∃ ρ : ℕ → ℕ, (∀ x, ρ x < N) ∧ ∀ u v : Fin N, u < v → ρ u ≠ v → Rᶜ.Adj u v := by
  classical
  let P : ℕ → Fin N → Prop := fun x v => ∃ u : Fin N, u.val = x ∧ u < v ∧ R.Adj u v
  refine ⟨fun x => if hx : ∃ v, P x v then (hx.choose : ℕ) else 0, fun x => ?_, ?_⟩
  · dsimp only; split_ifs with hx
    · exact hx.choose.2
    · exact hN
  · intro u v huv hne
    refine (SimpleGraph.compl_adj _ _ _).2 ⟨huv.ne, fun hadj => ?_⟩
    have hx : ∃ v, P u v := ⟨v, u, rfl, huv, hadj⟩
    dsimp only at hne
    rw [dite_eq_left hx] at hne
    obtain ⟨u', hu', hlt, hadj'⟩ := hx.choose_spec
    obtain rfl : u' = u := Fin.ext hu'
    generalize hx.choose = v' at *
    have hvv : v' ≠ v := fun e => hne (by rw [e])
    apply h
    have mk : ∀ a b : Fin N, u' < a → a < b → R.Adj u' a → R.Adj u' b →
        OrdCopy (startStar 3) R := by
      intro a b h1 h2 h3 h4
      have hmono : StrictMono ![u', a, b] := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i; fin_cases i
        · exact h1
        · exact h2
      refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun i j hij => ?_⟩
      obtain ⟨hne, h0⟩ := hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hne
          | exact h3
          | exact h4
          | exact h3.symm
          | exact h4.symm
          | (exfalso; revert h0; decide)
    rcases lt_or_gt_of_ne hvv with h1 | h1
    · exact mk _ _ hlt h1 hadj' hadj
    · exact mk _ _ huv h1 hadj hadj'

/-! ### The four bounds -/

lemma arrows_rev {b k N : ℕ} (hb : 1 ≤ b) (hN : N = b + k) (h : N ≤ (k + 1) ^ 2) :
    Arrows N (startStar 3) (revAltPath b) := by
  intro R
  refine or_iff_not_imp_left.2 fun hR => ?_
  obtain ⟨ρ, hρ, hblue⟩ := exists_rho (by omega) R hR
  obtain ⟨y, n, hy, hc, hn⟩ := upper (by omega) hρ h
  obtain ⟨f, f1, f2, -, f4⟩ := comp_fun (comp_trunc hc (b - 1) (by omega))
  have hlt : ∀ i : Fin b, f i < N := fun i => by
    have := i.2
    rcases (by omega : i.val < b - 1 ∨ i.val = b - 1) with h | h
    · have := f2 i (b - 1) h le_rfl; omega
    · rw [h, f1]; exact hy
  have hmono : StrictMono (fun i : Fin b => (⟨f i, hlt i⟩ : Fin N)) := fun i j hij =>
    f2 i j hij (by have := j.2; omega)
  have key : ∀ u v : Fin b, u < v → (revAltPath b).Adj u v →
      Rᶜ.Adj (⟨f u, hlt u⟩ : Fin N) ⟨f v, hlt v⟩ := fun u v huv hadj =>
    hblue _ _ (hmono huv) (f4 u v huv (by have := v.2; omega)
      (by have := ((revAltPath_adj u v).1 hadj).2; omega))
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun u v hadj => ?_⟩
  rcases lt_or_gt_of_ne hadj.ne with h | h
  · exact key u v h hadj
  · exact (key v u h hadj.symm).symm

lemma arrows_alt {b k N : ℕ} (hN : N = b + k) (h : N + 1 ≤ (k + 1) ^ 2) :
    Arrows N (startStar 3) (altPath b) := by
  intro R
  refine or_iff_not_imp_left.2 fun hR => ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun {i} => i.elim0⟩, fun u => u.elim0⟩
  obtain ⟨ρ, hρ, hblue⟩ := exists_rho (by omega) R hR
  -- one more vertex, `N`, joined in blue to everything
  obtain ⟨y, n, hy, hc, hn⟩ :=
    upper (N := N + 1) (by omega) (fun x => (hρ x).trans (Nat.lt_succ_self N)) h
  obtain ⟨f, f1, f2, -, f4⟩ := comp_fun (comp_trunc hc b (by omega))
  have hlt : ∀ i : Fin b, f i < N := fun i => by
    have := f2 i b i.2 le_rfl; omega
  have hmono : StrictMono (fun i : Fin b => (⟨f i, hlt i⟩ : Fin N)) := fun i j hij =>
    f2 i j hij j.2.le
  have key : ∀ u v : Fin b, u < v → (altPath b).Adj u v →
      Rᶜ.Adj (⟨f u, hlt u⟩ : Fin N) ⟨f v, hlt v⟩ := fun u v huv hadj =>
    hblue _ _ (hmono huv) (f4 u v huv v.2.le
      (by have := ((altPath_adj u v).1 hadj).2; omega))
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun u v hadj => ?_⟩
  rcases lt_or_gt_of_ne hadj.ne with h | h
  · exact key u v h hadj
  · exact (key v u h hadj.symm).symm

lemma blue_of_compl {N : ℕ} {u v : Fin N} (huv : u < v) (h : (redGraph ρ N)ᶜ.Adj u v) :
    ρ u ≠ v := fun e => ((SimpleGraph.compl_adj _ _ _).1 h).2 (.inl ⟨huv, e⟩)

lemma not_arrows_rev {b k N : ℕ} (hb : 1 ≤ b) (hk : 0 < k) (hN : N + 1 = b + k)
    (h : k ^ 2 + 1 ≤ N) : ¬ Arrows N (startStar 3) (revAltPath b) := by
  intro hA
  obtain ⟨g, hg⟩ := (hA (redGraph (ext N k) N)).resolve_left (redGraph_noStar _ _)
  let f : ℕ → ℕ := fun i => if hi : i < b then g ⟨i, hi⟩ else 0
  have hf : ∀ i (hi : i < b), f i = g ⟨i, hi⟩ := fun i hi => dite_eq_left hi
  have hc : Comp (ext N k) 0 (f (b - 1)) (b - 1) := by
    refine fun_comp (b - 1) f (fun i j hij hj => ?_) (fun i j hij hj hs => ?_) 0 (Nat.zero_le _)
    · rw [hf i (by omega), hf j (by omega)]
      exact g.lt_iff_lt.2 hij
    · rw [hf i (by omega), hf j (by omega)]
      refine blue_of_compl (g.lt_iff_lt.2 hij) (hg _ _ ((revAltPath_adj _ _).2 ?_))
      dsimp only; omega
  have := lower hk h (by rw [hf _ (by omega)]; exact (g _).2) hc
  omega

lemma not_arrows_alt {b k N : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hN : N + 1 = b + k)
    (h : k ^ 2 + 1 ≤ N + 1) : ¬ Arrows N (startStar 3) (altPath b) := by
  intro hA
  -- the vertex `0`, red to the vertex `N` that is now missing, becomes red to `N - 1`
  let ρ : ℕ → ℕ := fun x => if x = 0 then N - 1 else ext (N + 1) k x
  obtain ⟨g, hg⟩ := (hA (redGraph ρ N)).resolve_left (redGraph_noStar _ _)
  let f : ℕ → ℕ := fun i => if hi : i < b then g ⟨i, hi⟩ else
    if (g ⟨0, by omega⟩ : ℕ) = 0 then N - 1 else N
  have hf : ∀ i (hi : i < b), f i = g ⟨i, hi⟩ := fun i hi => dite_eq_left hi
  have hfN : ∀ i, i < b → f i < N := fun i hi => by rw [hf i hi]; exact (g _).2
  have hfb : f b = if f 0 = 0 then N - 1 else N := by
    rw [hf 0 (by omega)]; exact dite_eq_right (lt_irrefl b)
  have hmono : ∀ i j, i < j → j < b → f i < f j := fun i j hij hj => by
    rw [hf i (by omega), hf j hj]; exact g.lt_iff_lt.2 hij
  have hblue : ∀ i j, i < j → j < b → (i + j + 1 = b ∨ i + j = b) → ρ (f i) ≠ f j :=
    fun i j hij hj hs => by
      rw [hf i (by omega), hf j hj]
      refine blue_of_compl (g.lt_iff_lt.2 hij) (hg _ _ ((altPath_adj _ _).2 ?_))
      dsimp only; omega
  have htop : ∀ i, i < b → f i < f b := by
    intro i hi
    have h1 : f i ≤ f (b - 1) := by
      rcases (by omega : i < b - 1 ∨ i = b - 1) with h | h
      · exact (hmono _ _ h (by omega)).le
      · rw [h]
    have h2 := hfN (b - 1) (by omega)
    rw [hfb]
    split_ifs with h0
    · have := hblue 0 (b - 1) (by omega) (by omega) (by omega)
      rw [h0] at this
      have : N - 1 ≠ f (b - 1) := by simpa [ρ] using this
      omega
    · omega
  have hc : Comp (ext (N + 1) k) 0 (f b) b := by
    refine fun_comp b f (fun i j hij hj => ?_) (fun i j hij hj hs => ?_) 0 (Nat.zero_le _)
    · rcases hj.lt_or_eq with h | rfl
      · exact hmono i j hij h
      · exact htop i hij
    · rcases hj.lt_or_eq with hj | rfl
      · have h1 := hblue i j hij hj (by omega)
        have h2 := hfN j hj
        by_cases h0 : f i = 0
        · rw [h0, ext_zero hk]; omega
        · simpa [ρ, h0] using h1
      · obtain rfl : i = 0 := by omega
        rw [hfb]
        split_ifs with h0
        · rw [h0, ext_zero hk]; omega
        · exact fun e => h0 (ext_eq_last hk h (by omega))
  have := lower hk h (by rw [hfb]; split_ifs <;> omega) hc
  omega

/-! ### The theorems -/

lemma arrows_mono {a b N N' : ℕ} {H₁ : SimpleGraph (Fin a)} {H₂ : SimpleGraph (Fin b)}
    (h : N ≤ N') (hA : Arrows N H₁ H₂) : Arrows N' H₁ H₂ := by
  intro R
  let e : Fin N ↪o Fin N' := Fin.castLEOrderEmb h
  rcases hA (R.comap e) with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact .inl ⟨f.trans e, fun u v huv => hf u v huv⟩
  · refine .inr ⟨f.trans e, fun u v huv => ?_⟩
    have := (SimpleGraph.compl_adj _ _ _).1 (hf u v huv)
    exact (SimpleGraph.compl_adj _ _ _).2 ⟨fun h => this.1 (e.injective h), this.2⟩

lemma ordRamsey_eq {a b M : ℕ} {H₁ : SimpleGraph (Fin a)} {H₂ : SimpleGraph (Fin b)}
    (h1 : Arrows (M + 1) H₁ H₂) (h2 : ¬ Arrows M H₁ H₂) : ordRamsey H₁ H₂ = M + 1 := by
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ fun N hN => ?_)
  by_contra hlt
  exact h2 (arrows_mono (by omega) hN)

lemma floor_bounds {b : ℕ} (hb : 1 ≤ b) : 0 < ⌊(1 / 2 : ℝ) + √b⌋₊ ∧
    ⌊(1 / 2 : ℝ) + √b⌋₊ ^ 2 + 1 ≤ b + ⌊(1 / 2 : ℝ) + √b⌋₊ ∧
    b ≤ ⌊(1 / 2 : ℝ) + √b⌋₊ ^ 2 + ⌊(1 / 2 : ℝ) + √b⌋₊ := by
  have h0 : (0 : ℝ) ≤ √b := Real.sqrt_nonneg _
  have hsq : √(b : ℝ) ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  have hb' : (1 : ℝ) ≤ √b := Real.one_le_sqrt.2 (by exact_mod_cast hb)
  have h1 : ((⌊(1 / 2 : ℝ) + √b⌋₊ : ℕ) : ℝ) ≤ 1 / 2 + √b := Nat.floor_le (by positivity)
  have h2 : 1 / 2 + √(b : ℝ) < (⌊(1 / 2 : ℝ) + √b⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have h3 : 0 < ⌊(1 / 2 : ℝ) + √b⌋₊ := Nat.floor_pos.2 (by linarith)
  generalize ⌊(1 / 2 : ℝ) + √b⌋₊ = m at *
  have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h3
  refine ⟨h3, ?_, ?_⟩
  · by_contra hcon
    have : b + m ≤ m ^ 2 := by omega
    have : (b : ℝ) + m ≤ m ^ 2 := by exact_mod_cast this
    nlinarith
  · by_contra hcon
    have : m ^ 2 + m + 1 ≤ b := by omega
    have : (m : ℝ) ^ 2 + m + 1 ≤ b := by exact_mod_cast this
    nlinarith

/-- **Theorem (a).** `R(S₃, P_b^alt) = b + ⌊1/2 + √b⌋` for all `b ≥ 2`. -/
theorem ordRamsey_star_alt (b : ℕ) (hb : 2 ≤ b) :
    ordRamsey (startStar 3) (altPath b) = b + ⌊(1 / 2 : ℝ) + √b⌋₊ := by
  obtain ⟨h1, h2, h3⟩ := floor_bounds (b := b) (by omega)
  generalize ⌊(1 / 2 : ℝ) + √b⌋₊ = k at *
  have h4 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  obtain ⟨M, hM⟩ : ∃ M, b + k = M + 1 := ⟨b + k - 1, by omega⟩
  rw [hM]
  exact ordRamsey_eq (arrows_alt hM.symm (by omega)) (not_arrows_alt hb h1 hM.symm (by omega))

/-- **Theorem (b).** `R(S₃, P_b^ralt) = b + ⌊1/2 + √(b-1)⌋` for all `b ≥ 1`. -/
theorem ordRamsey_star_revAlt (b : ℕ) (hb : 1 ≤ b) :
    ordRamsey (startStar 3) (revAltPath b) = b + ⌊(1 / 2 : ℝ) + √((b : ℝ) - 1)⌋₊ := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc : (((c + 1 : ℕ) : ℝ) - 1) = c := by push_cast; ring
  rw [hc]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : ⌊(1 / 2 : ℝ) + √((0 : ℕ) : ℝ)⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]; norm_num
    rw [this]
    refine ordRamsey_eq (arrows_rev (k := 0) le_rfl rfl (by norm_num)) fun h => ?_
    rcases h ⊥ with ⟨f, -⟩ | ⟨f, -⟩
    · exact (f 0).elim0
    · exact (f 0).elim0
  obtain ⟨h1, h2, h3⟩ := floor_bounds (b := c) hc
  generalize ⌊(1 / 2 : ℝ) + √c⌋₊ = k at *
  have h4 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  obtain ⟨M, hM⟩ : ∃ M, c + 1 + k = M + 1 := ⟨c + k, by omega⟩
  rw [hM]
  exact ordRamsey_eq (arrows_rev hb hM.symm (by omega))
    (not_arrows_rev hb h1 hM.symm (by omega))

/-- **Path form of (a).** For `N ≥ 2`, every colouring of `K_N` without a red `S₃` has a blue
alternating path on `N - ⌊√N⌋` vertices, and this is best possible. -/
theorem alt_path_form (N : ℕ) (hN : 2 ≤ N) :
    Arrows N (startStar 3) (altPath (N - N.sqrt)) ∧
    ¬ Arrows N (startStar 3) (altPath (N - N.sqrt + 1)) := by
  have h1 : N.sqrt ^ 2 ≤ N := Nat.sqrt_le' N
  have h2 : N < (N.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have h3 : 0 < N.sqrt := Nat.sqrt_pos.2 (by omega)
  have h4 : N.sqrt < N := Nat.sqrt_lt_self (by omega)
  exact ⟨arrows_alt (k := N.sqrt) (by omega) (by omega),
    not_arrows_alt (k := N.sqrt) (by omega) h3 (by omega) (by omega)⟩

/-- **Path form of (b).** -/
theorem revAlt_path_form (N : ℕ) (hN : 2 ≤ N) :
    Arrows N (startStar 3) (revAltPath (N - (N - 1).sqrt)) ∧
    ¬ Arrows N (startStar 3) (revAltPath (N - (N - 1).sqrt + 1)) := by
  have h1 : (N - 1).sqrt ^ 2 ≤ N - 1 := Nat.sqrt_le' _
  have h2 : N - 1 < ((N - 1).sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : 0 < (N - 1).sqrt := Nat.sqrt_pos.2 (by omega)
  have h4 : (N - 1).sqrt ≤ N - 1 := Nat.sqrt_le_self _
  exact ⟨arrows_rev (k := (N - 1).sqrt) (by omega) (by omega) (by omega),
    not_arrows_rev (k := (N - 1).sqrt) (by omega) h3 (by omega) (by omega)⟩

end OrdRam

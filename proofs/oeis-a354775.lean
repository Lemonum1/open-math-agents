import OMAStatements.S_oeis_a354775
import Mathlib.Tactic

-- Problem: A354775: Indices where A354169 is the sum of two consecutive powers of 2.
-- Upstream: formal-conjectures statements/oeis-a354775.lean:0 (declaration OMA.S_oeis_a354775.main)
-- Credit: @Lemonum1 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline. Indices n >= 13 split into blocks 12N+1 .. 12N+12, and block N is fed by
the terms of block floor(N/2) that leave the window. A window-state invariant (`State`) tracks
the free bits, and two generic lemmas (`blockA`, `blockB`) describe a block of each of the two
types. The terms a(0..192), the blocks 7..15 and the state at n = 193 are checked by a
greedy checker proved sound (`checkAll_sound`) and run with `decide +kernel`. A strong
induction over blocks then gives: for n >= 193, a(n) = 3 * 2^k exactly when n = 12N+1 with
N = 2^j or 3 * 2^j. The count goes through `Nat.nth` of the explicit increasing enumeration.
The block structure is the atom structure of M. De Vlieger, T. Scheuerle, R. Sigrist,
N. J. A. Sloane and W. Trump, "The Binary Two-Up Sequence" (arXiv:2209.04108, Theorem 4.1).
Everything used is proved here from the definition.
-/



namespace OMA.W354775
open OMA.S_oeis_a354775

/-! ## Part A: basic facts about `prefixList` and `a` -/

lemma prefixList_length : ∀ n, (prefixList n).length = n
  | 0 => rfl
  | n + 1 => by simp [prefixList, prefixList_length n]

lemma prefixList_succ_find (n : ℕ) (h : ∃ m, Admissible (prefixList n) m) :
    prefixList (n + 1) = prefixList n ++ [Nat.find h] := rfl

lemma a_eq_find (n : ℕ) (h : ∃ m, Admissible (prefixList n) m) : a n = Nat.find h := by
  unfold a
  rw [prefixList_succ_find n h, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (by rw [prefixList_length])]
  simp [prefixList_length]

lemma exists_admissible (n : ℕ) : ∃ m, Admissible (prefixList n) m := by
  have hlt : ∀ x ∈ prefixList n, x < 2 ^ (prefixList n).sum := fun x hx =>
    lt_of_le_of_lt (List.le_sum_of_mem hx) Nat.lt_two_pow_self
  refine ⟨2 ^ (prefixList n).sum, fun hm => lt_irrefl _ (hlt _ hm), fun x hx => ?_⟩
  rw [Nat.two_pow_and, Nat.testBit_lt_two_pow (hlt x (List.mem_of_mem_drop hx))]
  simp

lemma prefixList_succ (n : ℕ) : prefixList (n + 1) = prefixList n ++ [a n] := by
  rw [prefixList_succ_find n (exists_admissible n), a_eq_find n (exists_admissible n)]

lemma prefixList_eq : ∀ n, prefixList n = (List.range n).map a
  | 0 => rfl
  | n + 1 => by rw [prefixList_succ, prefixList_eq n, List.range_succ, List.map_append]; rfl

lemma admissible_iff (n m : ℕ) : Admissible (prefixList n) m ↔
    (∀ i < n, a i ≠ m) ∧ (∀ i, (n + 1) / 2 ≤ i → i < n → m &&& a i = 0) := by
  have hd : ∀ x, x ∈ (List.range n).drop ((n + 1) / 2) ↔ (n + 1) / 2 ≤ x ∧ x < n := by
    intro x
    rw [List.range_eq_range', List.drop_range']
    simp only [List.mem_range'_1]
    omega
  rw [Admissible, prefixList_eq, List.length_map, List.length_range, ← List.map_drop]
  simp only [List.mem_map, List.mem_range, hd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi hai => h1 ⟨i, hi, hai⟩, fun i hi1 hi2 => h2 _ ⟨i, ⟨hi1, by omega⟩, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨i, hi, hai⟩ => h1 i hi hai, fun x ⟨i, ⟨hi1, hi2⟩, hx⟩ => hx ▸ h2 i hi1 (by omega)⟩

lemma a_spec (n c : ℕ) : a n = c ↔
    Admissible (prefixList n) c ∧ ∀ m < c, ¬ Admissible (prefixList n) m := by
  rw [a_eq_find n (exists_admissible n), Nat.find_eq_iff]

lemma a_admissible (n : ℕ) : Admissible (prefixList n) (a n) := ((a_spec n (a n)).1 rfl).1

/-- distinct indices give distinct terms -/
lemma a_new {i n : ℕ} (h : i < n) : a i ≠ a n := ((admissible_iff n (a n)).1 (a_admissible n)).1 i h

/-- a term and an earlier term within the window share no bit -/
lemma a_disj {n i : ℕ} (h1 : (n + 1) / 2 ≤ i) (h2 : i < n) : a n &&& a i = 0 :=
  ((admissible_iff n (a n)).1 (a_admissible n)).2 i h1 h2

lemma a_disj_bit {n i b : ℕ} (h1 : (n + 1) / 2 ≤ i) (h2 : i < n) (hb : (a i).testBit b = true) :
    (a n).testBit b = false := by
  have := congrArg (fun x => x.testBit b) (a_disj h1 h2)
  simp only [Nat.testBit_and, Nat.zero_testBit, hb, Bool.and_true] at this
  exact this

/-! ## Part B: the window state and the greedy step -/

/-- The state when `a t` is chosen: every term so far is below `2^Z`, the bits below `Z` are
either free (`F`) or in exactly the window terms, and every `2^b` with `b < Z` and `0` are used. -/
structure State (t Z : ℕ) (F : ℕ → Prop) : Prop where
  lt : ∀ i < t, a i < 2 ^ Z
  cover : ∀ b < Z, ¬ F b → ∃ i, (t + 1) / 2 ≤ i ∧ i < t ∧ (a i).testBit b = true
  free_lt : ∀ b, F b → b < Z
  free : ∀ b, F b → ∀ i, (t + 1) / 2 ≤ i → i < t → (a i).testBit b = false
  pow : ∀ b < Z, ∃ i < t, a i = 2 ^ b
  zero : ∃ i < t, a i = 0

lemma State.congr {t Z : ℕ} {F G : ℕ → Prop} (hS : State t Z F) (h : ∀ b, F b ↔ G b) :
    State t Z G where
  lt := hS.lt
  cover b hb hG := hS.cover b hb (fun hF => hG ((h b).1 hF))
  free_lt b hG := hS.free_lt b ((h b).2 hG)
  free b hG := hS.free b ((h b).2 hG)
  pow := hS.pow
  zero := hS.zero

lemma testBit_false_of_lt {m b : ℕ} (h : m < 2 ^ b) : m.testBit b = false := Nat.testBit_lt_two_pow h

lemma testBit_lt_of_lt {m b Z : ℕ} (hm : m < 2 ^ Z) (hb : m.testBit b = true) : b < Z := by
  by_contra h; push Not at h
  rw [testBit_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos h))] at hb
  exact absurd hb (by simp)

/-- The greedy step: `c` is the next term if it is new, uses only free bits and `Z`, is at most
`2^Z`, and every smaller number made of free bits is already used. -/
theorem greedy {t Z : ℕ} {F : ℕ → Prop} (hS : State t Z F) {c : ℕ} (hcZ : c ≤ 2 ^ Z)
    (hcbits : ∀ b, c.testBit b = true → F b ∨ b = Z) (hcnew : ∀ i < t, a i ≠ c)
    (hmin : ∀ m < c, (∀ b, m.testBit b = true → F b) → ∃ i < t, a i = m) : a t = c := by
  rw [a_spec, admissible_iff]
  refine ⟨⟨hcnew, fun i hi1 hi2 => ?_⟩, fun m hm hadm => ?_⟩
  · apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hc : c.testBit b
    · simp
    · rcases hcbits b hc with hF | rfl
      · rw [hS.free b hF i hi1 hi2]; simp
      · rw [testBit_false_of_lt (hS.lt i hi2)]; simp
  · obtain ⟨hnew, hdisj⟩ := (admissible_iff t m).1 hadm
    obtain ⟨i, hi, rfl⟩ := hmin m hm (fun b hb => by
      by_contra hF
      have hbZ : b < Z := testBit_lt_of_lt (lt_of_lt_of_le hm hcZ) hb
      obtain ⟨i, hi1, hi2, hib⟩ := hS.cover b hbZ hF
      have h2 := congrArg (fun x => x.testBit b) (hdisj i hi1 hi2)
      simp [Nat.testBit_and, hb, hib] at h2)
    exact hnew i hi rfl

/-- The state after choosing `a t = c`. -/
theorem State.step {t Z : ℕ} {F : ℕ → Prop} (hS : State t Z F) (ht : 1 ≤ t) {c Z' : ℕ}
    (hc : a t = c) (hcbits : ∀ b, c.testBit b = true → F b ∨ b = Z)
    (hZ : (c = 2 ^ Z ∧ Z' = Z + 1) ∨ (c < 2 ^ Z ∧ Z' = Z)) :
    State (t + 1) Z' (fun b => (F b ∧ c.testBit b = false) ∨
      (t % 2 = 0 ∧ (a (t / 2)).testBit b = true)) where
  lt i hi := by
    have hZZ : Z ≤ Z' := by rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact lt_of_lt_of_le (hS.lt i hi) (Nat.pow_le_pow_right two_pos hZZ)
    · rw [hc]; rcases hZ with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
      · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · exact h
  cover b hb hF := by
    push Not at hF
    by_cases hcb : c.testBit b = true
    · exact ⟨t, by omega, by omega, by rw [hc]; exact hcb⟩
    · have hbZ : b < Z := by
        rcases hZ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
          · exact h
          · exact absurd Nat.testBit_two_pow_self hcb
        · exact hb
      have hFb : ¬ F b := fun h => absurd (hF.1 h) (by simpa using hcb)
      obtain ⟨i, hi1, hi2, hib⟩ := hS.cover b hbZ hFb
      by_cases hle : (t + 2) / 2 ≤ i
      · exact ⟨i, hle, by omega, hib⟩
      · exfalso
        have hteven : t % 2 = 0 := by omega
        have hit : i = t / 2 := by omega
        exact absurd (hF.2 hteven) (by rw [← hit]; simp [hib])
  free_lt b hb := by
    have hZZ : Z ≤ Z' := by rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    rcases hb with ⟨hF, _⟩ | ⟨_, hrel⟩
    · exact lt_of_lt_of_le (hS.free_lt b hF) hZZ
    · exact lt_of_lt_of_le (testBit_lt_of_lt (hS.lt (t / 2) (by omega)) hrel) hZZ
  free b hb i hi1 hi2 := by
    rcases hb with ⟨hF, hcb⟩ | ⟨hte, hrel⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi2 | rfl
      · exact hS.free b hF i (by omega) hi2
      · rw [hc]; exact hcb
    · exact a_disj_bit (n := i) (i := t / 2) (by omega) (by omega) hrel
  pow b hb := by
    rcases hZ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
      · obtain ⟨i, hi, h⟩ := hS.pow b h; exact ⟨i, by omega, h⟩
      · exact ⟨t, by omega, hc⟩
    · obtain ⟨i, hi, h⟩ := hS.pow b hb; exact ⟨i, by omega, h⟩
  zero := by obtain ⟨i, hi, h⟩ := hS.zero; exact ⟨i, by omega, h⟩


/-! ## Part C: sums of distinct powers of two -/

/-- `sumPows [e₁, …, e_k] = 2^e₁ + … + 2^e_k` -/
def sumPows : List ℕ → ℕ
  | [] => 0
  | e :: l => 2 ^ e + sumPows l

@[simp] lemma sumPows_nil : sumPows [] = 0 := rfl
@[simp] lemma sumPows_cons (e : ℕ) (l : List ℕ) : sumPows (e :: l) = 2 ^ e + sumPows l := rfl

lemma sumPows_lt : ∀ {l : List ℕ} {e : ℕ}, l.Pairwise (· > ·) → (∀ x ∈ l, x < e) →
    sumPows l < 2 ^ e
  | [], e, _, _ => by simp
  | x :: l, e, hl, he => by
    rw [List.pairwise_cons] at hl
    have h1 : sumPows l < 2 ^ x := sumPows_lt hl.2 (fun y hy => hl.1 y hy)
    have h2 : x < e := he x (by simp)
    have h3 : 2 ^ (x + 1) ≤ 2 ^ e := Nat.pow_le_pow_right two_pos h2
    simp only [sumPows_cons]; rw [pow_succ] at h3; omega

lemma testBit_sumPows : ∀ {l : List ℕ}, l.Pairwise (· > ·) → ∀ j,
    (sumPows l).testBit j = decide (j ∈ l)
  | [], _, j => by simp
  | e :: l, hl, j => by
    rw [List.pairwise_cons] at hl
    have hlt : sumPows l < 2 ^ e := sumPows_lt hl.2 (fun y hy => hl.1 y hy)
    have := Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [mul_one] at this
    rw [sumPows_cons, this, Nat.testBit_or, Nat.testBit_two_pow, testBit_sumPows hl.2 j]
    simp only [List.mem_cons]
    by_cases h : e = j <;> simp [h, eq_comm]

/-- a number whose bits all lie in a decreasing list `l` is the sum over a sublist of `l` -/
lemma mem_sublists_sumPows {m : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hm : ∀ b, m.testBit b = true → b ∈ l) : ∃ s ∈ l.sublists, m = sumPows s := by
  refine ⟨l.filter (fun b => m.testBit b), List.mem_sublists.2 List.filter_sublist, ?_⟩
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_sumPows (hl.filter _)]
  simp only [List.mem_filter]
  by_cases h : m.testBit j = true
  · simp [h, hm j h]
  · simp at h; simp [h]

lemma testBit_pow_add_pow {x y : ℕ} (h : x ≠ y) (j : ℕ) :
    (2 ^ x + 2 ^ y).testBit j = (decide (j = x) || decide (j = y)) := by
  rcases lt_or_gt_of_ne h with h | h
  · have := testBit_sumPows (l := [y, x]) (by simp [h]) j
    simp only [sumPows_cons, sumPows_nil, add_zero] at this
    rw [add_comm, this]; simp [or_comm]
  · have := testBit_sumPows (l := [x, y]) (by simp [h]) j
    simp only [sumPows_cons, sumPows_nil, add_zero] at this
    rw [this]; simp

lemma pow_add_pow_inj {x y z : ℕ} (h : 2 ^ x + 2 ^ z = 2 ^ y + 2 ^ z) : x = y := by
  have := Nat.pow_right_injective (le_refl 2) (by omega : 2 ^ x = 2 ^ y); exact this

/-- `2^x + 2^y` (with `x < y`) is a sum of two consecutive powers iff `y = x + 1` -/
lemma isConsec_pair {x y : ℕ} (h : x < y) :
    (∃ k, 2 ^ x + 2 ^ y = 2 ^ k + 2 ^ (k + 1)) ↔ y = x + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hx := congrArg (fun m => m.testBit x) hk
    have hy := congrArg (fun m => m.testBit y) hk
    simp only [testBit_pow_add_pow (ne_of_lt h), testBit_pow_add_pow (show k ≠ k + 1 by omega)]
      at hx hy
    simp at hx hy; omega
  · rintro rfl; exact ⟨x, rfl⟩

lemma not_isConsec_pow (z : ℕ) : ¬ ∃ k, 2 ^ z = 2 ^ k + 2 ^ (k + 1) := by
  rintro ⟨k, hk⟩
  have h1 := congrArg (fun m => m.testBit k) hk
  have h2 := congrArg (fun m => m.testBit (k + 1)) hk
  simp only [Nat.testBit_two_pow, testBit_pow_add_pow (show k ≠ k + 1 by omega)] at h1 h2
  simp at h1 h2; omega

/-! ## Part D: fresh bits and unused pairs -/

/-- `b` enters at time `t`: `a t = 2^b` and every earlier term is below `2^b`. -/
def Fresh (b t : ℕ) : Prop := a t = 2 ^ b ∧ ∀ i < t, a i < 2 ^ b

lemma Fresh.bit_lt {b t i : ℕ} (h : Fresh b t) (hi : i < t) {j : ℕ} (hj : (a i).testBit j = true) :
    j < b := testBit_lt_of_lt (h.2 i hi) hj

/-- A pair containing a bit that entered at `k` and was not used between `2k` and `t` is new. -/
lemma unused_virgin {b k t g : ℕ} (hF : Fresh b k) (hgb : g ≠ b)
    (hgap : ∀ i, 2 * k < i → i < t → (a i).testBit b = false) :
    ∀ i < t, a i ≠ 2 ^ g + 2 ^ b := by
  intro i hi hai
  have hb : (a i).testBit b = true := by rw [hai, testBit_pow_add_pow hgb]; simp
  rcases lt_trichotomy i k with h | rfl | h
  · rw [testBit_false_of_lt (hF.2 i h)] at hb; exact absurd hb (by simp)
  · rw [hF.1] at hai; have : 0 < 2 ^ g := by positivity
    omega
  · by_cases h2 : i ≤ 2 * k
    · have hk : (a k).testBit b = true := by rw [hF.1]; exact Nat.testBit_two_pow_self
      rw [a_disj_bit (n := i) (i := k) (by omega) h hk] at hb; exact absurd hb (by simp)
    · rw [hgap i (by omega) hi] at hb; exact absurd hb (by simp)

/-- A pair containing the high bit `v` of a pair made at `2k+1` from the fresh bit of `a k`,
released at once, is new unless it is that very pair. -/
lemma unused_once {v k u w : ℕ} (hF : Fresh v k) (hj : a (2 * k + 1) = 2 ^ u + 2 ^ v)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) : ∀ i < 2 * (2 * k + 1) + 1, a i ≠ 2 ^ w + 2 ^ v := by
  intro i hi hai
  have hb : (a i).testBit v = true := by rw [hai, testBit_pow_add_pow hwv]; simp
  rcases lt_trichotomy i k with h | rfl | h
  · rw [testBit_false_of_lt (hF.2 i h)] at hb; exact absurd hb (by simp)
  · rw [hF.1] at hai; have : 0 < 2 ^ w := by positivity
    omega
  · rcases lt_trichotomy i (2 * k + 1) with h2 | rfl | h2
    · have hk : (a k).testBit v = true := by rw [hF.1]; exact Nat.testBit_two_pow_self
      rw [a_disj_bit (n := i) (i := k) (by omega) h hk] at hb; exact absurd hb (by simp)
    · rw [hj] at hai; exact hwu (pow_add_pow_inj hai.symm)
    · have hk : (a (2 * k + 1)).testBit v = true := by
        rw [hj, testBit_pow_add_pow huv]; simp
      rw [a_disj_bit (n := i) (i := 2 * k + 1) (by omega) h2 hk] at hb; exact absurd hb (by simp)


/-! ## Part E: greedy steps with an explicit decreasing list of free bits -/

theorem greedyL {t Z : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·)) (hS : State t Z (· ∈ l))
    {c : ℕ} (hcZ : c ≤ 2 ^ Z) (hcbits : ∀ b, c.testBit b = true → b ∈ l ∨ b = Z)
    (hcnew : ∀ i < t, a i ≠ c)
    (hmin : ∀ s ∈ l.sublists, sumPows s < c → ∃ i < t, a i = sumPows s) : a t = c :=
  greedy hS hcZ hcbits hcnew (fun m hm hbits => by
    obtain ⟨s, hs, rfl⟩ := mem_sublists_sumPows hl hbits
    exact hmin s hs hm)

lemma used_short {t Z : ℕ} {l : List ℕ} (hS : State t Z (· ∈ l)) {s : List ℕ}
    (hs : s ∈ l.sublists) (h : s.length < 2) : ∃ i < t, a i = sumPows s := by
  match s, h with
  | [], _ => obtain ⟨i, hi, h⟩ := hS.zero; exact ⟨i, hi, h⟩
  | [x], _ =>
    have hx : x ∈ l := (List.mem_sublists.1 hs).subset (by simp)
    obtain ⟨i, hi, h⟩ := hS.pow x (hS.free_lt x hx)
    exact ⟨i, hi, by simp [h]⟩

theorem fresh_step {t Z : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·)) (hS : State t Z (· ∈ l))
    (ht : 1 ≤ t) (hall : ∀ s ∈ l.sublists, 2 ≤ s.length → ∃ i < t, a i = sumPows s)
    {rel : ℕ → Prop} (hrel : ∀ b, (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ rel b)
    {l' : List ℕ} (hl' : ∀ b, (b ∈ l ∨ rel b) ↔ b ∈ l') {t' Z' : ℕ} (ht' : t + 1 = t')
    (hZ' : Z + 1 = Z') : Fresh Z t ∧ State t' Z' (· ∈ l') := by
  subst ht' hZ'
  have hat : a t = 2 ^ Z := by
    apply greedyL hl hS le_rfl
    · intro b hb; right; rw [Nat.testBit_two_pow] at hb; simpa [eq_comm] using hb
    · intro i hi h; exact absurd (hS.lt i hi) (by rw [h]; exact lt_irrefl _)
    · intro s hs _
      by_cases h2 : s.length < 2
      · exact used_short hS hs h2
      · exact hall s hs (by omega)
  refine ⟨⟨hat, hS.lt⟩, ?_⟩
  refine (hS.step ht hat (fun b hb => Or.inr ?_) (Or.inl ⟨rfl, rfl⟩)).congr (fun b => ?_)
  · rw [Nat.testBit_two_pow] at hb; simpa [eq_comm] using hb
  · rw [← hl', ← hrel b, Nat.testBit_two_pow]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · refine Or.inl ⟨h1, ?_⟩
        have := hS.free_lt b h1; simp; omega
      · exact Or.inr h2

theorem pair_step {t Z : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·)) (hS : State t Z (· ∈ l))
    (ht : 1 ≤ t) {x y : ℕ} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l)
    (hnew : ∀ i < t, a i ≠ 2 ^ x + 2 ^ y)
    (hmin : ∀ s ∈ l.sublists, 2 ≤ s.length → sumPows s < 2 ^ x + 2 ^ y →
      ∃ i < t, a i = sumPows s)
    {rel : ℕ → Prop} (hrel : ∀ b, (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ rel b)
    {l' : List ℕ} (hl' : ∀ b, ((b ∈ l ∧ b ≠ x ∧ b ≠ y) ∨ rel b) ↔ b ∈ l') {t' : ℕ}
    (ht' : t + 1 = t') : a t = 2 ^ x + 2 ^ y ∧ State t' Z (· ∈ l') := by
  subst ht'
  have hxZ := hS.free_lt x hx
  have hyZ := hS.free_lt y hy
  have hlt : 2 ^ x + 2 ^ y < 2 ^ Z := by
    rcases lt_or_gt_of_ne hxy with h | h
    · have := sumPows_lt (l := [y, x]) (e := Z) (by simp [h]) (by simp [hxZ, hyZ])
      simp at this; omega
    · have := sumPows_lt (l := [x, y]) (e := Z) (by simp [h]) (by simp [hxZ, hyZ])
      simp at this; omega
  have hbits : ∀ b, (2 ^ x + 2 ^ y).testBit b = true → b ∈ l ∨ b = Z := by
    intro b hb; left; rw [testBit_pow_add_pow hxy] at hb
    simp at hb; rcases hb with rfl | rfl
    exacts [hx, hy]
  have hat : a t = 2 ^ x + 2 ^ y := by
    apply greedyL hl hS hlt.le hbits hnew
    intro s hs hslt
    by_cases h2 : s.length < 2
    · exact used_short hS hs h2
    · exact hmin s hs (by omega) hslt
  refine ⟨hat, (hS.step ht hat hbits (Or.inr ⟨hlt, rfl⟩)).congr (fun b => ?_)⟩
  rw [← hl', ← hrel b, testBit_pow_add_pow hxy]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]

lemma rel_odd {t : ℕ} (ht : t % 2 = 1) (b : ℕ) :
    (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ False := by
  constructor
  · rintro ⟨h, _⟩; omega
  · intro h; exact h.elim

lemma rel_even {t k : ℕ} (ht : t = 2 * k) (b : ℕ) :
    (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ (a k).testBit b = true := by
  subst ht; rw [show 2 * k / 2 = k by omega]; simp

lemma rel_even_pow {t k w : ℕ} (ht : t = 2 * k) (hk : a k = 2 ^ w) (b : ℕ) :
    (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ b = w := by
  rw [rel_even ht, hk, Nat.testBit_two_pow]; simp [eq_comm]

lemma rel_even_pair {t k u v : ℕ} (ht : t = 2 * k) (hk : a k = 2 ^ u + 2 ^ v) (huv : u ≠ v)
    (b : ℕ) : (t % 2 = 0 ∧ (a (t / 2)).testBit b = true) ↔ (b = u ∨ b = v) := by
  rw [rel_even ht, hk, testBit_pow_add_pow huv]; simp

lemma pow_lt_pow_of_lt {x y : ℕ} (h : x < y) : 2 ^ x < 2 ^ y :=
  Nat.pow_lt_pow_right (by norm_num) h


/-! ## Part F: one block of twelve terms, input pattern A = [F, P, F, F, F, P] -/

theorem blockA (N g u1 v1 u2 v2 : ℕ) (hN : 1 ≤ N)
    (hS : State (12*N+1) (8*N+2) (· ∈ [4*N+1, g])) (hg : g < 4*N+1)
    (h0 : Fresh (4*N+1) (6*N))
    (h1 : a (6*N+1) = 2^u1 + 2^v1) (hu1 : u1 < v1)
    (h2 : Fresh (4*N+2) (6*N+2)) (h3 : Fresh (4*N+3) (6*N+3)) (h4 : Fresh (4*N+4) (6*N+4))
    (h5 : a (6*N+5) = 2^u2 + 2^v2) (hu2 : u2 < v2) (h6 : Fresh (4*N+5) (6*N+6)) :
    a (12*N+1) = 2^g + 2^(4*N+1) ∧ Fresh (8*N+2) (12*N+2) ∧ Fresh (8*N+3) (12*N+3) ∧
    Fresh (8*N+4) (12*N+4) ∧ a (12*N+5) = 2^u1 + 2^(4*N+2) ∧ Fresh (8*N+5) (12*N+6) ∧
    a (12*N+7) = 2^v1 + 2^(4*N+3) ∧ Fresh (8*N+6) (12*N+8) ∧ Fresh (8*N+7) (12*N+9) ∧
    Fresh (8*N+8) (12*N+10) ∧ a (12*N+11) = 2^u2 + 2^(4*N+4) ∧ Fresh (8*N+9) (12*N+12) ∧
    v1 < 4*N+2 ∧ v2 < 4*N+3 ∧ State (12*N+13) (8*N+10) (· ∈ [4*N+5, v2]) := by
  have hv1 : v1 < 4*N+2 := h2.bit_lt (i := 6*N+1) (by omega)
    (by rw [h1, testBit_pow_add_pow (by omega)]; simp)
  have hv2a : v2 < 4*N+5 := h6.bit_lt (i := 6*N+5) (by omega)
    (by rw [h5, testBit_pow_add_pow (by omega)]; simp)
  have hv2b : v2 ≠ 4*N+3 := fun h => by
    have := a_disj_bit (n := 6*N+5) (i := 6*N+3) (b := v2) (by omega) (by omega)
      (by rw [h3.1, h]; exact Nat.testBit_two_pow_self)
    rw [h5, testBit_pow_add_pow (by omega)] at this; simp at this
  have hv2c : v2 ≠ 4*N+4 := fun h => by
    have := a_disj_bit (n := 6*N+5) (i := 6*N+4) (b := v2) (by omega) (by omega)
      (by rw [h4.1, h]; exact Nat.testBit_two_pow_self)
    rw [h5, testBit_pow_add_pow (by omega)] at this; simp at this
  have hv2 : v2 < 4*N+3 := by omega
  have p1 : 2^u1 < 2^v1 := pow_lt_pow_of_lt hu1
  have p2 : 2^u2 < 2^v2 := pow_lt_pow_of_lt hu2
  have q1 : 0 < 2^v1 := by positivity
  have q2 : 0 < 2^v2 := by positivity
  have used1 : ∀ t, 6*N+1 < t → ∃ i < t, a i = sumPows [v1, u1] :=
    fun t ht => ⟨6*N+1, ht, by rw [h1]; simp; ring⟩
  have used5 : ∀ t, 6*N+5 < t → ∃ i < t, a i = sumPows [v2, u2] :=
    fun t ht => ⟨6*N+5, ht, by rw [h5]; simp; ring⟩
  -- r = 0
  obtain ⟨e0, S1⟩ := pair_step (t := 12*N+1) (t' := 12*N+2) (l := [4*N+1, g]) (by simp <;> omega) hS (by omega)
    (x := g) (y := 4*N+1) (by omega) (by simp) (by simp)
    (unused_virgin h0 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 hlt <;> omega)
    (rel_odd (by omega)) (l' := []) (by intro b; simp <;> omega) (by omega)
  -- r = 1
  obtain ⟨f1, S2⟩ := fresh_step (t := 12*N+2) (t' := 12*N+3) (Z' := 8*N+3) (l := []) (by simp) S1 (by omega)
    (by intro s hs h2; simp [List.sublists] at hs; subst hs; simp at h2)
    (rel_even_pair (k := 6*N+1) (by omega) h1 (by omega)) (l' := [v1, u1])
    (by intro b; simp <;> omega) (by omega) (by omega)
  -- r = 2
  obtain ⟨f2, S3⟩ := fresh_step (t := 12*N+3) (t' := 12*N+4) (Z' := 8*N+4) (l := [v1, u1]) (by simp <;> omega) S2 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 <;> exact used1 _ (by omega))
    (rel_odd (by omega)) (l' := [v1, u1]) (by intro b; simp) (by omega) (by omega)
  -- r = 3
  obtain ⟨f3, S4⟩ := fresh_step (t := 12*N+4) (t' := 12*N+5) (Z' := 8*N+5) (l := [v1, u1]) (by simp <;> omega) S3 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 <;> exact used1 _ (by omega))
    (rel_even_pow (k := 6*N+2) (by omega) h2.1) (l' := [4*N+2, v1, u1])
    (by intro b; simp <;> omega) (by omega) (by omega)
  -- r = 4
  obtain ⟨e4, S5⟩ := pair_step (t := 12*N+5) (t' := 12*N+6) (l := [4*N+2, v1, u1]) (by simp <;> omega) S4
    (by omega) (x := u1) (y := 4*N+2) (by omega) (by simp) (by simp)
    (unused_virgin h2 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2 hlt <;>
        first | omega | exact used1 _ (by omega))
    (rel_odd (by omega)) (l' := [v1]) (by intro b; simp <;> omega) (by omega)
  -- r = 5
  obtain ⟨f5, S6⟩ := fresh_step (t := 12*N+6) (t' := 12*N+7) (Z' := 8*N+6) (l := [v1]) (by simp) S5 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pow (k := 6*N+3) (by omega) h3.1) (l' := [4*N+3, v1])
    (by intro b; simp <;> omega) (by omega) (by omega)
  -- r = 6
  obtain ⟨e6, S7⟩ := pair_step (t := 12*N+7) (t' := 12*N+8) (l := [4*N+3, v1]) (by simp <;> omega) S6 (by omega)
    (x := v1) (y := 4*N+3) (by omega) (by simp) (by simp)
    (unused_virgin h3 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 hlt <;> omega)
    (rel_odd (by omega)) (l' := []) (by intro b; simp <;> omega) (by omega)
  -- r = 7
  obtain ⟨f7, S8⟩ := fresh_step (t := 12*N+8) (t' := 12*N+9) (Z' := 8*N+7) (l := []) (by simp) S7 (by omega)
    (by intro s hs h2; simp [List.sublists] at hs; subst hs; simp at h2)
    (rel_even_pow (k := 6*N+4) (by omega) h4.1) (l' := [4*N+4])
    (by intro b; simp) (by omega) (by omega)
  -- r = 8
  obtain ⟨f8, S9⟩ := fresh_step (t := 12*N+9) (t' := 12*N+10) (Z' := 8*N+8) (l := [4*N+4]) (by simp) S8 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_odd (by omega)) (l' := [4*N+4]) (by intro b; simp) (by omega) (by omega)
  -- r = 9
  obtain ⟨f9, S10⟩ := fresh_step (t := 12*N+10) (t' := 12*N+11) (Z' := 8*N+9) (l := [4*N+4]) (by simp) S9 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pair (k := 6*N+5) (by omega) h5 (by omega)) (l' := [4*N+4, v2, u2])
    (by intro b; simp <;> omega) (by omega) (by omega)
  -- r = 10
  obtain ⟨e10, S11⟩ := pair_step (t := 12*N+11) (t' := 12*N+12) (l := [4*N+4, v2, u2]) (by simp <;> omega) S10
    (by omega) (x := u2) (y := 4*N+4) (by omega) (by simp) (by simp)
    (unused_virgin h4 (by omega) (fun i hi1 hi2 => by
      obtain rfl | rfl : i = 12*N+9 ∨ i = 12*N+10 := by omega
      · rw [f8.1, Nat.testBit_two_pow]; simp; omega
      · rw [f9.1, Nat.testBit_two_pow]; simp; omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2 hlt <;>
        first | omega | exact used5 _ (by omega))
    (rel_odd (by omega)) (l' := [v2]) (by intro b; simp <;> omega) (by omega)
  -- r = 11
  obtain ⟨f11, S12⟩ := fresh_step (t := 12*N+12) (t' := 12*N+13) (Z' := 8*N+10) (l := [v2]) (by simp) S11 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pow (k := 6*N+6) (by omega) h6.1) (l' := [4*N+5, v2])
    (by intro b; simp <;> omega) (by omega) (by omega)
  exact ⟨e0, f1, f2, f3, e4, f5, e6, f7, f8, f9, e10, f11, hv1, hv2, S12⟩


/-! ## Part G: one block, input pattern B = [F, P, F, P, F, F] (the XU blocks) -/

theorem blockB (N g u1 v1 u2 v2 k : ℕ) (hN : 1 ≤ N)
    (hS : State (12*N+1) (8*N+2) (· ∈ [4*N+1, g])) (hg : g < 4*N+1)
    (h0 : Fresh (4*N+1) (6*N))
    (h1 : a (6*N+1) = 2^u1 + 2^v1) (hu1 : u1 < v1)
    (h2 : Fresh (4*N+2) (6*N+2))
    (h3 : a (6*N+3) = 2^u2 + 2^v2) (hu2v1 : u2 < v1) (hv1v2 : v1 < v2)
    (hchain : ∃ i < 12*N+7, a i = 2^v1 + 2^u2)
    (honce : Fresh v2 k) (hk : 2*k+1 = 6*N+3)
    (h4 : Fresh (4*N+3) (6*N+4)) (h5 : Fresh (4*N+4) (6*N+5)) (h6 : Fresh (4*N+5) (6*N+6)) :
    a (12*N+1) = 2^g + 2^(4*N+1) ∧ Fresh (8*N+2) (12*N+2) ∧ Fresh (8*N+3) (12*N+3) ∧
    Fresh (8*N+4) (12*N+4) ∧ a (12*N+5) = 2^u1 + 2^(4*N+2) ∧ Fresh (8*N+5) (12*N+6) ∧
    a (12*N+7) = 2^v1 + 2^v2 ∧ Fresh (8*N+6) (12*N+8) ∧ a (12*N+9) = 2^u2 + 2^(4*N+3) ∧
    Fresh (8*N+7) (12*N+10) ∧ Fresh (8*N+8) (12*N+11) ∧ Fresh (8*N+9) (12*N+12) ∧
    v1 < 4*N+2 ∧ v2 < 4*N+3 ∧ State (12*N+13) (8*N+10) (· ∈ [4*N+5, 4*N+4]) := by
  have hv1 : v1 < 4*N+2 := h2.bit_lt (i := 6*N+1) (by omega)
    (by rw [h1, testBit_pow_add_pow (by omega)]; simp)
  have hv2 : v2 < 4*N+3 := h4.bit_lt (i := 6*N+3) (by omega)
    (by rw [h3, testBit_pow_add_pow (by omega)]; simp)
  have p1 : 2^u1 < 2^v1 := pow_lt_pow_of_lt hu1
  have p2 : 2^u2 < 2^v1 := pow_lt_pow_of_lt hu2v1
  have q1 : 0 < 2^v1 := by positivity
  have q2 : 0 < 2^u2 := by positivity
  have used1 : ∀ t, 6*N+1 < t → ∃ i < t, a i = sumPows [v1, u1] :=
    fun t ht => ⟨6*N+1, ht, by rw [h1]; simp; ring⟩
  -- r = 0
  obtain ⟨e0, S1⟩ := pair_step (t := 12*N+1) (t' := 12*N+2) (l := [4*N+1, g]) (by simp; omega)
    hS (by omega) (x := g) (y := 4*N+1) (by omega) (by simp) (by simp)
    (unused_virgin h0 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 hlt <;> omega)
    (rel_odd (by omega)) (l' := []) (by intro b; simp; omega) (by omega)
  -- r = 1
  obtain ⟨f1, S2⟩ := fresh_step (t := 12*N+2) (t' := 12*N+3) (Z' := 8*N+3) (l := []) (by simp)
    S1 (by omega) (by intro s hs h2; simp [List.sublists] at hs; subst hs; simp at h2)
    (rel_even_pair (k := 6*N+1) (by omega) h1 (by omega)) (l' := [v1, u1])
    (by intro b; simp; omega) (by omega) (by omega)
  -- r = 2
  obtain ⟨f2, S3⟩ := fresh_step (t := 12*N+3) (t' := 12*N+4) (Z' := 8*N+4) (l := [v1, u1])
    (by simp; omega) S2 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 <;> exact used1 _ (by omega))
    (rel_odd (by omega)) (l' := [v1, u1]) (by intro b; simp) (by omega) (by omega)
  -- r = 3
  obtain ⟨f3, S4⟩ := fresh_step (t := 12*N+4) (t' := 12*N+5) (Z' := 8*N+5) (l := [v1, u1])
    (by simp; omega) S3 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 <;> exact used1 _ (by omega))
    (rel_even_pow (k := 6*N+2) (by omega) h2.1) (l' := [4*N+2, v1, u1])
    (by intro b; simp; omega) (by omega) (by omega)
  -- r = 4
  obtain ⟨e4, S5⟩ := pair_step (t := 12*N+5) (t' := 12*N+6) (l := [4*N+2, v1, u1])
    (by simp; omega) S4 (by omega) (x := u1) (y := 4*N+2) (by omega) (by simp) (by simp)
    (unused_virgin h2 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2 hlt <;>
        first | omega | exact used1 _ (by omega))
    (rel_odd (by omega)) (l' := [v1]) (by intro b; simp; omega) (by omega)
  -- r = 5
  obtain ⟨f5, S6⟩ := fresh_step (t := 12*N+6) (t' := 12*N+7) (Z' := 8*N+6) (l := [v1]) (by simp)
    S5 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pair (k := 6*N+3) (by omega) h3 (by omega)) (l' := [v2, v1, u2])
    (by intro b; simp; omega) (by omega) (by omega)
  -- r = 6 : the chain step
  obtain ⟨e6, S7⟩ := pair_step (t := 12*N+7) (t' := 12*N+8) (l := [v2, v1, u2]) (by simp; omega)
    S6 (by omega) (x := v1) (y := v2) (by omega) (by simp) (by simp)
    (fun i hi => unused_once honce (by rw [hk]; exact h3) (by omega) (by omega) (by omega) i
      (by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2 hlt <;>
        first
        | omega
        | (refine ⟨6*N+3, by omega, ?_⟩; rw [h3]; simp only [sumPows_cons, sumPows_nil, add_zero]
           ring1)
        | (obtain ⟨i, hi, hai⟩ := hchain
           refine ⟨i, hi, ?_⟩; rw [hai]; simp only [sumPows_cons, sumPows_nil, add_zero]))
    (rel_odd (by omega)) (l' := [u2]) (by intro b; simp; omega) (by omega)
  -- r = 7
  obtain ⟨f7, S8⟩ := fresh_step (t := 12*N+8) (t' := 12*N+9) (Z' := 8*N+7) (l := [u2]) (by simp)
    S7 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pow (k := 6*N+4) (by omega) h4.1) (l' := [4*N+3, u2])
    (by intro b; simp; omega) (by omega) (by omega)
  -- r = 8
  obtain ⟨e8, S9⟩ := pair_step (t := 12*N+9) (t' := 12*N+10) (l := [4*N+3, u2]) (by simp; omega)
    S8 (by omega) (x := u2) (y := 4*N+3) (by omega) (by simp) (by simp)
    (unused_virgin h4 (by omega) (fun i hi1 hi2 => by omega))
    (by
      intro s hs h2 hlt; simp [List.sublists] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp at h2 hlt <;> omega)
    (rel_odd (by omega)) (l' := []) (by intro b; simp; omega) (by omega)
  -- r = 9
  obtain ⟨f9, S10⟩ := fresh_step (t := 12*N+10) (t' := 12*N+11) (Z' := 8*N+8) (l := []) (by simp)
    S9 (by omega) (by intro s hs h2; simp [List.sublists] at hs; subst hs; simp at h2)
    (rel_even_pow (k := 6*N+5) (by omega) h5.1) (l' := [4*N+4])
    (by intro b; simp) (by omega) (by omega)
  -- r = 10
  obtain ⟨f10, S11⟩ := fresh_step (t := 12*N+11) (t' := 12*N+12) (Z' := 8*N+9) (l := [4*N+4])
    (by simp) S10 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_odd (by omega)) (l' := [4*N+4]) (by intro b; simp) (by omega) (by omega)
  -- r = 11
  obtain ⟨f11, S12⟩ := fresh_step (t := 12*N+12) (t' := 12*N+13) (Z' := 8*N+10) (l := [4*N+4])
    (by simp) S11 (by omega)
    (by
      intro s hs h2; simp [List.sublists] at hs
      rcases hs with rfl | rfl <;> simp at h2)
    (rel_even_pow (k := 6*N+6) (by omega) h6.1) (l' := [4*N+5, 4*N+4])
    (by intro b; simp; omega) (by omega) (by omega)
  exact ⟨e0, f1, f2, f3, e4, f5, e6, f7, e8, f9, f10, f11, hv1, hv2, S12⟩


/-! ## Part H: a verified checker for the first terms -/

def orAll : List ℕ → ℕ
  | [] => 0
  | x :: l => x ||| orAll l

lemma testBit_orAll : ∀ (l : List ℕ) (b : ℕ),
    (orAll l).testBit b = true ↔ ∃ x ∈ l, x.testBit b = true
  | [], b => by simp [orAll]
  | x :: l, b => by simp [orAll, Nat.testBit_or, testBit_orAll l b]

/-- the bits below `Z` that are clear in `W`, in decreasing order -/
def freeBits (W : ℕ) : ℕ → List ℕ
  | 0 => []
  | Z + 1 => if W.testBit Z then freeBits W Z else Z :: freeBits W Z

lemma mem_freeBits (W : ℕ) : ∀ (Z b : ℕ), b ∈ freeBits W Z ↔ b < Z ∧ W.testBit b = false
  | 0, b => by simp [freeBits]
  | Z + 1, b => by
    have ih := mem_freeBits W Z b
    by_cases h : W.testBit Z = true
    · simp only [freeBits, h, if_true, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
        · exact h1
        · rw [h] at h2; exact absurd h2 (by simp)
    · simp only [freeBits, h, if_false, List.mem_cons, ih, Bool.false_eq_true]
      simp only [Bool.not_eq_true] at h
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl rfl

lemma freeBits_pairwise (W : ℕ) : ∀ Z, (freeBits W Z).Pairwise (· > ·)
  | 0 => by simp [freeBits]
  | Z + 1 => by
    unfold freeBits
    split
    · exact freeBits_pairwise W Z
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => ((mem_freeBits W Z b).1 hb).1, freeBits_pairwise W Z⟩

/-- `c` is the greedy choice after the list `l` -/
def stepOK (l : List ℕ) (c : ℕ) : Bool :=
  !(l.contains c) && (c &&& orAll (l.drop ((l.length + 1) / 2)) == 0) &&
    (freeBits (orAll (l.drop ((l.length + 1) / 2))) (Nat.log2 c + 1)).sublists.all
      (fun s => decide (c ≤ sumPows s) || l.contains (sumPows s))

theorem stepOK_sound {n c : ℕ} (h : stepOK (prefixList n) c = true) : a n = c := by
  set l := prefixList n with hl
  set W := orAll (l.drop ((l.length + 1) / 2)) with hW
  simp only [stepOK, ← hW, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := h
  have hc1' : c ∉ l := by simpa using hc1
  have hwin : ∀ x ∈ l.drop ((l.length + 1) / 2), ∀ b, x.testBit b = true → W.testBit b = true :=
    fun x hx b hb => (testBit_orAll _ b).2 ⟨x, hx, hb⟩
  rw [a_spec]
  refine ⟨⟨hc1', fun x hx => ?_⟩, fun m hm hadm => ?_⟩
  · apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hxb : x.testBit b
    · simp
    · have h1 := congrArg (fun y => y.testBit b) hc2
      simp only [Nat.testBit_and, hwin x hx b hxb, Nat.zero_testBit, Bool.and_true] at h1
      simp [h1]
  · obtain ⟨hm1, hm2⟩ := hadm
    have hcl : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    have hbits : ∀ b, m.testBit b = true → b ∈ freeBits W (Nat.log2 c + 1) := by
      intro b hb
      rw [mem_freeBits]
      refine ⟨testBit_lt_of_lt (lt_trans hm hcl) hb, ?_⟩
      cases hWb : W.testBit b
      · rfl
      · obtain ⟨x, hx, hxb⟩ := (testBit_orAll _ b).1 hWb
        have h1 := congrArg (fun y => y.testBit b) (hm2 x hx)
        simp [Nat.testBit_and, hb, hxb] at h1
    obtain ⟨s, hs, rfl⟩ := mem_sublists_sumPows (freeBits_pairwise W _) hbits
    rcases hc3 s hs with h | h
    · omega
    · exact hm1 h

def checkAll (L : List ℕ) : Bool :=
  (List.range L.length).all (fun n => stepOK (L.take n) (L.getD n 0))

theorem checkAll_sound {L : List ℕ} (h : checkAll L = true) :
    ∀ n ≤ L.length, prefixList n = L.take n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := checkAll_sound h n (by omega)
    have hs : stepOK (L.take n) (L.getD n 0) = true := by
      simp only [checkAll, List.all_eq_true, List.mem_range] at h; exact h n (by omega)
    rw [← ih] at hs
    rw [prefixList_succ, stepOK_sound hs, ih, List.take_add_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp

theorem a_of_checkAll {L : List ℕ} (h : checkAll L = true) {n : ℕ} (hn : n < L.length) :
    a n = L.getD n 0 := by
  unfold a
  rw [checkAll_sound h (n + 1) hn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take]
  simp [show n < n + 1 by omega]

/-- the first 193 terms -/
def L193 : List ℕ := [0, 1, 2, 4, 8, 3, 16, 32, 64, 12, 128, 256, 512, 17, 1024, 34, 2048, 4096, 8192, 68, 16384, 136, 32768, 65536, 131072, 768, 262144, 524288, 1048576, 1025, 2097152, 18, 4194304, 2080, 8388608, 16777216, 33554432, 12288, 67108864, 134217728, 268435456, 16388, 536870912, 72, 1073741824, 32896, 2147483648, 4294967296, 8589934592, 196608, 17179869184, 34359738368, 68719476736, 262400, 137438953472, 524800, 274877906944, 549755813888, 1099511627776, 1048577, 2199023255552, 2098176, 4398046511104, 8796093022208, 17592186044416, 4194306, 35184372088832, 48, 70368744177664, 8390656, 140737488355328, 281474976710656, 562949953421312, 50331648, 1125899906842624, 2251799813685248, 4503599627370496, 67112960, 9007199254740992, 134225920, 18014398509481984, 36028797018963968, 72057594037927936, 268435460, 144115188075855872, 536887296, 288230376151711744, 576460752303423488, 1152921504606846976, 1073741832, 2305843009213693952, 192, 4611686018427387904, 2147516416, 9223372036854775808, 18446744073709551616, 36893488147419103232, 12884901888, 73786976294838206464, 147573952589676412928, 295147905179352825856, 17179934720, 590295810358705651712, 34359869440, 1180591620717411303424, 2361183241434822606848, 4722366482869645213696, 68719476992, 9444732965739290427392, 137439215616, 18889465931478580854784, 37778931862957161709568, 75557863725914323419136, 274877907456, 151115727451828646838272, 549756338176, 302231454903657293676544, 604462909807314587353088, 1208925819614629174706176, 1099511627777, 2417851639229258349412352, 2199024304128, 4835703278458516698824704, 9671406556917033397649408, 19342813113834066795298816, 4398046512128, 38685626227668133590597632, 8796095119360, 77371252455336267181195264, 154742504910672534362390528, 309485009821345068724781056, 17592186044418, 618970019642690137449562112, 35184376283136, 1237940039285380274899124224, 2475880078570760549798248448, 4951760157141521099596496896, 70368744177680, 9903520314283042199192993792, 8388640, 19807040628566084398385987584, 140737488357376, 39614081257132168796771975168, 79228162514264337593543950336, 158456325028528675187087900672, 844424930131968, 316912650057057350374175801344, 633825300114114700748351602688, 1267650600228229401496703205376, 1125899923619840, 2535301200456458802993406410752, 2251799847239680, 5070602400912917605986812821504, 10141204801825835211973625643008, 20282409603651670423947251286016, 4503599627374592, 40564819207303340847894502572032, 9007199321849856, 81129638414606681695789005144064, 162259276829213363391578010288128, 324518553658426726783156020576256, 18014398509490176, 649037107316853453566312041152512, 36028797153181696, 1298074214633706907132624082305024, 2596148429267413814265248164610048, 5192296858534827628530496329220096, 72057594037927940, 10384593717069655257060992658440192, 144115188344291328, 20769187434139310514121985316880384, 41538374868278621028243970633760768, 83076749736557242056487941267521536, 288230376151728128, 166153499473114484112975882535043072, 576460752840294400, 332306998946228968225951765070086144, 664613997892457936451903530140172288, 1329227995784915872903807060280344576, 1152921504606846984, 2658455991569831745807614120560689152, 2305843010287435776, 5316911983139663491615228241121378304, 10633823966279326983230456482242756608, 21267647932558653966460912964485513216, 4611686018427387968, 42535295865117307932921825928971026432, 2147483776, 85070591730234615865843651857942052864, 9223372036854808576, 170141183460469231731687303715884105728, 340282366920938463463374607431768211456, 680564733841876926926749214863536422912]

set_option maxRecDepth 100000 in
theorem L193_ok : checkAll L193 = true := by decide +kernel


/-! ## Part I: block structure definitions and the base blocks 7..15 -/

def isXU (N : ℕ) : Prop := ∃ k, N + 1 = 2 ^ k ∨ N + 1 = 3 * 2 ^ k

def Chain (N : ℕ) : Prop :=
  ∃ u x, u < 4*(N/2)+3 ∧ x < 4*(N/2)+3 ∧ a (12*N+9) = 2^u + 2^(4*N+3) ∧
    Fresh (4*N+3) (6*N+4) ∧ a (12*N+7) = 2^x + 2^(4*(N/2)+3) ∧
    ∃ i < 12*N+7, a i = 2^(4*(N/2)+3) + 2^u

structure BlockOK (N : ℕ) : Prop where
  f1 : Fresh (8*N+2) (12*N+2)
  f2 : Fresh (8*N+3) (12*N+3)
  f3 : Fresh (8*N+4) (12*N+4)
  f5 : Fresh (8*N+5) (12*N+6)
  f7 : Fresh (8*N+6) (12*N+8)
  f11 : Fresh (8*N+9) (12*N+12)
  p0 : ∃ u v, u < v ∧ a (12*N+1) = 2^u + 2^v
  p4 : ∃ u v, u < v ∧ a (12*N+5) = 2^u + 2^v
  p6 : ∃ u v, u < v ∧ a (12*N+7) = 2^u + 2^v
  tail : (¬ isXU N ∧ Fresh (8*N+7) (12*N+9) ∧ Fresh (8*N+8) (12*N+10) ∧
            ∃ u v, u < v ∧ a (12*N+11) = 2^u + 2^v) ∨
         (isXU N ∧ Fresh (8*N+7) (12*N+10) ∧ Fresh (8*N+8) (12*N+11) ∧ (11 ≤ N → Chain N))

/-- the boundary state at the start of block `N` -/
def Bnd (N : ℕ) : Prop :=
  ∃ g, g < 4*N+1 ∧ (g = 4*N ↔ isXU (N-1)) ∧ State (12*N+1) (8*N+2) (· ∈ [4*N+1, g])

lemma L193_length : L193.length = 193 := by rfl

lemma a_base {n : ℕ} (hn : n < 193) : a n = L193.getD n 0 :=
  a_of_checkAll L193_ok (by rw [L193_length]; exact hn)

def isXUB (N : ℕ) : Bool := (List.range (N + 2)).any (fun k => N + 1 == 2 ^ k || N + 1 == 3 * 2 ^ k)

lemma isXU_iff_B (N : ℕ) : isXU N ↔ isXUB N = true := by
  simp only [isXU, isXUB, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rcases hk with hk | hk <;> omega
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

def freshB (b t : ℕ) : Bool :=
  L193.getD t 0 == 2 ^ b && (List.range t).all (fun i => decide (L193.getD i 0 < 2 ^ b))

lemma fresh_of_B {b t : ℕ} (ht : t < 193) (h : freshB b t = true) : Fresh b t := by
  simp only [freshB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨by rw [a_base ht]; exact h.1, fun i hi => by rw [a_base (by omega)]; exact h.2 i hi⟩

def pairB (t : ℕ) : Bool :=
  decide (Nat.log2 (L193.getD t 0 - 2 ^ Nat.log2 (L193.getD t 0)) < Nat.log2 (L193.getD t 0)) &&
    L193.getD t 0 == 2 ^ Nat.log2 (L193.getD t 0 - 2 ^ Nat.log2 (L193.getD t 0)) +
      2 ^ Nat.log2 (L193.getD t 0)

lemma pair_of_B {t : ℕ} (ht : t < 193) (h : pairB t = true) :
    ∃ u v, u < v ∧ a t = 2^u + 2^v := by
  simp only [pairB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨_, _, h.1, by rw [a_base ht]; exact h.2⟩

def chainB (N : ℕ) : Bool :=
  let u := Nat.log2 (L193.getD (12*N+9) 0 - 2 ^ (4*N+3))
  let x := Nat.log2 (L193.getD (12*N+7) 0 - 2 ^ (4*(N/2)+3))
  decide (u < 4*(N/2)+3) && decide (x < 4*(N/2)+3) &&
    L193.getD (12*N+9) 0 == 2^u + 2^(4*N+3) && freshB (4*N+3) (6*N+4) &&
    L193.getD (12*N+7) 0 == 2^x + 2^(4*(N/2)+3) &&
    (List.range (12*N+7)).any (fun i => L193.getD i 0 == 2^(4*(N/2)+3) + 2^u)

lemma chain_of_B {N : ℕ} (hN : 12*N+9 < 193) (h : chainB N = true) : Chain N := by
  simp only [chainB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, i, hi, h6⟩ := h
  exact ⟨_, _, h1, h2, by rw [a_base hN]; exact h3, fresh_of_B (by omega) h4,
    by rw [a_base (by omega)]; exact h5, i, hi, by rw [a_base (by omega)]; exact h6⟩

def blockOKB (N : ℕ) : Bool :=
  freshB (8*N+2) (12*N+2) && freshB (8*N+3) (12*N+3) && freshB (8*N+4) (12*N+4) &&
  freshB (8*N+5) (12*N+6) && freshB (8*N+6) (12*N+8) && freshB (8*N+9) (12*N+12) &&
  pairB (12*N+1) && pairB (12*N+5) && pairB (12*N+7) &&
  ((!isXUB N && freshB (8*N+7) (12*N+9) && freshB (8*N+8) (12*N+10) && pairB (12*N+11)) ||
   (isXUB N && freshB (8*N+7) (12*N+10) && freshB (8*N+8) (12*N+11) &&
     (!(decide (11 ≤ N)) || chainB N)))

lemma blockOK_of_B {N : ℕ} (hN : 12*N+12 < 193) (h : blockOKB N = true) : BlockOK N := by
  simp only [blockOKB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f5⟩, f7⟩, f11⟩, p0⟩, p4⟩, p6⟩, ht⟩ := h
  refine ⟨fresh_of_B (by omega) f1, fresh_of_B (by omega) f2, fresh_of_B (by omega) f3,
    fresh_of_B (by omega) f5, fresh_of_B (by omega) f7, fresh_of_B (by omega) f11,
    pair_of_B (by omega) p0, pair_of_B (by omega) p4, pair_of_B (by omega) p6, ?_⟩
  rcases ht with ⟨⟨⟨hx, g1⟩, g2⟩, g3⟩ | ⟨⟨⟨hx, g1⟩, g2⟩, g3⟩
  · refine Or.inl ⟨fun h => ?_, fresh_of_B (by omega) g1, fresh_of_B (by omega) g2,
      pair_of_B (by omega) g3⟩
    rw [isXU_iff_B] at h; rw [h] at hx; exact absurd hx (by simp)
  · refine Or.inr ⟨(isXU_iff_B N).2 hx, fresh_of_B (by omega) g1, fresh_of_B (by omega) g2,
      fun h11 => ?_⟩
    rcases g3 with g3 | g3
    · omega
    · exact chain_of_B (by omega) g3

theorem base_blocks_B : (List.range 9).all (fun j => blockOKB (j + 7)) = true := by decide +kernel

theorem base_blocks (N : ℕ) (h1 : 7 ≤ N) (h2 : N ≤ 15) : BlockOK N := by
  have := base_blocks_B
  simp only [List.all_eq_true, List.mem_range] at this
  have h := this (N - 7) (by omega)
  rw [show N - 7 + 7 = N by omega] at h
  exact blockOK_of_B (by omega) h


/-! ## Part J: the state at the start of block 16 -/

def stateB (t Z : ℕ) (fl : List ℕ) : Bool :=
  (List.range t).all (fun i => decide (L193.getD i 0 < 2 ^ Z)) &&
  (List.range Z).all (fun b => fl.contains b ||
      (List.range t).any (fun i => decide ((t + 1) / 2 ≤ i) && (L193.getD i 0).testBit b)) &&
  fl.all (fun b => decide (b < Z) &&
      (List.range t).all (fun i => !(decide ((t + 1) / 2 ≤ i)) || !((L193.getD i 0).testBit b))) &&
  (List.range Z).all (fun b => (List.range t).any (fun i => L193.getD i 0 == 2 ^ b)) &&
  (List.range t).any (fun i => L193.getD i 0 == 0)

lemma state_of_B {t Z : ℕ} {fl : List ℕ} (ht : t ≤ 193) (h : stateB t Z fl = true) :
    State t Z (· ∈ fl) := by
  simp only [stateB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun i hi => ?_, fun b hb hF => ?_, fun b hb => (h3 b hb).1, fun b hb i hi1 hi2 => ?_,
    fun b hb => ?_, ?_⟩
  · rw [a_base (by omega)]; exact h1 i hi
  · rcases h2 b hb with h | ⟨i, hi, hi1, hi2⟩
    · exact absurd h hF
    · exact ⟨i, hi1, hi, by rw [a_base (by omega)]; exact hi2⟩
  · rw [a_base (by omega)]
    rcases (h3 b hb).2 i hi2 with h | h
    · omega
    · exact h
  · obtain ⟨i, hi, h⟩ := h4 b hb; exact ⟨i, hi, by rw [a_base (by omega)]; exact h⟩
  · obtain ⟨i, hi, h⟩ := h5; exact ⟨i, hi, by rw [a_base (by omega)]; exact h⟩

theorem state193_B : stateB 193 130 [65, 64] = true := by decide +kernel

theorem bnd16 : Bnd 16 :=
  ⟨64, by norm_num, ⟨fun _ => (isXU_iff_B 15).2 (by decide), fun _ => rfl⟩,
    state_of_B le_rfl state193_B⟩

/-! ## Part K: the induction over blocks -/

lemma isXU_even {M : ℕ} (hM : 2 ≤ M) : ¬ isXU (2 * M) := by
  rintro ⟨k, hk | hk⟩ <;> rcases k with _ | k
  · simp at hk <;> omega
  · rw [pow_succ] at hk; omega
  · simp at hk <;> omega
  · rw [pow_succ] at hk; omega

lemma isXU_odd (M : ℕ) : isXU (2 * M + 1) ↔ isXU M := by
  constructor
  · rintro ⟨k, hk | hk⟩ <;> rcases k with _ | k
    · simp at hk
    · exact ⟨k, Or.inl (by rw [pow_succ] at hk; omega)⟩
    · simp at hk <;> omega
    · exact ⟨k, Or.inr (by rw [pow_succ] at hk; omega)⟩
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k + 1, Or.inl (by rw [pow_succ]; omega)⟩
    · exact ⟨k + 1, Or.inr (by rw [pow_succ]; omega)⟩

lemma isXU_ge11 {M : ℕ} (h : isXU M) (h8 : 8 ≤ M) : 11 ≤ M := by
  by_contra h'
  rw [isXU_iff_B] at h
  interval_cases M <;> revert h <;> decide

lemma isTerm_of_pair {t x y : ℕ} (h : a t = 2^x + 2^y) (hxy : x < y) : IsTerm t ↔ y = x + 1 := by
  show (∃ k, a t = 2 ^ k + 2 ^ (k + 1)) ↔ _
  rw [h]; exact isConsec_pair hxy

lemma not_isTerm_of_fresh {b t : ℕ} (h : Fresh b t) : ¬ IsTerm t := by
  show ¬ ∃ k, a t = 2 ^ k + 2 ^ (k + 1)
  rw [h.1]; exact not_isConsec_pow b

lemma Fresh.congr' {b t b' t' : ℕ} (h : Fresh b t) (hb : b = b') (ht : t = t') : Fresh b' t' := by
  subst hb ht; exact h

lemma State.cast {t t' Z Z' : ℕ} {l l' : List ℕ} (h : State t Z (· ∈ l)) (ht : t = t')
    (hZ : Z = Z') (hl : l = l') : State t' Z' (· ∈ l') := by
  subst ht hZ hl; exact h

theorem block_step (N : ℕ) (hN : 16 ≤ N) (hB : Bnd N)
    (hprev : ∀ M, 7 ≤ M → M < N → BlockOK M) :
    BlockOK N ∧ Bnd (N + 1) ∧ ∀ r < 12, (IsTerm (12*N+1+r) ↔ (r = 0 ∧ isXU (N - 1))) := by
  obtain ⟨g, hg, hgX, hS⟩ := hB
  obtain ⟨M, hM⟩ : ∃ M, N = 2 * M ∨ N = 2 * M + 1 := ⟨N / 2, by omega⟩
  have BM := hprev M (by omega) (by omega)
  rcases hM with rfl | rfl
  · -- N = 2M : pattern A from block M - 1 (last term) and block M
    have BM1 := hprev (M - 1) (by omega) (by omega)
    obtain ⟨u1, v1, hu1, h1⟩ := BM.p0
    obtain ⟨u2, v2, hu2, h5⟩ := BM.p4
    obtain ⟨e0, f1, f2, f3, e4, f5, e6, f7, f8, f9, e10, f11, hv1, hv2, S⟩ :=
      blockA (2*M) g u1 v1 u2 v2 (by omega) hS hg
        (BM1.f11.congr' (by omega) (by omega))
        (by rw [show 6*(2*M)+1 = 12*M+1 by ring]; exact h1) hu1
        (BM.f1.congr' (by omega) (by omega)) (BM.f2.congr' (by omega) (by omega))
        (BM.f3.congr' (by omega) (by omega))
        (by rw [show 6*(2*M)+5 = 12*M+5 by ring]; exact h5) hu2
        (BM.f5.congr' (by omega) (by omega))
    have hX : ¬ isXU (2*M) := isXU_even (by omega)
    refine ⟨⟨f1, f2, f3, f5, f7, f11, ⟨g, 4*(2*M)+1, hg, e0⟩, ⟨u1, 4*(2*M)+2, by omega, e4⟩,
      ⟨v1, 4*(2*M)+3, by omega, e6⟩, Or.inl ⟨hX, f8, f9, ⟨u2, 4*(2*M)+4, by omega, e10⟩⟩⟩,
      ⟨v2, by omega, ⟨fun h => by omega, fun h => absurd (by simpa using h) hX⟩,
        S.cast (by ring) (by ring) (by rw [show 4*(2*M+1)+1 = 4*(2*M)+5 by ring])⟩, ?_⟩
    intro r hr
    interval_cases r
    · rw [show 12*(2*M)+1+0 = 12*(2*M)+1 from rfl, isTerm_of_pair e0 hg]
      constructor
      · intro h; exact ⟨rfl, hgX.1 (by omega)⟩
      · rintro ⟨-, h⟩; have := hgX.2 h; omega
    · exact iff_of_false (not_isTerm_of_fresh f1) (by simp)
    · exact iff_of_false (not_isTerm_of_fresh f2) (by simp)
    · exact iff_of_false (not_isTerm_of_fresh f3) (by simp)
    · rw [show 12*(2*M)+1+4 = 12*(2*M)+5 from rfl, isTerm_of_pair e4 (by omega)]; simp; omega
    · exact iff_of_false (not_isTerm_of_fresh f5) (by simp)
    · rw [show 12*(2*M)+1+6 = 12*(2*M)+7 from rfl, isTerm_of_pair e6 (by omega)]; simp; omega
    · exact iff_of_false (not_isTerm_of_fresh f7) (by simp)
    · exact iff_of_false (not_isTerm_of_fresh f8) (by simp)
    · exact iff_of_false (not_isTerm_of_fresh f9) (by simp)
    · rw [show 12*(2*M)+1+10 = 12*(2*M)+11 from rfl, isTerm_of_pair e10 (by omega)]; simp; omega
    · exact iff_of_false (not_isTerm_of_fresh f11) (by simp)
  · rcases BM.tail with ⟨hMX, g1, g2, ⟨u2, v2, hu2, h5⟩⟩ | ⟨hMX, g1, g2, hch⟩
    · -- N = 2M+1 with M of type VW : pattern A from block M
      obtain ⟨u1, v1, hu1, h1⟩ := BM.p6
      obtain ⟨e0, f1, f2, f3, e4, f5, e6, f7, f8, f9, e10, f11, hv1, hv2, S⟩ :=
        blockA (2*M+1) g u1 v1 u2 v2 (by omega) hS hg
          (BM.f5.congr' (by omega) (by omega))
          (by rw [show 6*(2*M+1)+1 = 12*M+7 by ring]; exact h1) hu1
          (BM.f7.congr' (by omega) (by omega)) (g1.congr' (by omega) (by omega))
          (g2.congr' (by omega) (by omega))
          (by rw [show 6*(2*M+1)+5 = 12*M+11 by ring]; exact h5) hu2
          (BM.f11.congr' (by omega) (by omega))
      have hX : ¬ isXU (2*M+1) := by rw [isXU_odd]; exact hMX
      refine ⟨⟨f1, f2, f3, f5, f7, f11, ⟨g, 4*(2*M+1)+1, hg, e0⟩,
        ⟨u1, 4*(2*M+1)+2, by omega, e4⟩, ⟨v1, 4*(2*M+1)+3, by omega, e6⟩,
        Or.inl ⟨hX, f8, f9, ⟨u2, 4*(2*M+1)+4, by omega, e10⟩⟩⟩,
        ⟨v2, by omega, ⟨fun h => by omega, fun h => absurd (by simpa using h) hX⟩,
          S.cast (by ring) (by ring) (by rw [show 4*(2*M+1+1)+1 = 4*(2*M+1)+5 by ring])⟩, ?_⟩
      intro r hr
      interval_cases r
      · rw [show 12*(2*M+1)+1+0 = 12*(2*M+1)+1 from rfl, isTerm_of_pair e0 hg]
        constructor
        · intro h; exact ⟨rfl, hgX.1 (by omega)⟩
        · rintro ⟨-, h⟩; have := hgX.2 h; omega
      · exact iff_of_false (not_isTerm_of_fresh f1) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f2) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f3) (by simp)
      · rw [show 12*(2*M+1)+1+4 = 12*(2*M+1)+5 from rfl, isTerm_of_pair e4 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f5) (by simp)
      · rw [show 12*(2*M+1)+1+6 = 12*(2*M+1)+7 from rfl, isTerm_of_pair e6 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f7) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f8) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f9) (by simp)
      · rw [show 12*(2*M+1)+1+10 = 12*(2*M+1)+11 from rfl, isTerm_of_pair e10 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f11) (by simp)
    · -- N = 2M+1 with M of type XU : pattern B, using the chain of block M
      obtain ⟨u, x, hu, hx, h9, hF, h7, i, hi, hai⟩ := hch (isXU_ge11 hMX (by omega))
      obtain ⟨e0, f1, f2, f3, e4, f5, e6, f7, e8, f9, f10, f11, hv1, hv2, S⟩ :=
        blockB (2*M+1) g x (4*(M/2)+3) u (4*M+3) (6*M+4) (by omega) hS hg
          (BM.f5.congr' (by omega) (by omega))
          (by rw [show 6*(2*M+1)+1 = 12*M+7 by ring]; exact h7) hx
          (BM.f7.congr' (by omega) (by omega))
          (by rw [show 6*(2*M+1)+3 = 12*M+9 by ring]; exact h9) hu (by omega)
          ⟨i, by omega, hai⟩ hF (by omega)
          (g1.congr' (by omega) (by omega)) (g2.congr' (by omega) (by omega))
          (BM.f11.congr' (by omega) (by omega))
      have hX : isXU (2*M+1) := by rw [isXU_odd]; exact hMX
      have hM2 : (2*M+1)/2 = M := by omega
      refine ⟨⟨f1, f2, f3, f5, f7, f11, ⟨g, 4*(2*M+1)+1, hg, e0⟩,
        ⟨x, 4*(2*M+1)+2, by omega, e4⟩, ⟨4*(M/2)+3, 4*M+3, by omega, e6⟩,
        Or.inr ⟨hX, f9, f10, fun _ => ⟨u, 4*(M/2)+3, by omega, by omega, e8,
          (g1.congr' (by omega) (by omega)), by rw [hM2]; exact e6,
          ⟨12*M+9, by omega, by rw [hM2, h9]; ring⟩⟩⟩⟩,
        ⟨4*(2*M+1)+4, by omega, ⟨fun _ => by simpa using hX, fun _ => by ring⟩,
          S.cast (by ring) (by ring) (by rw [show 4*(2*M+1+1)+1 = 4*(2*M+1)+5 by ring])⟩, ?_⟩
      intro r hr
      interval_cases r
      · rw [show 12*(2*M+1)+1+0 = 12*(2*M+1)+1 from rfl, isTerm_of_pair e0 hg]
        constructor
        · intro h; exact ⟨rfl, hgX.1 (by omega)⟩
        · rintro ⟨-, h⟩; have := hgX.2 h; omega
      · exact iff_of_false (not_isTerm_of_fresh f1) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f2) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f3) (by simp)
      · rw [show 12*(2*M+1)+1+4 = 12*(2*M+1)+5 from rfl, isTerm_of_pair e4 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f5) (by simp)
      · rw [show 12*(2*M+1)+1+6 = 12*(2*M+1)+7 from rfl, isTerm_of_pair e6 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f7) (by simp)
      · rw [show 12*(2*M+1)+1+8 = 12*(2*M+1)+9 from rfl, isTerm_of_pair e8 (by omega)]; simp
        omega
      · exact iff_of_false (not_isTerm_of_fresh f9) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f10) (by simp)
      · exact iff_of_false (not_isTerm_of_fresh f11) (by simp)

theorem all_blocks (N : ℕ) (hN : 15 ≤ N) : BlockOK N ∧ Bnd (N + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 16 with h | h
    · obtain rfl : N = 15 := by omega
      exact ⟨base_blocks 15 (by norm_num) le_rfl, bnd16⟩
    · have hB : Bnd N := by
        have := (ih (N - 1) (by omega) (by omega)).2
        rwa [show N - 1 + 1 = N by omega] at this
      have hprev : ∀ M, 7 ≤ M → M < N → BlockOK M := fun M h1 h2 =>
        if h3 : M ≤ 15 then base_blocks M h1 h3 else (ih M h2 (by omega)).1
      obtain ⟨b1, b2, _⟩ := block_step N h hB hprev
      exact ⟨b1, b2⟩

theorem isTerm_block (N : ℕ) (hN : 16 ≤ N) (r : ℕ) (hr : r < 12) :
    IsTerm (12*N+1+r) ↔ (r = 0 ∧ isXU (N - 1)) := by
  have hB : Bnd N := by
    have := (all_blocks (N - 1) (by omega)).2
    rwa [show N - 1 + 1 = N by omega] at this
  have hprev : ∀ M, 7 ≤ M → M < N → BlockOK M := fun M h1 h2 =>
    if h3 : M ≤ 15 then base_blocks M h1 h3 else (all_blocks M (by omega)).1
  exact (block_step N hN hB hprev).2.2 r hr


/-! ## Part L: the enumeration of the index set (from L6) -/

/-- The conjectured index set. -/
def T (n : ℕ) : Prop :=
  n = 5 ∨ n = 9 ∨ n = 25 ∨ n = 37 ∨ n = 67 ∨ n = 91 ∨
    (∃ i, n = 48 * 2 ^ i + 1) ∨ (∃ i, n = 72 * 2 ^ i + 1)

/-- Its increasing enumeration. -/
def e (k : ℕ) : ℕ :=
  if k < 8 then [5, 9, 25, 37, 49, 67, 73, 91].getD k 0
  else if (k - 8) % 2 = 0 then 96 * 2 ^ ((k - 8) / 2) + 1 else 144 * 2 ^ ((k - 8) / 2) + 1

lemma e_even (i : ℕ) : e (8 + 2 * i) = 96 * 2 ^ i + 1 := by
  simp only [e]; rw [if_neg (by omega), if_pos (by omega), show (8 + 2 * i - 8) / 2 = i by omega]

lemma e_odd (i : ℕ) : e (9 + 2 * i) = 144 * 2 ^ i + 1 := by
  simp only [e]; rw [if_neg (by omega), if_neg (by omega), show (9 + 2 * i - 8) / 2 = i by omega]

lemma e_strictMono : StrictMono e := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rcases lt_or_ge k 8 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 8 + 2 * i ∨ k = 9 + 2 * i := ⟨(k - 8) / 2, by omega⟩
    · rw [e_even, show 8 + 2 * i + 1 = 9 + 2 * i by ring, e_odd]
      have := Nat.one_le_two_pow (n := i); omega
    · rw [e_odd, show 9 + 2 * i + 1 = 8 + 2 * (i + 1) by ring, e_even, pow_succ]
      have := Nat.one_le_two_pow (n := i); omega

lemma e_mem (k : ℕ) : T (e k) := by
  rcases lt_or_ge k 8 with hk | hk
  · interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 8 + 2 * i ∨ k = 9 + 2 * i := ⟨(k - 8) / 2, by omega⟩
    · rw [e_even]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i + 1, by rw [pow_succ]; ring⟩))))))
    · rw [e_odd]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i + 1, by rw [pow_succ]; ring⟩))))))

lemma e_surj (n : ℕ) (h : T n) : ∃ k, e k = n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨7, rfl⟩
  · rcases i with _ | i
    · exact ⟨4, rfl⟩
    · exact ⟨8 + 2 * i, by rw [e_even, pow_succ]; ring⟩
  · rcases i with _ | i
    · exact ⟨6, rfl⟩
    · exact ⟨9 + 2 * i, by rw [e_odd, pow_succ]; ring⟩

lemma T_infinite : (Set.ofPred T).Infinite := by
  have : Set.range e ⊆ Set.ofPred T := by
    rintro _ ⟨k, rfl⟩; exact e_mem k
  exact Set.Infinite.mono this (Set.infinite_range_of_injective e_strictMono.injective)

lemma nth_T (k : ℕ) : Nat.nth T k = e k := by
  have key := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := T) e
    (fun x hx => by
      obtain ⟨k, hk⟩ := e_surj x hx
      exact ⟨k, fun hf => absurd hf T_infinite, hk⟩)
    (fun k _ => e_mem k)
    (fun a _ b _ hab => e_strictMono hab)
  exact (key (fun hf => absurd hf T_infinite)).symm

/-- L6: the target follows from the index characterization. -/
theorem main_of_char (h : ∀ n, IsTerm n ↔ T n) :
    ∀ j : ℕ, Nat.nth IsTerm (9 + j) = Nat.nth IsTerm (8 + j) + 48 * 2 ^ (j / 2) := by
  have hT : IsTerm = T := funext fun n => propext (h n)
  intro j
  rw [hT, nth_T, nth_T]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · rw [show 9 + 2 * i = 9 + 2 * i by rfl, show 8 + 2 * i = 8 + 2 * i by rfl, e_odd, e_even,
      show 2 * i / 2 = i by omega]
    ring
  · rw [show 9 + (2 * i + 1) = 8 + 2 * (i + 1) by ring, show 8 + (2 * i + 1) = 9 + 2 * i by ring,
      e_even, e_odd, show (2 * i + 1) / 2 = i by omega, pow_succ]
    ring


/-! ## Part M: the characterization of the indices -/

def termB (x : ℕ) : Bool := (List.range 130).any (fun k => x == 2 ^ k + 2 ^ (k + 1))

def smallT : List ℕ := [5, 9, 25, 37, 49, 67, 73, 91, 97, 145]

theorem base_terms_B :
    (List.range 193).all (fun n => termB (L193.getD n 0) == smallT.contains n) = true := by
  decide +kernel

lemma isTerm_base {n : ℕ} (hn : n < 193) : IsTerm n ↔ n ∈ smallT := by
  have hall := base_terms_B
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hall
  have h := hall n hn
  have hlt : a n < 2 ^ 130 := (state_of_B le_rfl state193_B).lt n hn
  rw [← List.contains_iff_mem, ← h]
  show (∃ k, a n = 2 ^ k + 2 ^ (k + 1)) ↔ _
  rw [a_base hn] at hlt ⊢
  simp only [termB, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra hk'
    have : 2 ^ 130 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

lemma T_small {n : ℕ} (hn : n < 193) : T n ↔ n ∈ smallT := by
  simp only [T, smallT, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h | ⟨i, hi⟩ | ⟨i, hi⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases i with _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · rw [pow_succ, pow_succ] at hi; have : 0 < 2 ^ i := by positivity
        omega
    · rcases i with _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · rw [pow_succ, pow_succ] at hi; have : 0 < 2 ^ i := by positivity
        omega
  · rintro (h | h | h | h | h | h | h | h | h | h) <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))))))

theorem char (n : ℕ) : IsTerm n ↔ T n := by
  rcases Nat.lt_or_ge n 193 with hn | hn
  · rw [isTerm_base hn, T_small hn]
  · obtain ⟨N, r, hr, rfl⟩ : ∃ N r, r < 12 ∧ n = 12 * N + 1 + r :=
      ⟨(n - 1) / 12, (n - 1) % 12, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [isTerm_block N (by omega) r hr]
    simp only [T, isXU]
    constructor
    · rintro ⟨rfl, k, hk | hk⟩
      · rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, ?_⟩))))))
          rw [pow_succ, pow_succ] at hk; omega
      · rcases k with _ | k
        · simp at hk; omega
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ?_⟩))))))
          rw [pow_succ] at hk; omega
    · rintro (h | h | h | h | h | h | ⟨i, hi⟩ | ⟨i, hi⟩)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨by omega, i + 2, Or.inl ?_⟩
        rw [pow_succ, pow_succ]; omega
      · refine ⟨by omega, i + 1, Or.inr ?_⟩
        rw [pow_succ]; omega

theorem final :
    ∀ j : ℕ, Nat.nth IsTerm (9 + j) = Nat.nth IsTerm (8 + j) + 48 * 2 ^ (j / 2) :=
  main_of_char char

end OMA.W354775

theorem OMA.solution : type_of% @OMA.S_oeis_a354775.main := OMA.W354775.final

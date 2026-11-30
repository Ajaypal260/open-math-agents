import OMAReductions.R_oeis_a390761_R1

/-!
Divisibility by nine forces exactly nine occurrences of the digit seven in
any smaller candidate. The three possible multiplicity vectors then reduce
the remaining search to a small list of decimal words.
-/

open OMA.S_oeis_a390761

private def branch (count digit : ℕ) (tail : List ℕ) : List ℕ :=
  if count = 0 then [] else tail.map (fun x => digit + 10*x)

private def words : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => [0]
  | len+1, zeros, sevens, nines =>
    branch zeros 0 (words len (zeros-1) sevens nines) ++
    branch sevens 7 (words len zeros (sevens-1) nines) ++
    branch nines 9 (words len zeros sevens (nines-1))

private theorem in_branch {p d x : ℕ} {l : List ℕ} (hp : p ≠ 0) (hx : x ∈ l) :
    d + 10*x ∈ branch p d l := by
  rw [branch, if_neg hp]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

private theorem digit_counts (l : List ℕ) (h : ∀ d ∈ l, d = 0 ∨ d = 7 ∨ d = 9) :
    l.length = l.count 0 + l.count 7 + l.count 9 ∧
      l.sum = 7*l.count 7 + 9*l.count 9 := by
  induction l with
  | nil => decide
  | cons d l ih =>
    obtain ⟨hlen, hsum⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d (by simp) with rfl | rfl | rfl <;>
      simp <;> omega

private theorem in_words (l : List ℕ) (h : ∀ d ∈ l, d = 0 ∨ d = 7 ∨ d = 9) :
    Nat.ofDigits 10 l ∈ words l.length (l.count 0) (l.count 7) (l.count 9) := by
  induction l with
  | nil => decide
  | cons d l ih =>
    have hm := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d (by simp) with rfl | rfl | rfl
    · simp only [List.length_cons, List.count_cons, show (0 == 0) = true by decide, if_true,
        Nat.ofDigits_cons, words, Nat.add_sub_cancel, List.mem_append]
      exact Or.inl (Or.inl (in_branch (by omega) hm))
    · simp only [List.length_cons, List.count_cons, show (7 == 7) = true by decide, if_true,
        Nat.ofDigits_cons, words, Nat.add_sub_cancel, List.mem_append]
      exact Or.inl (Or.inr (in_branch (by omega) hm))
    · simp only [List.length_cons, List.count_cons, show (9 == 9) = true by decide, if_true,
        Nat.ofDigits_cons, words, Nat.add_sub_cancel, List.mem_append]
      exact Or.inr (in_branch (by omega) hm)

private def check (len : ℕ) (l : List ℕ) : Bool :=
  l.all (fun n => decide (10^(len-1) ≤ n → 7 ∣ n → 707777779779 ≤ n))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    check 11 (words 11 1 9 1) = true ∧ check 12 (words 12 2 9 1) = true ∧
      check 12 (words 12 1 9 2) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a390761_R1.H2 := by
  intro k hk
  change Valid 709 k at hk
  by_contra! smaller
  obtain ⟨_, hd, hdiv⟩ := hk
  let l := Nat.digits 10 k
  have digits709 : Nat.digits 10 709 = [9,0,7] := by decide
  have support (d : ℕ) : d ∈ l ↔ d = 0 ∨ d = 7 ∨ d = 9 := by
    change d ∈ Nat.digits 10 k ↔ _
    rw [← List.mem_toFinset, hd, List.mem_toFinset, digits709]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have h9 : 9 ∣ k := hdiv 9 (by simp) (by decide)
  have h7 : 7 ∣ k := hdiv 7 (by simp) (by decide)
  have hlen : l.length ≤ 12 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) k).mpr (by omega)
  obtain ⟨hlen_eq, hsum⟩ := digit_counts l (fun d => (support d).mp)
  have hmod := Nat.ofDigits_mod 10 9 l
  rw [show 10 % 9 = 1 by decide, Nat.ofDigits_one,
    show Nat.ofDigits 10 l = k from Nat.ofDigits_digits _ _, hsum,
    Nat.mod_eq_zero_of_dvd h9] at hmod
  have zero_pos := List.count_pos_iff.mpr ((support 0).mpr (by decide))
  have seven_pos := List.count_pos_iff.mpr ((support 7).mpr (by decide))
  have nine_pos := List.count_pos_iff.mpr ((support 9).mpr (by decide))
  have nine_sevens : l.count 7 = 9 := by omega
  have hw := in_words l (fun d => (support d).mp)
  rw [show Nat.ofDigits 10 l = k from Nat.ofDigits_digits _ _, nine_sevens] at hw
  obtain ⟨hA, hB, hC⟩ := checked
  have bounds {len : ℕ} {L : List ℕ} (hc : check len L = true) (hl : l.length = len)
      (hm : k ∈ L) : 707777779779 ≤ k := by
    have hn : len - 1 < l.length := by omega
    have hk' : 10^(len-1) ≤ k := (Nat.lt_digits_length_iff (by decide : 1 < 10) k).mp hn
    exact of_decide_eq_true (List.all_eq_true.mp hc k hm) hk' h7
  have cases : (l.length = 11 ∧ l.count 0 = 1 ∧ l.count 9 = 1) ∨
      (l.length = 12 ∧ l.count 0 = 2 ∧ l.count 9 = 1) ∨
      (l.length = 12 ∧ l.count 0 = 1 ∧ l.count 9 = 2) := by omega
  rcases cases with ⟨hl, hz, hn⟩ | ⟨hl, hz, hn⟩ | ⟨hl, hz, hn⟩ <;> rw [hl, hz, hn] at hw
  · exact (not_lt_of_ge (bounds hA hl hw)) smaller
  · exact (not_lt_of_ge (bounds hB hl hw)) smaller
  · exact (not_lt_of_ge (bounds hC hl hw)) smaller

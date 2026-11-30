import FormalConjectures.ErdosProblems.«340»

/-!
# Positive density from short blocks of the greedy Sidon sequence

Credit: @Ajaypal260.

The natural density may be studied independently of its positivity. On any
scale `N`, a finite family of disjoint blocks of diameter less than `N`
supplies the sum of their binomial pair counts as distinct differences below
`N`. The blocks may lie anywhere in the sequence. A linear lower bound at
arbitrarily large scales forces any limiting density to be positive.
-/

namespace OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

open Finset Filter
open scoped Pointwise Topology

private theorem greedy_mem_stage (n : ℕ) : greedySidon n ∈ (greedySidon.aux n).1.1 := by
  cases n with
  | zero => simp [greedySidon, greedySidon.aux]
  | succ n =>
    change greedySidon (n + 1) ∈ (greedySidon.aux n).1.1 ∪ {greedySidon (n + 1)}
    exact mem_union_right _ (mem_singleton_self _)

private theorem greedy_stage_mono : Monotone fun n : ℕ => (greedySidon.aux n).1.1 := by
  apply monotone_nat_of_le_succ
  intro n
  change (greedySidon.aux n).1.1 ⊆ (greedySidon.aux n).1.1 ∪ {greedySidon (n + 1)}
  exact subset_union_left

private theorem greedy_range_sidon : IsSidon (Set.range greedySidon) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ heq
  let n := max (max i j) (max k l)
  have hm (p : ℕ) (hp : p ≤ n) : greedySidon p ∈ (greedySidon.aux n).1.1 :=
    greedy_stage_mono hp (greedy_mem_stage p)
  exact (greedySidon.aux n).1.2 _ (hm i (by dsimp [n]; omega))
    _ (hm j (by dsimp [n]; omega)) _ (hm k (by dsimp [n]; omega))
    _ (hm l (by dsimp [n]; omega)) heq

private theorem block_pairs_le_difference_count {A : Set ℕ} (hA : IsSidon A)
    (N : ℕ) (blocks : Finset (Finset ℕ))
    (hdis : (↑blocks : Set (Finset ℕ)).PairwiseDisjoint id)
    (hsub : ∀ B ∈ blocks, (↑B : Set ℕ) ⊆ A)
    (hshort : ∀ B ∈ blocks, ∃ x : ℕ, ∀ y ∈ B, x ≤ y ∧ y < x + N) :
    (∑ B ∈ blocks, B.card.choose 2) ≤ ((A - A) ∩ Set.Iio N).ncard := by
  classical
  let pairs (B : Finset ℕ) := (B ×ˢ B).filter fun p => p.1 < p.2
  let edges := blocks.biUnion pairs
  let targets := (range N).filter fun d => d ∈ A - A
  have hpair {B : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs B) :
      p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 := by
    have hp' := mem_filter.mp hp
    exact ⟨(mem_product.mp hp'.1).1, (mem_product.mp hp'.1).2, hp'.2⟩
  have hd : (↑blocks : Set (Finset ℕ)).PairwiseDisjoint pairs := by
    intro B hB C hC hBC
    exact disjoint_left.mpr fun _ hp hq =>
      disjoint_left.mp (hdis hB hC hBC) (hpair hp).1 (hpair hq).1
  have hcard : edges.card = ∑ B ∈ blocks, B.card.choose 2 := by
    rw [show edges = blocks.biUnion pairs from rfl, card_biUnion hd]
    exact sum_congr rfl fun B _ => card_product_filter_lt (s := B)
  have hend {p : ℕ × ℕ} (hp : p ∈ edges) : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
    obtain ⟨B, hB, hpe⟩ := mem_biUnion.mp hp
    obtain ⟨hp₁, hp₂, hp₃⟩ := hpair hpe
    exact ⟨hsub B hB hp₁, hsub B hB hp₂, hp₃⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (↑edges : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    obtain ⟨hp₁, hp₂, hp₃⟩ := hend hp
    obtain ⟨hq₁, hq₂, hq₃⟩ := hend hq
    change p.2 - p.1 = q.2 - q.1 at heq
    have hs : p.2 + q.1 = q.2 + p.1 := by omega
    rcases hA _ hp₂ _ hq₂ _ hq₁ _ hp₁ hs with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₂.symm h₁
    · omega
  have hcover : edges.image (fun p => p.2 - p.1) ⊆ targets := by
    intro d hd'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd'
    obtain ⟨B, hB, hpe⟩ := mem_biUnion.mp hp
    obtain ⟨hp₁, hp₂, _⟩ := hpair hpe
    obtain ⟨x, hx⟩ := hshort B hB
    have hl := (hx _ hp₁).1
    have hu := (hx _ hp₂).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      ⟨p.2, hsub B hB hp₂, p.1, hsub B hB hp₁, rfl⟩⟩
  have htargets : (↑targets : Set ℕ) = (A - A) ∩ Set.Iio N := by
    ext d
    simp [targets, and_comm]
  rw [← htargets, Set.ncard_coe_finset, ← hcard, ← card_image_of_injOn hinj]
  exact card_le_card hcover

/-- The proportions of integers in the difference set have a natural limit. -/
def H1 : Prop :=
  ∃ δ : ℝ, (Set.range greedySidon - Set.range greedySidon).HasDensity δ

/-- Disjoint short blocks supply linearly many pairs at arbitrarily large scales. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℕ in atTop,
    ∃ blocks : Finset (Finset ℕ),
      (↑blocks : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ B ∈ blocks, (↑B : Set ℕ) ⊆ Set.range greedySidon) ∧
      (∀ B ∈ blocks, ∃ x : ℕ, ∀ y ∈ B, x ≤ y ∧ y < x + N) ∧
      c * (N : ℝ) ≤ ((∑ B ∈ blocks, B.card.choose 2 : ℕ) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants.sub_hasPosDensity := by
  rintro ⟨δ, hδ⟩ ⟨c, hc, hfreq⟩
  let D : Set ℕ := Set.range greedySidon - Set.range greedySidon
  change D.HasDensity δ at hδ
  change D.HasPosDensity
  refine ⟨δ, hc.trans_le ?_, hδ⟩
  by_contra! hlt
  have hsmall := (tendsto_order.mp hδ).2 c hlt
  obtain ⟨N, ⟨blocks, hdis, hsub, hshort, hcount⟩, hN, hless⟩ :=
    (hfreq.and_eventually ((eventually_gt_atTop 0).and hsmall)).exists
  have hbound := block_pairs_le_difference_count greedy_range_sidon N blocks hdis hsub hshort
  have hsize : (Set.Iio N : Set ℕ).ncard = N := by simp
  have hless' : (((D ∩ Set.Iio N).ncard : ℕ) : ℝ) / (N : ℝ) < c := by
    simpa [Set.partialDensity, hsize] using hless
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcount' : c * (N : ℝ) ≤ ((D ∩ Set.Iio N).ncard : ℝ) :=
    hcount.trans (by exact_mod_cast hbound)
  exact (not_lt_of_ge hcount') ((div_lt_iff₀ hN').mp hless')

end OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

import OMAStatements.S_mo_499216

-- Credit: @Ajaypal260

namespace OMA.S_mo_499216

open Set Filter Topology

private abbrev OrderedInt := WithUpperSet ℤ

local instance : AddCommGroup OrderedInt := inferInstanceAs (AddCommGroup ℤ)

private abbrev Plane := OrderedInt × ℝ

local instance : ContinuousAdd OrderedInt where
  continuous_add := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    rw [ContinuousAt, Filter.tendsto_def]
    intro U hU
    rw [Topology.IsUpperSet.nhds_eq_principal_Ici, mem_principal] at hU
    apply Filter.mem_of_superset (prod_mem_nhds
      ((Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici p.1)).mem_nhds (Set.mem_Ici.mpr le_rfl))
      ((Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici p.2)).mem_nhds (Set.mem_Ici.mpr le_rfl)))
    intro q hq
    apply hU
    change ((p.1 : ℤ) + (p.2 : ℤ)) ≤ ((q.1 : ℤ) + (q.2 : ℤ))
    exact Int.add_le_add (show (p.1 : ℤ) ≤ (q.1 : ℤ) from hq.1) (show (p.2 : ℤ) ≤ (q.2 : ℤ) from hq.2)

private lemma compactVertical (x : OrderedInt) : IsCompact (Ici x) := by
  rw [← Topology.IsUpperSet.nhdsKer_singleton]
  exact isCompact_singleton.nhdsKer

local instance : WeaklyLocallyCompactSpace OrderedInt where
  exists_compact_mem_nhds x :=
    ⟨Ici x, compactVertical x,
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici x)).mem_nhds (Set.mem_Ici.mpr le_rfl)⟩

private def closedTail (n : ℕ) : Set Plane :=
  Iic (WithUpperSet.toUpperSet (-(n : ℤ))) ×ˢ ({1 / ((n : ℝ) + 1)} : Set ℝ)

private lemma closedTail_locallyFinite : LocallyFinite closedTail := by
  intro p
  let U : Set Plane := Ici p.1 ×ˢ univ
  have hU : IsOpen U :=
    (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici p.1)).prod isOpen_univ
  refine ⟨U, hU.mem_nhds ⟨Set.mem_Ici.mpr le_rfl, mem_univ _⟩,
    (Set.finite_Iic ((WithUpperSet.ofUpperSet p.1 : ℤ).natAbs)).subset ?_⟩
  rintro n ⟨x,hx,hy⟩
  let a : ℤ := WithUpperSet.ofUpperSet p.1
  let b : ℤ := WithUpperSet.ofUpperSet x.1
  have h1 : a ≤ b := hy.1
  have h2 : b ≤ -(n : ℤ) := hx.1
  have h3 : -a ≤ (a.natAbs : ℤ) := by
    calc
      -a ≤ ((-a).natAbs : ℤ) := Int.le_natAbs
      _ = (a.natAbs : ℤ) := congrArg Int.ofNat (Int.natAbs_neg a)
  change n ≤ a.natAbs
  omega

private lemma nonnormal : ¬ NormalSpace Plane := by
  intro hNormal
  let F : Set Plane := (Iic (0 : OrderedInt)) ×ˢ ({0} : Set ℝ)
  let H : Set Plane := ⋃ n : ℕ, closedTail n
  have hF : IsClosed F :=
    (Topology.IsUpperSet.isClosed_iff_isLower.mpr (isLowerSet_Iic (0 : OrderedInt))).prod isClosed_singleton
  have hH : IsClosed H := closedTail_locallyFinite.isClosed_iUnion fun n => by
    have hcut : IsClosed (Iic (WithUpperSet.toUpperSet (-(n : ℤ)))) :=
      Topology.IsUpperSet.isClosed_iff_isLower.mpr (isLowerSet_Iic (WithUpperSet.toUpperSet (-(n : ℤ))))
    exact hcut.prod isClosed_singleton
  have hdis : Disjoint F H := by
    refine disjoint_left.mpr ?_
    intro p hpF hpH
    obtain ⟨n, hn⟩ := mem_iUnion.mp hpH
    have hz : p.2 = 0 := hpF.2
    have ho : p.2 = 1 / ((n : ℝ) + 1) := hn.2
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨U, V, hU, hV, hFU, hHV, hUV⟩ := normal_separation hF hH hdis
  have hpoint : ((0, 0) : Plane) ∈ U := hFU ⟨Set.mem_Iic.mpr le_rfl, rfl⟩
  have hlimit : Tendsto (fun n : ℕ => ((0, 1 / ((n : ℝ) + 1)) : Plane))
      atTop (𝓝 ((0, 0) : Plane)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlimit.eventually_mem (hU.mem_nhds hpoint)).exists
  let y : ℝ := 1 / ((n : ℝ) + 1)
  have hnV : ((WithUpperSet.toUpperSet (-(n : ℤ)), y) : Plane) ∈ V :=
    hHV (mem_iUnion.mpr ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩)
  have hOpen : IsOpen ((fun x : OrderedInt => (x, y)) ⁻¹' V) :=
    hV.preimage (continuous_id.prodMk continuous_const)
  have hUp := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hOpen
  have hcomp : (WithUpperSet.toUpperSet (-(n : ℤ))) ≤ 0 := by
    change -(n : ℤ) ≤ 0
    omega
  exact disjoint_left.mp hUV hn (hUp hcomp hnV)

private lemma counterexample : ¬ (type_of% @OMA.S_mo_499216.main) := by
  intro h
  have hN := h (Multiplicative Plane)
  exact nonnormal hN

end OMA.S_mo_499216

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499216.main) := by
  exact OMA.S_mo_499216.counterexample

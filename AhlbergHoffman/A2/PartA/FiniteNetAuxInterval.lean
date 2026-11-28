/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field

/-!
# A finite mesh of a compact subset of an interval
-/

@[expose] public section

open Set Metric
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- There are only finitely many complementary intervals of a compact subset of the line whose
length is bounded below by a positive constant. -/
theorem exists_finset_large_interval_gaps {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ p ∈ G, p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 < p.2 ∧
        (∀ z ∈ K, z ∉ Ioo p.1 p.2) ∧ δ ≤ p.2 - p.1) ∧
      (∀ u v, u ∈ K → v ∈ K → u < v → (∀ z ∈ K, z ∉ Ioo u v) →
        δ ≤ v - u → (u, v) ∈ G) := by
  classical
  let L : Set (ℝ × ℝ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧
    δ ≤ p.2 - p.1 ∧ (∀ z ∈ K, z ∉ Ioo p.1 p.2)}
  have hclosed : IsClosed L := by
    have hL : L = K ×ˢ K ∩ {p : ℝ × ℝ | δ ≤ p.2 - p.1} ∩
        ⋂ z : {z // z ∈ K}, {p : ℝ × ℝ | z.1 ∉ Ioo p.1 p.2} := by
      ext p
      simp [L, Set.mem_prod, and_assoc]
    have hcont : Continuous (fun p : ℝ × ℝ => p.2 - p.1) := by fun_prop
    have hd : IsClosed {p : ℝ × ℝ | δ ≤ p.2 - p.1} :=
      isClosed_Ici.preimage hcont
    have hn : IsClosed (⋂ z : {z // z ∈ K},
        {p : ℝ × ℝ | z.1 ∉ Ioo p.1 p.2}) := by
      apply isClosed_iInter
      intro z
      have ho : IsOpen {p : ℝ × ℝ | p.1 < z.1 ∧ z.1 < p.2} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const continuous_snd)
      exact ho.isClosed_compl
    have hprod : IsClosed (K ×ˢ K : Set (ℝ × ℝ)) := hK.isClosed.prod hK.isClosed
    rw [hL]
    exact hprod.inter hd |>.inter hn
  have hcompact : IsCompact L := by
    apply (hK.prod hK).of_isClosed_subset hclosed
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hdisc : IsDiscrete L := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro p hp
    rcases p with ⟨u, v⟩
    change u ∈ K ∧ v ∈ K ∧ δ ≤ v - u ∧
      (∀ z ∈ K, z ∉ Ioo u v) at hp
    have huv : u < v := by linarith [hp.2.2.1, hδ]
    let m : ℝ := (u + v) / 2
    have hum : u < m := by dsimp [m]; linarith
    have hmv : m < v := by dsimp [m]; linarith
    let V : Set (ℝ × ℝ) := {q | q.1 < m ∧ m < q.2}
    have hVopen : IsOpen V := by
      change IsOpen {q : ℝ × ℝ | q.1 < m ∧ m < q.2}
      exact (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    have hpV : (u, v) ∈ V := ⟨hum, hmv⟩
    obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hpV)
    refine ⟨ball (u, v) η, isOpen_ball, ?_⟩
    ext q
    constructor
    · rintro ⟨hqball, hqL⟩
      rcases q with ⟨a, b⟩
      change a ∈ K ∧ b ∈ K ∧ δ ≤ b - a ∧
        (∀ z ∈ K, z ∉ Ioo a b) at hqL
      have hqV : (a, b) ∈ V := hηV hqball
      change a < m ∧ m < b at hqV
      have hab : a = u ∧ b = v := by
        constructor
        · by_contra hau
          have hne : u ≠ a := by intro he; exact hau he.symm
          have hlt : a < u ∨ u < a := lt_or_gt_of_ne hne.symm
          rcases hlt with hlt | hlt
          · have : u ∈ Ioo a b := ⟨hlt, by linarith [hmv, hqV.2]⟩
            exact (hqL.2.2.2 u hp.1) this
          · have : a ∈ Ioo u v := ⟨hlt, by linarith [hum, hqV.1]⟩
            exact (hp.2.2.2 a hqL.1) this
        · by_contra hvb
          have hne : v ≠ b := by intro he; exact hvb he.symm
          have hlt : b < v ∨ v < b := lt_or_gt_of_ne hne.symm
          rcases hlt with hlt | hlt
          · have : b ∈ Ioo u v := ⟨by linarith [hum, hqV.1], hlt⟩
            exact (hp.2.2.2 b hqL.2.1) this
          · have : v ∈ Ioo a b := ⟨by linarith [hmv, hqV.2], hlt⟩
            exact (hqL.2.2.2 v hp.2.1) this
      rcases hab with ⟨rfl, rfl⟩
      simp
    · rintro rfl
      exact ⟨Metric.mem_ball_self hη, hp⟩
  have hfinite : L.Finite := hcompact.finite hdisc
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · intro p hp
    have hpL := hfinite.mem_toFinset.mp hp
    change p.1 ∈ K ∧ p.2 ∈ K ∧ δ ≤ p.2 - p.1 ∧
      (∀ z ∈ K, z ∉ Ioo p.1 p.2) at hpL
    exact ⟨hpL.1, hpL.2.1, by linarith [hpL.2.2.1, hδ], hpL.2.2.2, hpL.2.2.1⟩
  · intro u v hu hv huv hno hlen
    apply hfinite.mem_toFinset.mpr
    exact ⟨hu, hv, hlen, hno⟩

/-- If a compact set has a point between two selected endpoints, then a sufficiently long
interval either contains another selected point or contains a complementary interval of length
at least the mesh size. -/
theorem interval_length_le_of_no_large_gap {K : Set ℝ} (hK : IsCompact K)
    {S : Finset ℝ} {δ x y : ℝ} (hδ : 0 < δ) (hsub : (S : Set ℝ) ⊆ K)
    (hnet : ∀ z ∈ K, ∃ s ∈ S, |z - s| < δ)
    (hgap : ∀ u v, u ∈ K → v ∈ K → u < v →
      (∀ z ∈ K, z ∉ Ioo u v) → δ ≤ v - u → u ∈ S ∧ v ∈ S)
    (hxy : x ∈ S) (hyy : y ∈ S)
    (hconsec : ∀ z ∈ S, ¬ (x < z ∧ z < y))
    (hinter : ∃ z ∈ K, x < z ∧ z < y) : y - x ≤ 3 * δ := by
  by_contra hlarge
  have hthree : 3 * δ < y - x := lt_of_not_ge hlarge
  have htwo : 2 * δ < y - x := by linarith [hδ]
  let L : Set ℝ := K ∩ Icc x (x + δ)
  let R : Set ℝ := K ∩ Icc (y - δ) y
  by_cases hcentral : ∃ z ∈ K, x + δ ≤ z ∧ z ≤ y - δ
  · obtain ⟨z, hzK, hxz, hzy⟩ := hcentral
    obtain ⟨s, hsS, hzs⟩ := hnet z hzK
    have hzs' := abs_lt.mp hzs
    have hxs : x < s := by linarith
    have hsy : s < y := by linarith
    exact (hconsec s hsS) ⟨hxs, hsy⟩
  · have hLne : L.Nonempty := ⟨x, hsub hxy, le_rfl, by linarith [hδ]⟩
    have hRne : R.Nonempty := ⟨y, hsub hyy, by linarith [hδ], le_rfl⟩
    have hLclosed : IsClosed L := hK.isClosed.inter isClosed_Icc
    have hRclosed : IsClosed R := hK.isClosed.inter isClosed_Icc
    have hLc : IsCompact L := hK.of_isClosed_subset hLclosed (by intro z hz; exact hz.1)
    have hRc : IsCompact R := hK.of_isClosed_subset hRclosed (by intro z hz; exact hz.1)
    obtain ⟨u, huL, huMax⟩ := hLc.exists_isMaxOn hLne continuous_id.continuousOn
    obtain ⟨v, hvR, hvMin⟩ := hRc.exists_isMinOn hRne continuous_id.continuousOn
    have hux : x ≤ u := huL.2.1
    have huxδ : u ≤ x + δ := huL.2.2
    have hvyδ : y - δ ≤ v := hvR.2.1
    have hvy : v ≤ y := hvR.2.2
    have huv : u < v := by linarith [hthree]
    have hno : ∀ z ∈ K, z ∉ Ioo u v := by
      intro z hzK hz
      have hzu : u < z := hz.1
      have hzv : z < v := hz.2
      by_cases hzx : z ≤ x + δ
      · have hzL : z ∈ L := ⟨hzK, le_trans hux hz.1.le, hzx⟩
        have := huMax hzL
        exact (not_lt_of_ge this) hzu
      · by_cases hzy : y - δ ≤ z
        · have hzR : z ∈ R := ⟨hzK, hzy, le_trans hzv.le hvy⟩
          have := hvMin hzR
          exact (not_lt_of_ge this) hzv
        · apply hcentral ⟨z, hzK, ?_, ?_⟩
          · linarith [hzx]
          · linarith [hzy]
    have hgaplen : δ ≤ v - u := by linarith [hthree, huxδ, hvyδ]
    obtain ⟨huS, hvS⟩ := hgap u v huL.1 hvR.1 huv hno hgaplen
    have huinside : x < u ∨ v < y := by
      by_cases hxu : x < u
      · exact Or.inl hxu
      · by_cases hvy' : v < y
        · exact Or.inr hvy'
        · have hequ : u = x := le_antisymm (le_of_not_gt hxu) hux
          have heqv : v = y := le_antisymm hvy (le_of_not_gt hvy')
          subst u
          subst v
          obtain ⟨z, hzK, hxz, hzy⟩ := hinter
          have : False := hno z hzK ⟨hxz, hzy⟩
          exact this.elim
    rcases huinside with hxu | hvy'
    · exact (hconsec u huS) ⟨hxu, by linarith [huxδ, hthree]⟩
    · exact (hconsec v hvS) ⟨by linarith [hvyδ, hthree], hvy'⟩

end AhlbergHoffman.A2.PartA

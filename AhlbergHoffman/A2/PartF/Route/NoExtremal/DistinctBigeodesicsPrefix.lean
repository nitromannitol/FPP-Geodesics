/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain

/-!
# Finite isolation and prefixes for Palm bigeodesics

Helpers for the bin and prefix selection. Finite intersections isolate a slope;
a sufficiently long prefix distinguishes two rays and passes a finite geodesic.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Two bins containing a slope have a smaller bin containing that slope. -/
theorem exists_bin_subset_inter {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ a b c d : Slope}
    (hab : IsRationalBin μ Q J a b) (hcd : IsRationalBin μ Q J c d)
    (hρab : ρ ∈ J.openBin μ a b) (hρcd : ρ ∈ J.openBin μ c d) :
    ∃ u v, IsRationalBin μ Q J u v ∧ ρ ∈ J.openBin μ u v ∧
      J.openBin μ u v ⊆ J.openBin μ a b ∩ J.openBin μ c d := by
  let u := if Chart.r a ≤ Chart.r c then c else a
  let v := if Chart.r b ≤ Chart.r d then b else d
  have hu : u ∈ Q ∩ J.arc μ ∧ Chart.r a ≤ Chart.r u ∧ Chart.r c ≤ Chart.r u ∧ Chart.r u < Chart.r ρ := by
    dsimp only [u]
    split_ifs with h
    · exact ⟨⟨hcd.1, hcd.2.1⟩, h, le_rfl, hρcd.2.1⟩
    · exact ⟨⟨hab.1, hab.2.1⟩, le_rfl, (le_of_not_ge h), hρab.2.1⟩
  have hv : v ∈ Q ∩ J.arc μ ∧ Chart.r v ≤ Chart.r b ∧ Chart.r v ≤ Chart.r d ∧ Chart.r ρ < Chart.r v := by
    dsimp only [v]
    split_ifs with h
    · exact ⟨⟨hab.2.2.1, hab.2.2.2.1⟩, le_rfl, h, hρab.2.2⟩
    · exact ⟨⟨hcd.2.2.1, hcd.2.2.2.1⟩, le_of_not_ge h, le_rfl, hρcd.2.2⟩
  refine ⟨u, v, ⟨hu.1.1, hu.1.2, hv.1.1, hv.1.2, hu.2.2.2.trans hv.2.2.2⟩,
    ⟨hρab.1, hu.2.2.2, hv.2.2.2⟩, ?_⟩
  intro σ hσ
  exact ⟨⟨hσ.1, hu.2.1.trans_lt hσ.2.1, hσ.2.2.trans_le hv.2.1⟩,
    ⟨hσ.1, hu.2.2.1.trans_lt hσ.2.1, hσ.2.2.trans_le hv.2.2.1⟩⟩

/-- Finite sets can be isolated using a separating family of bins. -/
theorem exists_bin_isolating_finite {μ : PlaneNorm} {Q D : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ J.arc μ)
    (hl : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ)
    (hr : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε)
    (hi : {σ | σ ∈ D ∧ ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} = {ρ})
    {S : Set Slope} (hS : S.Finite) (hSD : S ⊆ D) :
    ∃ a b, IsRationalBin μ Q J a b ∧ ρ ∈ J.openBin μ a b ∧ S ∩ J.openBin μ a b ⊆ {ρ} := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a, ha, -, har⟩ := hl 1 zero_lt_one
    obtain ⟨b, hb, hrb, -⟩ := hr 1 zero_lt_one
    exact ⟨a, b, ⟨ha.1, ha.2, hb.1, hb.2, har.trans hrb⟩, ⟨hρ, har, hrb⟩,
      fun _ h => h.1.elim⟩
  | @insert σ S hσ hS ih =>
    obtain ⟨a, b, hab, hρab, hsub⟩ := ih (fun t ht => hSD (Or.inr ht))
    by_cases he : σ = ρ
    · subst σ
      exact ⟨a, b, hab, hρab, fun t ht => by
        rcases ht.1 with he | hm
        · exact he
        · exact hsub ⟨hm, ht.2⟩⟩
    · have hex : ∃ c ∈ Q ∩ J.arc μ, ∃ d ∈ Q ∩ J.arc μ,
          Chart.r c < Chart.r ρ ∧ Chart.r ρ < Chart.r d ∧ σ ∉ J.openBin μ c d := by
        by_contra! hh
        have hm : σ ∈ {ρ} := hi ▸ (show σ ∈ {σ | σ ∈ D ∧
          ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
          Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} from
            ⟨hSD (Or.inl rfl), hh⟩)
        exact he hm
      obtain ⟨c, hc, d, hd, hcr, hrd, hnot⟩ := hex
      obtain ⟨u, v, huv, hρuv, huvsub⟩ := exists_bin_subset_inter hab
        ⟨hc.1, hc.2, hd.1, hd.2, hcr.trans hrd⟩ hρab ⟨hρ, hcr, hrd⟩
      refine ⟨u, v, huv, hρuv, fun t ht => ?_⟩
      rcases ht.1 with heq | hm
      · exact (hnot (heq ▸ (huvsub ht.2).2)).elim
      · exact hsub ⟨hm, (huvsub ht.2).1⟩

/-- A finite prefix of an injective nearest-neighbour ray is simple. -/
theorem simple_pathPrefix {g : Ray} {x : Vertex} (h0 : g 0 = x)
    (hi : Function.Injective g) (ha : ∀ n, grid.Adj (g n) (g (n + 1))) (m : ℕ) :
    IsSimplePathFrom x (PartD.pathPrefix g m) := by
  have he : g 0 :: PartD.pathPrefix g m = (List.range (m + 1)).map g := by
    rw [List.range_succ_eq_map]
    simp [PartD.pathPrefix, List.map_map, Function.comp_def]
  unfold IsSimplePathFrom
  rw [← h0, he]
  exact ⟨List.nodup_range.map hi, by
    rw [List.isChain_map, List.isChain_range_succ]
    exact fun n _ => ha n⟩

/-- Prefix equality identifies every positive vertex within its length. -/
theorem eq_at_of_pathPrefix_eq {g h : Ray} {m i : ℕ} (hi : 0 < i) (him : i ≤ m)
    (he : PartD.pathPrefix g m = PartD.pathPrefix h m) : g i = h i := by
  have hm : i - 1 < m := by omega
  have hh := congrArg (fun p : List Vertex => p[i - 1]?) he
  have hi' : i - 1 + 1 = i := by omega
  simpa [PartD.pathPrefix, List.getElem?_range hm, hi'] using hh

/-- A noncoalescing pair comparable in the cut order is strictly ordered. -/
theorem endsLT_of_endsLE_not_coalesce {E g h : Ray}
    (hle : PartD.EndsLE E g h) (hne : ¬ Coalesce g h) : PartD.EndsLT E g h := by
  rcases hle with h | h | h
  · exact (hne h).elim
  · exact Or.inl ⟨h, fun hh => hne (PartA.coalesce_trans h (PartA.coalesce_symmetric hh))⟩
  · exact Or.inr h

/-- Past a fixed depth, the prefixes distinguish two rays with a common root. -/
theorem exists_prefix_distinction_bound {g h : Ray} (h0 : g 0 = h 0) :
    ∃ d : ℕ, ∀ k, d ≤ k → g ≠ h → PartD.pathPrefix g k ≠ PartD.pathPrefix h k := by
  classical
  by_cases he : g = h
  · exact ⟨0, fun _ _ hn => (hn he).elim⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hip : 0 < i := by
      by_contra! hz
      have hi0 : i = 0 := by omega
      exact hi (hi0 ▸ h0)
    exact ⟨i, fun _ hk _ hp => hi (eq_at_of_pathPrefix_eq hip hk hp)⟩

/-- Two distinct selected ends can be ordered with the cut based at the lower end's site. -/
theorem exists_ordered_sites {C : Canon} {J : Chart} {O : OneSided}
    {X : Config → Slope → ℤ → Vertex} {R : Config × Slope → Config × Slope}
    {q₀ : Config × Slope → ℤ → Vertex} {ω : Config} {ρ : Slope}
    (hω : IsMetricConfig ω)
    (hE : ∀ x, C.G J.rStar ω x ∈ rays ω x)
    (hc : ∀ x y, Coalesce (C.G J.rStar ω x) (C.G J.rStar ω y))
    (hg : ∀ x, O.Gp ρ ω x ∈ rays ω x)
    (hn : 2 ≤ (endSetPlus O X R q₀ true (ω, ρ)).encard) :
    ∃ m₁ m₂ : ℤ, IsSignPlus O X R q₀ m₁ true (ω, ρ) ∧
      IsSignPlus O X R q₀ m₂ true (ω, ρ) ∧
      cutLT C J ω (X ω ρ m₂) (O.Gp ρ ω (X ω ρ m₂)) (O.Gp ρ ω (X ω ρ m₁)) := by
  have htwo : 1 < (endSetPlus O X R q₀ true (ω, ρ)).encard := lt_of_lt_of_le (by norm_num) hn
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp htwo
  obtain ⟨m, hm, rfl⟩ := ha
  obtain ⟨n, hn, rfl⟩ := hb
  have hnc : ¬ Coalesce (O.Gp ρ ω (X ω ρ m)) (O.Gp ρ ω (X ω ρ n)) :=
    fun h => hab (Quot.sound h)
  have root_ray {x : Vertex} {g : Ray} (h : g ∈ rays ω x) : g ∈ rays ω (g 0) :=
    h.1.symm ▸ h
  rcases PartD.endsLE_or_endsLT hω (root_ray (hE (X ω ρ m)))
    (root_ray (hg (X ω ρ m))) (root_ray (hg (X ω ρ n))) with hle | hlt
  · have hstrict := endsLT_of_endsLE_not_coalesce hle hnc
    exact ⟨n, m, hn, hm, hstrict⟩
  · exact ⟨m, n, hm, hn, by
      have hle : PartD.EndsLE (C.G J.rStar ω (X ω ρ m))
          (O.Gp ρ ω (X ω ρ n)) (O.Gp ρ ω (X ω ρ m)) := by
        rcases hlt with h | h
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr h)
      have ht := (PartD.endsLE_congr (hc (X ω ρ m) (X ω ρ n))
        (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩) (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩)).1 hle
      exact endsLT_of_endsLE_not_coalesce ht (fun h => hnc (PartA.coalesce_symmetric h))⟩

end NoExtremalAux
end AhlbergHoffman.A2.PartF

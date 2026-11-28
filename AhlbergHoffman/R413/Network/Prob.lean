/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Holes
public import AhlbergHoffman.R413.Chunk.Corner
public import AhlbergHoffman.Infra.RayGlue

/-!
# The bad-vertex network: probability estimates and the connection lemma

With `badSet M ω` the set of bad vertices (an incident edge of weight above `M`), and
`4 F(M, ∞) ≤ θ^9`:

* `measure_not_smallAt_le`: if `64 θ ≤ 1/8`, the probability that some bad
  component with more than `h` vertices (or infinite) has `v` in its filled set is at most
  `16 · 2^{-h}`; a union bound over finite sets of vertices follows;
* `measure_badAnimal_le`: if `θ = θ₀²` and `K ≥ 2|Γ|`, the probability of a star
  animal from `p₀` with at least `K` vertices, all bad outside `Γ`, is at most
  `∑_{m} 8 (64 θ₀)^{K + m}`; `badAnimal_of_large` shows that a walk `γ` from `p₀` whose meeting
  components are not finite of total size below `K` produces such an animal with `Γ = supp γ`;
* `lemma2_det`: on the event that every L-shaped coordinate path between points
  of a square of side `v` meets finite components of total size below `K`, any two usable
  vertices of the square are joined by a walk of cost at most `M (2v + 8K)` within sup distance
  `K + 1` of the square.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

/-- The bad vertices of a configuration. -/
def badSet (M : ℝ≥0) (ω : Config) : Set (ℤ × ℤ) := {v | IsBad M ω v}

theorem squareLattice_le_starGraph : squareLattice ≤ starGraph := by
  intro x y h
  rw [adj_iff_coord] at h
  refine ⟨fun hxy => ?_, ?_, ?_⟩
  · rw [hxy] at h; omega
  · rw [abs_le]; omega
  · rw [abs_le]; omega

/-- A walk from `p₀` inside a set, visiting every vertex of a given finite subset. -/
theorem exists_covering_walk {X : Set (ℤ × ℤ)} {p₀ : ℤ × ℤ} (hp₀ : p₀ ∈ X)
    (hconn : ∀ x ∈ X, ∃ w : starGraph.Walk p₀ x, ∀ y ∈ w.support, y ∈ X)
    (T : Finset (ℤ × ℤ)) (hT : ↑T ⊆ X) :
    ∃ (e : ℤ × ℤ) (w : starGraph.Walk p₀ e), (∀ y ∈ w.support, y ∈ X) ∧ ∀ t ∈ T, t ∈ w.support := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨p₀, Walk.nil, by simpa using hp₀, by simp⟩
  | insert t T ht ih =>
    obtain ⟨e, w, hw1, hw2⟩ := ih (fun x hx => hT (by simp [hx]))
    obtain ⟨c, hc⟩ := hconn t (hT (by simp))
    refine ⟨t, (w.append w.reverse).append c, fun y hy => ?_, fun s hs => ?_⟩
    · rcases (Walk.mem_support_append_iff _ _).1 hy with h | h
      · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
        · exact hw1 y h
        · exact hw1 y (by simpa using h)
      · exact hc y h
    · rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact (Walk.mem_support_append_iff _ _).2 (Or.inr c.end_mem_support)
      · exact (Walk.mem_support_append_iff _ _).2
          (Or.inl ((Walk.mem_support_append_iff _ _).2 (Or.inl (hw2 s hs))))

theorem card_support_ge_of_covering {p₀ e : ℤ × ℤ} (w : starGraph.Walk p₀ e) (T : Finset (ℤ × ℤ))
    (hT : ∀ t ∈ T, t ∈ w.support) : T.card ≤ w.support.toFinset.card := by
  classical
  exact Finset.card_le_card fun t ht => List.mem_toFinset.2 (hT t ht)

/-! ### Large holes (2.5), (2.7) -/

variable {M : ℝ≥0}

/-- If a set inside a component has `n` elements, the component of its root is big. -/
theorem bigBad_of_finset {ω : Config} {u : ℤ × ℤ} (hu : u ∈ badSet M ω) (T : Finset (ℤ × ℤ))
    (hT : ↑T ⊆ starComp (badSet M ω) u) : ω ∈ BigBadComponent M T.card u := by
  obtain ⟨e, w, hw1, hw2⟩ := exists_covering_walk (mem_starComp_self hu)
    (fun x hx => starComp_conn hx) T hT
  exact ⟨e, w, fun x hx => starComp_subset u (hw1 x hx),
    card_support_ge_of_covering w T hw2⟩

theorem not_smallAt_subset (h : ℕ) (v : ℤ × ℤ) :
    {ω : Config | ¬ SmallAt (badSet M ω) h v} ⊆
      ⋃ k : ℕ, ⋃ b ∈ supBox v (h + k), BigBadComponent M (h + k + 1) b := by
  classical
  intro ω hω
  simp only [SmallAt, mem_ofPred_eq, not_forall, not_and_or, exists_prop] at hω
  obtain ⟨u, hu, hv, hbig⟩ := hω
  rw [mem_iUnion]
  by_cases hfin : (starComp (badSet M ω) u).Finite
  · have hn : h < (starComp (badSet M ω) u).ncard := by
      rcases hbig with h1 | h1
      · exact absurd hfin h1
      · exact not_le.1 h1
    set n := (starComp (badSet M ω) u).ncard with hndef
    refine ⟨n - h - 1, mem_iUnion₂.2 ⟨u, ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := near_of_mem_fill hfin (mem_starComp_self hu) hv
      rw [abs_le] at h1 h2
      simp only [supBox, Finset.mem_Icc, Prod.le_def]
      omega
    · have := bigBad_of_finset hu hfin.toFinset (by simp)
      rw [← Set.ncard_eq_toFinset_card _ hfin, ← hndef] at this
      rwa [show h + (n - h - 1) + 1 = n by omega]
  · set r := (max |v.1 - u.1| |v.2 - u.2|).toNat with hr
    obtain ⟨T, hT, hTcard⟩ := (Set.not_finite.1 hfin).exists_subset_card_eq (h + r + 1)
    refine ⟨r, mem_iUnion₂.2 ⟨u, ?_, ?_⟩⟩
    · have h1 := le_max_left |v.1 - u.1| |v.2 - u.2|
      have h2 := le_max_right |v.1 - u.1| |v.2 - u.2|
      rw [abs_le] at h1 h2
      simp only [supBox, Finset.mem_Icc, Prod.le_def]
      have : max |v.1 - u.1| |v.2 - u.2| ≤ (r : ℤ) := by rw [hr]; exact Int.self_le_toNat _
      push_cast
      omega
    · have := bigBad_of_finset hu T hT
      rwa [hTcard] at this

theorem card_supBox (v : ℤ × ℤ) (r : ℕ) : (supBox v r).card = (2 * r + 1) ^ 2 := by
  simp only [supBox]
  rw [Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  simp only
  congr 1 <;> omega

theorem sq_le_four_pow (n : ℕ) : (2 * n + 1) ^ 2 ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 4]
    rcases n with _ | n
    · norm_num
    · calc (2 * (n + 1 + 1) + 1) ^ 2 ≤ 4 * (2 * (n + 1) + 1) ^ 2 :=
          Nat.le.intro (k := 12 * n ^ 2 + 28 * n + 11) (by ring)
        _ ≤ 4 * 4 ^ (n + 1 + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (n + 1 + 1) * 4 := mul_comm _ _

/-- The geometric tail bound used for (2.5). -/
theorem tsum_tail_le {x : ℝ≥0∞} (hx : x ≤ 1 / 8) (n : ℕ) :
    ∑' m : ℕ, 8 * x ^ (n + m) ≤ 16 * (1 / 8) ^ n := by
  have hx2 : x ≤ 1 / 2 := hx.trans (by norm_num [ENNReal.div_le_div_left])
  calc ∑' m : ℕ, 8 * x ^ (n + m) = 8 * x ^ n * ∑' m : ℕ, x ^ m := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext m; rw [pow_add]; ring
    _ ≤ 8 * (1 / 8) ^ n * ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m := by gcongr
    _ = 8 * (1 / 8) ^ n * 2 := by rw [ENNReal.tsum_geometric]; norm_num
    _ = 16 * (1 / 8) ^ n := by ring

/-- The probability that `v` lies in the filled set of a bad component with more
than `h` vertices is at most `16 · 2^{-h}`. -/
theorem measure_not_smallAt_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ : ℝ≥0∞} (hθ : 64 * θ ≤ 1 / 8) (hM : 4 * F (Ioi M) ≤ θ ^ 9)
    (h : ℕ) (v : ℤ × ℤ) :
    P {ω : Config | ¬ SmallAt (badSet M ω) h v} ≤ 16 * (1 / 2) ^ h := by
  have hθ1 : θ ≤ 1 := by
    have : θ ≤ 64 * θ := le_mul_of_one_le_left zero_le (by norm_num)
    exact this.trans (hθ.trans (by norm_num [ENNReal.div_le_iff]))
  calc P {ω : Config | ¬ SmallAt (badSet M ω) h v}
      ≤ P (⋃ k : ℕ, ⋃ b ∈ supBox v (h + k), BigBadComponent M (h + k + 1) b) :=
        measure_mono (not_smallAt_subset h v)
    _ ≤ ∑' k : ℕ, ∑ b ∈ supBox v (h + k), P (BigBadComponent M (h + k + 1) b) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => measure_biUnion_finset_le _ _)
    _ ≤ ∑' k : ℕ, ∑ _b ∈ supBox v (h + k), 16 * (1 / 8) ^ (h + k + 1) := by
        refine ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun b _ => ?_
        exact (measure_bigBadComponent_le hP hθ1 hM _ b).trans
          (by simpa [mul_pow, ← pow_add] using tsum_tail_le hθ (h + k + 1))
    _ ≤ ∑' k : ℕ, 16 * (1 / 2) ^ (h + k + 1) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_supBox]
        have hc : (((2 * (h + k) + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ 4 ^ (h + k + 1) := by
          exact_mod_cast sq_le_four_pow (h + k)
        calc (((2 * (h + k) + 1) ^ 2 : ℕ) : ℝ≥0∞) * (16 * (1 / 8) ^ (h + k + 1))
            ≤ 4 ^ (h + k + 1) * (16 * (1 / 8) ^ (h + k + 1)) := by gcongr
          _ = 16 * (4 * (1 / 8)) ^ (h + k + 1) := by rw [mul_pow]; ring
          _ = 16 * (1 / 2) ^ (h + k + 1) := by
              congr 2
              rw [ENNReal.div_eq_inv_mul, mul_one, ENNReal.div_eq_inv_mul, mul_one]
              rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num)]
              rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = 16 * (1 / 2) ^ h := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        calc ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (h + k + 1) = (1 / 2) ^ (h + 1) * ∑' k : ℕ, (1 / 2) ^ k := by
              rw [← ENNReal.tsum_mul_left]; congr 1; ext k; rw [← pow_add]; ring_nf
          _ = (1 / 2) ^ h := by
              rw [ENNReal.tsum_geometric, pow_succ, mul_assoc]
              norm_num
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- **Union bound** over a finite set of vertices. -/
theorem measure_exists_not_smallAt_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {θ : ℝ≥0∞} (hθ : 64 * θ ≤ 1 / 8)
    (hM : 4 * F (Ioi M) ≤ θ ^ 9) (h : ℕ) (V : Finset (ℤ × ℤ)) :
    P {ω : Config | ∃ v ∈ V, ¬ SmallAt (badSet M ω) h v} ≤ V.card * (16 * (1 / 2) ^ h) := by
  have : {ω : Config | ∃ v ∈ V, ¬ SmallAt (badSet M ω) h v} =
      ⋃ v ∈ V, {ω : Config | ¬ SmallAt (badSet M ω) h v} := by ext ω; simp
  rw [this]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ v ∈ V, P {ω : Config | ¬ SmallAt (badSet M ω) h v}
      ≤ ∑ _v ∈ V, 16 * (1 / 2 : ℝ≥0∞) ^ h :=
        Finset.sum_le_sum fun v _ => measure_not_smallAt_le hP hθ hM h v
    _ = V.card * (16 * (1 / 2) ^ h) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The sum estimate (2.8) -/

/-- A star walk from `p₀` with at least `K` distinct vertices, all bad outside `Γ`. -/
def BadAnimal (M : ℝ≥0) (Γ : Finset (ℤ × ℤ)) (K : ℕ) (p₀ : ℤ × ℤ) : Set Config :=
  {ω | ∃ (e : ℤ × ℤ) (w : starGraph.Walk p₀ e), K ≤ w.support.toFinset.card ∧
    ∀ x ∈ w.support, x ∈ Γ ∨ IsBad M ω x}

/-- **Bad animals**: the probability of a star animal with at least `K` vertices, all bad outside `Γ`. -/
theorem measure_badAnimal_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hθ₀ : θ₀ ≤ 1) (hM : 4 * F (Ioi M) ≤ (θ₀ ^ 2) ^ 9)
    (Γ : Finset (ℤ × ℤ)) {K : ℕ} (hK : 2 * Γ.card ≤ K) (p₀ : ℤ × ℤ) :
    P (BadAnimal M Γ K p₀) ≤ ∑' m : ℕ, 8 * (64 * θ₀) ^ (K + m) := by
  classical
  have hθ : θ₀ ^ 2 ≤ 1 := pow_le_one₀ zero_le hθ₀
  have hsub : BadAnimal M Γ K p₀ ⊆ ⋃ m : ℕ, ⋃ A ∈ (animals p₀ (K + m)).filter
      (fun A => A.card = K + m), {ω : Config | ∀ v ∈ A \ Γ, IsBad M ω v} := by
    rintro ω ⟨e, w, hcard, hbad⟩
    refine mem_iUnion.2 ⟨w.support.toFinset.card - K, mem_iUnion₂.2 ⟨w.support.toFinset, ?_, ?_⟩⟩
    · rw [Finset.mem_filter, show K + (w.support.toFinset.card - K) = w.support.toFinset.card by
        omega]
      exact ⟨mem_animals w, rfl⟩
    · intro v hv
      rw [Finset.mem_sdiff, List.mem_toFinset] at hv
      rcases hbad v hv.1 with h | h
      · exact absurd h hv.2
      · exact h
  calc P (BadAnimal M Γ K p₀)
      ≤ ∑' m : ℕ, P (⋃ A ∈ (animals p₀ (K + m)).filter (fun A => A.card = K + m),
          {ω : Config | ∀ v ∈ A \ Γ, IsBad M ω v}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' m : ℕ, 8 * (64 * θ₀) ^ (K + m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        calc P (⋃ A ∈ (animals p₀ (K + m)).filter (fun A => A.card = K + m),
              {ω : Config | ∀ v ∈ A \ Γ, IsBad M ω v})
            ≤ ∑ A ∈ (animals p₀ (K + m)).filter (fun A => A.card = K + m),
                P {ω : Config | ∀ v ∈ A \ Γ, IsBad M ω v} := measure_biUnion_finset_le _ _
          _ ≤ ∑ _A ∈ (animals p₀ (K + m)).filter (fun A => A.card = K + m), θ₀ ^ (K + m) := by
              refine Finset.sum_le_sum fun A hA => ?_
              have hAc := (Finset.mem_filter.1 hA).2
              refine (measure_allBad_le hP hθ hM (A \ Γ)).trans ?_
              have h1 : A.card - Γ.card ≤ (A \ Γ).card := Finset.le_card_sdiff Γ A
              rw [← pow_mul]
              exact pow_le_pow_of_le_one zero_le hθ₀ (by omega)
          _ ≤ (animals p₀ (K + m)).card * θ₀ ^ (K + m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact Finset.filter_subset _ _
          _ ≤ (8 * 64 ^ (K + m) : ℕ) * θ₀ ^ (K + m) := by
              gcongr
              exact_mod_cast card_animals_le p₀ (K + m)
          _ = 8 * (64 * θ₀) ^ (K + m) := by push_cast; rw [mul_pow]; ring

/-- A walk whose meeting bad components are not finite of total size below `K` produces a bad
animal (the union of the walk and these components). -/
theorem badAnimal_of_large {ω : Config} {p₀ q : ℤ × ℤ} (γ : squareLattice.Walk p₀ q) {K : ℕ}
    (h : ¬ ((∀ x ∈ γ.support, x ∈ badSet M ω → (starComp (badSet M ω) x).Finite) ∧
      (compsOf (badSet M ω) γ.support).ncard < K)) :
    ω ∈ BadAnimal M γ.support.toFinset K p₀ := by
  classical
  set Bd := badSet M ω with hBd
  set X : Set (ℤ × ℤ) := {x | x ∈ γ.support} ∪ compsOf Bd γ.support with hX
  have hγw : ∀ x ∈ γ.support, ∃ w : starGraph.Walk p₀ x, ∀ y ∈ w.support, y ∈ γ.support := by
    intro x hx
    refine ⟨(γ.takeUntil x hx).mapLe squareLattice_le_starGraph, fun y hy => ?_⟩
    rw [Walk.support_mapLe_eq_support] at hy
    exact γ.support_takeUntil_subset_support hx hy
  have hconn : ∀ x ∈ X, ∃ w : starGraph.Walk p₀ x, ∀ y ∈ w.support, y ∈ X := by
    rintro x (hx | ⟨y, hy, hyB, hxy⟩)
    · obtain ⟨w, hw⟩ := hγw x hx
      exact ⟨w, fun z hz => Or.inl (hw z hz)⟩
    · obtain ⟨w, hw⟩ := hγw y hy
      obtain ⟨c, hc⟩ := starComp_conn hxy
      refine ⟨w.append c, fun z hz => ?_⟩
      rcases (Walk.mem_support_append_iff _ _).1 hz with h | h
      · exact Or.inl (hw z h)
      · exact Or.inr ⟨y, hy, hyB, hc z h⟩
  -- a finite part of size `K`
  obtain ⟨T, hTX, hTcard⟩ : ∃ T : Finset (ℤ × ℤ), ↑T ⊆ compsOf Bd γ.support ∧ T.card = K := by
    by_cases hfin : ∀ x ∈ γ.support, x ∈ Bd → (starComp Bd x).Finite
    · have hlarge : K ≤ (compsOf Bd γ.support).ncard := by
        by_contra hc; exact h ⟨hfin, not_le.1 hc⟩
      have hAfin := compsOf_finite hfin
      rw [Set.ncard_eq_toFinset_card _ hAfin] at hlarge
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hlarge
      exact ⟨T, fun x hx => (hAfin.mem_toFinset).1 (hT hx), hTc⟩
    · push Not at hfin
      obtain ⟨x, hx, hxB, hinf⟩ := hfin
      obtain ⟨T, hT, hTc⟩ := hinf.exists_subset_card_eq K
      exact ⟨T, fun y hy => ⟨x, hx, hxB, hT hy⟩, hTc⟩
  have hp₀ : p₀ ∈ X := Or.inl γ.start_mem_support
  obtain ⟨e, w, hw1, hw2⟩ := exists_covering_walk hp₀ hconn T (fun x hx => Or.inr (hTX hx))
  refine ⟨e, w, hTcard ▸ card_support_ge_of_covering w T hw2, fun x hx => ?_⟩
  rcases hw1 x hx with h | ⟨y, -, -, hxy⟩
  · exact Or.inl (List.mem_toFinset.2 h)
  · exact Or.inr (starComp_subset y hxy)

/-! ### Lemma 2 -/

/-- The L-shaped coordinate walk from `p` to `q`: horizontal, then vertical. -/
def lWalk (p q : ℤ × ℤ) : squareLattice.Walk p q :=
  (hWalk p.2 p.1 q.1).append (vWalk q.1 p.2 q.2)

theorem length_hWalk (y x₁ x₂ : ℤ) : ((hWalk y x₁ x₂).length : ℤ) = |x₂ - x₁| := by
  unfold hWalk
  split_ifs with h
  · rw [Walk.length_copy, length_seqWalk, abs_of_nonneg (by omega)]; omega
  · rw [Walk.length_reverse, Walk.length_copy, length_seqWalk, abs_of_neg (by omega)]; omega

theorem length_vWalk (x y₁ y₂ : ℤ) : ((vWalk x y₁ y₂).length : ℤ) = |y₂ - y₁| := by
  unfold vWalk
  split_ifs with h
  · rw [Walk.length_copy, length_seqWalk, abs_of_nonneg (by omega)]; omega
  · rw [Walk.length_reverse, Walk.length_copy, length_seqWalk, abs_of_neg (by omega)]; omega

/-- The square `a + [0, v]²`. -/
def sqBox (a : ℤ × ℤ) (v : ℕ) : Set (ℤ × ℤ) :=
  {x | a.1 ≤ x.1 ∧ x.1 ≤ a.1 + v ∧ a.2 ≤ x.2 ∧ x.2 ≤ a.2 + v}

theorem mem_support_lWalk {p q x : ℤ × ℤ} (hx : x ∈ (lWalk p q).support) :
    (x.2 = p.2 ∧ (p.1 ≤ x.1 ∧ x.1 ≤ q.1 ∨ q.1 ≤ x.1 ∧ x.1 ≤ p.1)) ∨
      (x.1 = q.1 ∧ (p.2 ≤ x.2 ∧ x.2 ≤ q.2 ∨ q.2 ≤ x.2 ∧ x.2 ≤ p.2)) := by
  rcases (Walk.mem_support_append_iff _ _).1 hx with h | h
  · exact Or.inl (mem_support_hWalk h)
  · exact Or.inr (mem_support_vWalk h)

theorem card_support_lWalk_le {a p q : ℤ × ℤ} {v : ℕ} (hp : p ∈ sqBox a v) (hq : q ∈ sqBox a v) :
    (lWalk p q).support.toFinset.card ≤ 2 * v + 2 := by
  classical
  have hsub : (lWalk p q).support.toFinset ⊆
      (Finset.Icc (a.1, p.2) (a.1 + v, p.2)) ∪ (Finset.Icc (q.1, a.2) (q.1, a.2 + v)) := by
    intro x hx
    have := mem_support_lWalk (List.mem_toFinset.1 hx)
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    simp only [Finset.mem_union, Finset.mem_Icc, Prod.le_def]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.Icc_prod_def, Finset.Icc_prod_def, Finset.card_product, Finset.card_product]
  simp only [Int.card_Icc, Finset.Icc_self, Finset.card_singleton]
  omega

theorem walkCost_mapLe_le {ω : Config} {p q : ℤ × ℤ} (w : squareLattice.Walk p q)
    (hw : ∀ x ∈ w.support, x ∉ badSet M ω) :
    (walkCost ω (w.mapLe grid_eq_squareLattice.symm.le) : ℝ) ≤ M * w.length := by
  induction w with
  | nil => simp [walkCost]
  | @cons x y z h p ih =>
    have hx : x ∉ badSet M ω := hw x (by simp)
    have ih' := ih fun u hu => hw u (by simp [hu])
    have hedge : ω ⟨s(x, y), grid_eq_squareLattice.symm.le h⟩ ≤ M := by
      by_contra hc
      push Not at hc
      refine hx ⟨_, ?_, hc⟩
      have h' := adj_iff_coord.1 h
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only at h'
      simp only [incEdges, Finset.mem_insert, Finset.mem_singleton]
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; apply Subtype.ext; show s(_, _) = s(_, _); congr 1; ext <;> simp
      · right; left; apply Subtype.ext; show s(_, _) = s(_, _); congr 1; ext <;> simp
      · right; right; left; apply Subtype.ext; show s(_, _) = s(_, _)
        rw [Sym2.eq_swap]; congr 1 <;> ext <;> simp
      · right; right; right; apply Subtype.ext; show s(_, _) = s(_, _)
        rw [Sym2.eq_swap]; congr 1 <;> ext <;> simp
    have e : (Walk.cons h p).mapLe grid_eq_squareLattice.symm.le =
        Walk.cons (grid_eq_squareLattice.symm.le h) (p.mapLe grid_eq_squareLattice.symm.le) := rfl
    rw [e]
    rw [Glue.walkCost_cons, Walk.length_cons]
    push_cast
    have : (ω ⟨s(x, y), grid_eq_squareLattice.symm.le h⟩ : ℝ) ≤ M := by exact_mod_cast hedge
    linarith

/-- **The connection lemma**, deterministic part. -/
theorem lemma2_det {ω : Config} {a : ℤ × ℤ} {v K : ℕ}
    (hG : ∀ p q, p ∈ sqBox a v → q ∈ sqBox a v →
      (∀ x ∈ (lWalk p q).support, x ∈ badSet M ω → (starComp (badSet M ω) x).Finite) ∧
        (compsOf (badSet M ω) (lWalk p q).support).ncard < K)
    {p q : ℤ × ℤ} (hp : p ∈ sqBox a v) (hq : q ∈ sqBox a v)
    (hpC : p ∈ usableSet (badSet M ω)) (hqC : q ∈ usableSet (badSet M ω)) :
    ∃ w : grid.Walk p q, (walkCost ω w : ℝ) ≤ M * (2 * v + 8 * K) ∧
      ∀ x ∈ w.support, a.1 - (K + 1) ≤ x.1 ∧ x.1 ≤ a.1 + v + K + 1 ∧
        a.2 - (K + 1) ≤ x.2 ∧ x.2 ≤ a.2 + v + K + 1 := by
  obtain ⟨hfin, hK⟩ := hG p q hp hq
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_good_detour _ (lWalk p q) le_rfl hpC hqC hfin
  have hlen : (lWalk p q).length ≤ 2 * v := by
    have h1 := length_hWalk p.2 p.1 q.1
    have h2 := length_vWalk q.1 p.2 q.2
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    have : (lWalk p q).length = (hWalk p.2 p.1 q.1).length + (vWalk q.1 p.2 q.2).length :=
      Walk.length_append _ _
    cases abs_cases (q.1 - p.1) <;> cases abs_cases (q.2 - p.2) <;> omega
  refine ⟨w.mapLe grid_eq_squareLattice.symm.le, ?_, fun x hx => ?_⟩
  · refine (walkCost_mapLe_le w hw1).trans ?_
    have : (w.length : ℝ) ≤ 2 * v + 8 * K := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_left this M.2
  · rw [Walk.support_mapLe_eq_support] at hx
    obtain ⟨y, hy, h1, h2⟩ := hw3 x hx
    have hyQ := mem_support_lWalk hy
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    have hK' : ((compsOf (badSet M ω) (lWalk p q).support).ncard : ℤ) < K := by exact_mod_cast hK
    rw [abs_le] at h1 h2
    omega

/-- **The connection lemma**, probability: the failure event of the square has probability at most
`(v + 1)⁴ ∑_m 8 (64 θ₀)^{K + m}` when `K ≥ 4 v + 4`. -/
theorem measure_lemma2_fail_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hθ₀ : θ₀ ≤ 1) (hM : 4 * F (Ioi M) ≤ (θ₀ ^ 2) ^ 9)
    (a : ℤ × ℤ) (v : ℕ) {K : ℕ} (hK : 4 * v + 4 ≤ K) :
    P {ω : Config | ¬ ∀ p q, p ∈ sqBox a v → q ∈ sqBox a v →
      (∀ x ∈ (lWalk p q).support, x ∈ badSet M ω → (starComp (badSet M ω) x).Finite) ∧
        (compsOf (badSet M ω) (lWalk p q).support).ncard < K} ≤
      ((v + 1) ^ 2) ^ 2 * ∑' m : ℕ, 8 * (64 * θ₀) ^ (K + m) := by
  classical
  set Q : Finset (ℤ × ℤ) := Finset.Icc a (a.1 + v, a.2 + v) with hQ
  have hQmem : ∀ x, x ∈ sqBox a v → x ∈ Q := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [hQ, Finset.mem_Icc, Prod.le_def]
    omega
  have hQcard : Q.card = (v + 1) ^ 2 := by
    rw [hQ, Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
    simp only
    congr 1 <;> omega
  have hsub : {ω : Config | ¬ ∀ p q, p ∈ sqBox a v → q ∈ sqBox a v →
      (∀ x ∈ (lWalk p q).support, x ∈ badSet M ω → (starComp (badSet M ω) x).Finite) ∧
        (compsOf (badSet M ω) (lWalk p q).support).ncard < K} ⊆
      ⋃ p ∈ Q, ⋃ q ∈ Q, if p ∈ sqBox a v ∧ q ∈ sqBox a v then
        BadAnimal M (lWalk p q).support.toFinset K p else ∅ := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall] at hω
    obtain ⟨p, q, hp, hq, h⟩ := hω
    refine mem_iUnion₂.2 ⟨p, hQmem p hp, mem_iUnion₂.2 ⟨q, hQmem q hq, ?_⟩⟩
    rw [ite_eq_left ⟨hp, hq⟩]
    exact badAnimal_of_large (lWalk p q) h
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ p ∈ Q, P (⋃ q ∈ Q, if p ∈ sqBox a v ∧ q ∈ sqBox a v then
        BadAnimal M (lWalk p q).support.toFinset K p else ∅)
      ≤ ∑ p ∈ Q, ∑ q ∈ Q, P (if p ∈ sqBox a v ∧ q ∈ sqBox a v then
        BadAnimal M (lWalk p q).support.toFinset K p else ∅) :=
        Finset.sum_le_sum fun p _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ Q, ∑ _q ∈ Q, ∑' m : ℕ, 8 * (64 * θ₀) ^ (K + m) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · exact measure_badAnimal_le hP hθ₀ hM _ (by
            have := card_support_lWalk_le h.1 h.2; omega) p
        · simp
    _ = ((v + 1) ^ 2) ^ 2 * ∑' m : ℕ, 8 * (64 * θ₀) ^ (K + m) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hQcard]
        push_cast
        ring

end AhlbergHoffman.R413

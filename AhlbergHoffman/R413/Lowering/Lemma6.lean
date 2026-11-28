/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.Coupling
public import AhlbergHoffman.R413.Lowering.HighEdges
public import AhlbergHoffman.R413.Travel.ShortCross
public import AhlbergHoffman.R413.Network.Bad

/-!
# The long-crossing lemma from the fast-crossing lemma

* `fastEvent`, `Lemma5Statement`: the fast-crossing event and the fast-crossing lemma;
* `measure_crossEvent_le`: at one scale, `P(E(s, n)) ≤ P(few high edges) + e^{-θHs/8} +
  P(F_s)^{1/2} (1 + ε² κ)^{|T|/2}` with `ε = H s / n` (witness selection,
  random lowering, binomial saving and change of measure);
* `lemma6Statement_of`: the fast-crossing lemma implies the long-crossing lemma;
* `goodScaleStatement_of_lemma5_lemma8`: the fast-crossing lemma and the deficient-path lemma give the
  good-scale statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.R413.WeightedBK

/-! ### The region `D(s, n)` as finite sets -/

/-- The vertices of `D(s, n)`, as a finite set. -/
noncomputable def vdFinset (b : ℝ) (s n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (2 * n)).biUnion fun x =>
    (Finset.Icc ⌈b * x - 8 * s⌉ ⌊b * x + 8 * s⌋).image fun y => (x, y)

theorem mem_vdFinset {b : ℝ} {s n : ℕ} {y : ℤ × ℤ} (hy : y ∈ DRegion b s n) :
    y ∈ vdFinset b s n := by
  obtain ⟨h1, h2, h3⟩ := hy
  simp only [vdFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  refine ⟨y.1, ⟨h1, h2⟩, y.2, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, rfl⟩ <;>
    · simp only [rc] at h3; rw [abs_le] at h3; linarith [h3.1, h3.2]

theorem card_vdFinset_le (b : ℝ) (s n : ℕ) :
    (vdFinset b s n).card ≤ (3 * n + 1) * (16 * s + 1) := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ Finset.Icc (-(n : ℤ)) (2 * n),
        ((Finset.Icc ⌈b * x - 8 * s⌉ ⌊b * x + 8 * s⌋).image fun y => (x, y)).card
      ≤ ∑ _x ∈ Finset.Icc (-(n : ℤ)) (2 * n), (16 * s + 1) := by
        refine Finset.sum_le_sum fun x _ => Finset.card_image_le.trans ?_
        rw [Int.card_Icc]
        have h1 := Int.le_ceil (b * x - 8 * s)
        have h2 := Int.floor_le (b * x + 8 * s)
        have h3 : ((⌊b * x + 8 * s⌋ - ⌈b * x - 8 * s⌉ : ℤ) : ℝ) ≤ 16 * s := by push_cast; linarith
        have h4 : ⌊b * x + 8 * s⌋ - ⌈b * x - 8 * s⌉ ≤ 16 * (s : ℤ) := by exact_mod_cast h3
        omega
    _ = (3 * n + 1) * (16 * s + 1) := by
        rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
        congr 1
        omega

/-- The edges incident to `D(s, n)`. -/
noncomputable def tFinset (b : ℝ) (s n : ℕ) : Finset Edge :=
  open Classical in (vdFinset b s n).biUnion incEdges

theorem card_tFinset_le (b : ℝ) (s n : ℕ) :
    (tFinset b s n).card ≤ 4 * ((3 * n + 1) * (16 * s + 1)) := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ v ∈ vdFinset b s n, (incEdges v).card ≤ ∑ _v ∈ vdFinset b s n, 4 :=
        Finset.sum_le_sum fun v _ => card_incEdges_le v
    _ ≤ 4 * ((3 * n + 1) * (16 * s + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left 4 (card_vdFinset_le b s n)

theorem toEdge_mem_incEdges {x y : ℤ × ℤ} (h : grid.Adj x y) : toEdge x y ∈ incEdges x := by
  rw [toEdge_dart h]
  rcases grid_adj_iff.1 h with rfl | rfl | rfl | rfl
  · simp [incEdges, hEdge]
  · simp [incEdges, vEdge]
  · simp only [incEdges, Finset.mem_insert, Finset.mem_singleton]
    right; right; left
    apply Subtype.ext
    show s(_, _) = s(_, _)
    rw [Sym2.eq_swap]; congr 1 <;> simp
  · simp only [incEdges, Finset.mem_insert, Finset.mem_singleton]
    right; right; right
    apply Subtype.ext
    show s(_, _) = s(_, _)
    rw [Sym2.eq_swap]; congr 1 <;> simp

theorem segEdges_subset_tFinset {b : ℝ} {s n : ℕ} {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l)
    (hD : ∀ k ≤ l, z k ∈ DRegion b s n) : segEdges z 0 l ⊆ tFinset b s n := by
  classical
  intro e he
  simp only [segEdges, Finset.mem_image, Finset.mem_Ico] at he
  obtain ⟨k, ⟨-, hk⟩, rfl⟩ := he
  rw [tFinset, Finset.mem_biUnion]
  exact ⟨z k, mem_vdFinset (hD k hk.le), toEdge_mem_incEdges (hz k hk)⟩

/-- Loop erasure inside a set. -/
theorem exists_simple_in (ω : Config) {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l)
    (S : Set (ℤ × ℤ)) (hS : ∀ k ≤ l, z k ∈ S) :
    ∃ (z' : ℕ → ℤ × ℤ) (l' : ℕ), IsLPath z' l' ∧ IsSimpleOn z' l' ∧ z' 0 = z 0 ∧
      z' l' = z l ∧ (∀ k ≤ l', z' k ∈ S) ∧ segCost ω z' 0 l' ≤ segCost ω z 0 l := by
  classical
  have hz' : ∀ k < l, grid.Adj (z k) (z (k + 1)) := hz
  set w := walkOfSeq z l hz'
  set p := w.bypass
  obtain ⟨h1, h2, h3, h4, h5⟩ := walk_toSeq ω p
  refine ⟨p.getVert, p.length, h1, ?_, h2, h3, fun k _ => ?_, ?_⟩
  · intro i hi j hj h
    exact w.bypass_isPath.getVert_injOn (Set.mem_ofPred.2 hi) (Set.mem_ofPred.2 hj) h
  · have := w.support_bypass_subset_support (h4 k)
    rw [support_walkOfSeq z l hz', List.mem_map] at this
    obtain ⟨j, hj, hjk⟩ := this
    rw [← hjk]; exact hS j (by rw [List.mem_range] at hj; omega)
  · rw [h5, ← walkCost_walkOfSeq ω z l hz']
    exact_mod_cast walkCost_bypass_le ω w

/-! ### Lemma 5 -/

/-- **The fast-crossing event**: a lattice path from the column `x = 0` to the column `x = n` inside
`{-A n ≤ x ≤ (1 + A) n, |r| ≤ R s}` with `H(P) < -εs` for the functional `linZ m₀ a b`. -/
def fastEvent (m₀ a b A R ε : ℝ) (s n : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧ (z 0).1 = 0 ∧ (z l).1 = n ∧
    (∀ k ≤ l, -(A * n) ≤ ((z k).1 : ℝ) ∧ ((z k).1 : ℝ) ≤ (1 + A) * n ∧ |rc b (z k)| ≤ R * s) ∧
    segCost ω z 0 l < linZ m₀ a b (z l) - linZ m₀ a b (z 0) - ε * s}

/-- **The fast-crossing lemma**: fast crossings of polynomial length are rare. -/
def Lemma5Statement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 → ∀ a : ℝ, (a = aLeft μ.1 b ∨ a = aRight μ.1 b) →
        ∀ A R ε : ℝ, 0 < A → 0 < R → 0 < ε → ∀ C₀ : ℕ, ∀ δ : ℝ≥0∞, 0 < δ →
          ∃ s₀ D₀ : ℕ, ∀ s n : ℕ, s₀ ≤ s → D₀ * s ≤ n → n ≤ s ^ C₀ →
            P (fastEvent (μ.1 (dirVec b)) a b A R ε s n) ≤ δ

/-! ### The simple crossings of `D(s, n)` -/

/-- Simple crossings of `D(s, n)`, weighted by their `H_+ < -s` bound. -/
def famF (m₀ aR b : ℝ) (s n : ℕ) : Set (Finset Edge × ℝ) :=
  {w | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧ IsSimpleOn z l ∧ (z 0).1 = 0 ∧ (z l).1 = n ∧
    (∀ k ≤ l, z k ∈ DRegion b s n) ∧
    w = (segEdges z 0 l, linZ m₀ aR b (z l) - linZ m₀ aR b (z 0) - s)}

theorem famF_subset {m₀ aR b : ℝ} {s n : ℕ} : ∀ w ∈ famF m₀ aR b s n, w.1 ⊆ tFinset b s n := by
  rintro w ⟨z, l, hz, -, -, -, hD, rfl⟩
  exact segEdges_subset_tFinset hz hD

theorem famF_finite (m₀ aR b : ℝ) (s n : ℕ) : (famF m₀ aR b s n).Finite := by
  classical
  refine Set.Finite.subset ((tFinset b s n).powerset ×ˢ
    ((vdFinset b s n ×ˢ vdFinset b s n).image fun pq =>
      linZ m₀ aR b pq.2 - linZ m₀ aR b pq.1 - s)).finite_toSet ?_
  rintro w ⟨z, l, hz, -, -, -, hD, rfl⟩
  simp only [Finset.coe_product, Finset.coe_powerset, mem_prod, mem_preimage, mem_powerset_iff,
    Finset.coe_subset, Finset.coe_image, mem_image, Finset.mem_coe]
  exact ⟨segEdges_subset_tFinset hz hD, (z 0, z l),
    ⟨mem_vdFinset (hD 0 (Nat.zero_le _)), mem_vdFinset (hD l le_rfl)⟩, rfl⟩

theorem pathEvent_famF_subset {m₀ aR b : ℝ} {s n : ℕ} :
    pathEvent (famF m₀ aR b s n) ⊆ fastEvent m₀ aR b 1 8 1 s n := by
  rintro ω ⟨w, ⟨z, l, hz, hsimp, h0, hl, hD, rfl⟩, hlt⟩
  refine ⟨z, l, hz, h0, hl, fun k hk => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hD k hk
    refine ⟨?_, ?_, by linarith⟩
    · have : ((-(n : ℤ) : ℤ) : ℝ) ≤ (z k).1 := by exact_mod_cast h1
      push_cast at this; linarith
    · have : ((z k).1 : ℝ) ≤ ((2 * n : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
  · rw [sum_segEdges hz hsimp ω le_rfl] at hlt
    simpa using hlt

end AhlbergHoffman.R413

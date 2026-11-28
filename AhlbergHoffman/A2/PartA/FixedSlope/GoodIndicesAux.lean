/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.PartA.FamilyBusemannAux
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Good boundary indices for a fixed half-plane

For a covariant coalescing family, the boundary roots whose canonical rays stay in a fixed
half-plane form a nonempty, shift-stationary subset of the boundary indices. It is therefore
unbounded in both directions almost surely.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem fixed_normal_step_abs (n : Z2) (hn : n ∈ eightNormals)
    {x y : Z2} (hxy : grid.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  obtain ⟨d, hd⟩ := R418.Exist.exists_unitVec_of_adj hxy
  rw [hd]
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases d <;>
    norm_num [normalCoord, Planar.unitVec]

private theorem fixed_boundary_index (n a : Z2) (hn : n ∈ eightNormals)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (z : Z2) (hz : normalCoord n z = normalCoord n (p 0 : Z2)) :
    ∃ i : ℤ, (p i : Z2) = z := by
  have hp0 := hp 0
  rw [hp0] at hz
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 = a.1 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.1 - z.1, ?_⟩
    have hz' : z.2 = a.2 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (a.1 - z.1)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : z.1 = a.1 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨z.1 - a.1, ?_⟩
    have hz' : z.2 = a.2 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (z.1 - a.1)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 + z.2 = a.1 + a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 - z.2 = a.1 - a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : -z.1 + z.2 = -a.1 + a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : -z.1 - z.2 = -a.1 - a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]

private theorem fixed_boundary_level (n a : Z2) (hn : n ∈ eightNormals)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) (j : ℤ) :
    normalCoord n (p j : Z2) = normalCoord n a + cutThickness n := by
  rw [hp j]
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fixedBoundaryPoint, cutThickness, normalCoord, fixedTau] <;> ring

private theorem fixed_good_nonempty_of_escape
    {G : Config → Z2 → ℕ → Z2} {n a : Z2} (hn : n ∈ eightNormals)
    {p : ℤ → fixedHalfPlane n a} (hp : fixedBoundaryParam n a p)
    {ω : Config} (hω : IsMetricConfig ω)
    (hrays : ∀ x, G ω x ∈ rays ω x) (hcoal : ∀ x y, Coalesce (G ω x) (G ω y))
    (hforward : ∀ x : Z2, Tendsto (fun k => normalCoord n (G ω x k)) atTop atTop) :
    ∃ i : ℤ, fixedGood (G ω) p i := by
  classical
  let m : ℤ := normalCoord n a
  let f : ℕ → ℤ := fun k => normalCoord n (G ω (p 0 : Z2) k)
  have hstep : ∀ k, |f (k + 1) - f k| ≤ 1 := by
    intro k
    obtain ⟨hadj, -⟩ := (hrays (p 0 : Z2)).2
    exact fixed_normal_step_abs n hn (hadj k)
  have hesc := hforward (p 0 : Z2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_atTop.1 hesc) (m + 1))
  have hfinite : {k : ℕ | f k ≤ m}.Finite := by
    apply (Set.finite_Iio N).subset
    intro k hk
    by_contra hnot
    have hNk : N ≤ k := Nat.le_of_not_gt hnot
    change f k ≤ m at hk
    have hN' : m + 1 ≤ f k := by simpa [f] using hN k hNk
    omega
  by_cases hnonempty : {k : ℕ | f k ≤ m}.Nonempty
  · let s := hfinite.toFinset
    have hs : s.Nonempty := by
      rcases hnonempty with ⟨k, hk⟩
      exact ⟨k, by simpa [s] using hfinite.mem_toFinset.2 hk⟩
    obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image s id hs
    have hK : f K ≤ m := by
      simpa [s] using hfinite.mem_toFinset.1 hKmem
    have hmax : ∀ l, f l ≤ m → l ≤ K := by
      intro l hl
      have hlmem : l ∈ s := by
        simpa [s] using hfinite.mem_toFinset.2 hl
      exact hKmax l hlmem
    have hKnext : m < f (K + 1) := by
      by_contra hnot
      have hle : f (K + 1) ≤ m := le_of_not_gt hnot
      have hleK := hmax (K + 1) hle
      omega
    have hdiff := abs_le.mp (hstep K)
    have hKexact : f K = m := by omega
    have hnext : f (K + 1) = m + 1 := by omega
    have htail : ∀ l, K < l → m < f l := by
      intro l hl
      have hnot : ¬ f l ≤ m := by
        intro hle
        have hleK := hmax l hle
        omega
      omega
    by_cases hdiag : cutThickness n = 1
    · have hnext' : f (K + 1) = m + 1 := hnext
      have hplevel : normalCoord n (p 0 : Z2) = m + 1 := by
        have h := fixed_boundary_level n a hn p hp 0
        simpa [m, hdiag] using h
      have hlevel : normalCoord n (G ω (p 0 : Z2) (K + 1)) =
          normalCoord n (p 0 : Z2) := by
        change f (K + 1) = normalCoord n (p 0 : Z2)
        rw [hnext', hplevel]
      obtain ⟨i, hi⟩ := fixed_boundary_index n a hn p hp
        (G ω (p 0 : Z2) (K + 1)) hlevel
      refine ⟨i, ?_⟩
      intro j
      have heq := coalescingFamily_tail_eq hω hrays hcoal (p 0 : Z2) (K + 1)
      change G ω (p i : Z2) j ∈ fixedHalfPlane n a
      rw [hi, heq]
      simp only [fixedHalfPlane, Set.mem_ofPred_eq]
      change m ≤ f (K + 1 + j)
      by_cases hj : j = 0
      · subst j
        simp only [Nat.add_zero]
        omega
      · have hlt : K < K + 1 + j := by omega
        exact le_of_lt (htail (K + 1 + j) hlt)
    · have hlevel : normalCoord n (G ω (p 0 : Z2) K) =
          normalCoord n (p 0 : Z2) := by
        have hthick : cutThickness n = 0 := by
          by_cases hc : n.1 = 0 ∨ n.2 = 0
          · simp [cutThickness, hc]
          · have hone : cutThickness n = 1 := by simp [cutThickness, hc]
            omega
        have hplevel := fixed_boundary_level n a hn p hp 0
        change f K = normalCoord n (p 0 : Z2)
        rw [hKexact]
        simpa [m, hthick] using hplevel.symm
      obtain ⟨i, hi⟩ := fixed_boundary_index n a hn p hp (G ω (p 0 : Z2) K) hlevel
      refine ⟨i, ?_⟩
      intro j
      have heq := coalescingFamily_tail_eq hω hrays hcoal (p 0 : Z2) K
      change G ω (p i : Z2) j ∈ fixedHalfPlane n a
      rw [hi, heq]
      simp only [fixedHalfPlane, Set.mem_ofPred_eq]
      change m ≤ f (K + j)
      by_cases hj : j = 0
      · subst j
        simp only [Nat.add_zero]
        omega
      · have hlt : K < K + j := by omega
        exact le_of_lt (htail (K + j) hlt)
  · have hall : ∀ k, m < f k := by
      intro k
      have hk' : ¬ f k ≤ m := by
        intro hle
        exact hnonempty ⟨k, hle⟩
      omega
    refine ⟨0, ?_⟩
    intro j
    change normalCoord n a ≤ f j
    exact le_of_lt (hall j)

private theorem ae_good_unbounded_below
    (P : Measure Config) [IsProbabilityMeasure P] (T : Config → Config)
    (hT : MeasurePreserving T P P) (E : Config → ℤ → Prop)
    (hEm : ∀ i, MeasurableSet {ω | E ω i})
    (hcov : ∀ᵐ ω ∂P, ∀ i, E (T ω) i ↔ E ω (i + 1))
    (hnonempty : ∀ᵐ ω ∂P, ∃ i, E ω i) :
    ∀ᵐ ω ∂P, ∀ b : ℤ, ∃ i < b, E ω i := by
  classical
  let L : ℤ → Set Config := fun i =>
    {ω | E ω i ∧ ∀ j, j < i → ¬ E ω j}
  have hLdesc (i : ℤ) :
      L i = {ω | E ω i} ∩ ⋂ j : ℤ, if j < i then {ω | E ω j}ᶜ else univ := by
    ext ω
    simp [L]
  have hLm : ∀ i, MeasurableSet (L i) := by
    intro i
    rw [hLdesc]
    exact (hEm i).inter (MeasurableSet.iInter fun j => by
      by_cases hji : j < i <;> simp [hji, hEm j])
  have hLcov (i : ℤ) : T ⁻¹' L i =ᵐ[P] L (i + 1) := by
    filter_upwards [hcov] with ω hω
    apply propext
    change (E (T ω) i ∧ ∀ j, j < i → ¬ E (T ω) j) ↔
      (E ω (i + 1) ∧ ∀ j, j < i + 1 → ¬ E ω j)
    constructor
    · rintro ⟨hi, hmin⟩
      refine ⟨(hω i).1 hi, ?_⟩
      intro j hj hjgood
      have hj' : j - 1 < i := by omega
      have hjgood' : E ω (j - 1 + 1) := by
        simpa only [show j - 1 + 1 = j by omega] using hjgood
      have htr : E (T ω) (j - 1) := (hω (j - 1)).2 hjgood'
      exact hmin (j - 1) hj' htr
    · rintro ⟨hi, hmin⟩
      refine ⟨(hω i).2 hi, ?_⟩
      intro j hj hjgood
      have hj' : j + 1 < i + 1 := by omega
      exact hmin (j + 1) hj' ((hω j).1 hjgood)
  have hmeasure : ∀ i, P (L (i + 1)) = P (L i) := by
    intro i
    calc
      P (L (i + 1)) = P (T ⁻¹' L i) := (measure_congr (hLcov i)).symm
      _ = P (L i) := hT.measure_preimage (hLm i).nullMeasurableSet
  have hconst : ∀ i, P (L i) = P (L 0) := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ i hi => exact (hmeasure i).trans hi
    | pred i hi =>
        have hstep := hmeasure (-i - 1)
        have hstep' : P (L (-i)) = P (L (-i - 1)) := by simpa using hstep
        exact hstep'.symm.trans hi
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) L) := by
    intro i j hij
    show P (L i ∩ L j) = 0
    apply measure_mono_null (t := (∅ : Set Config))
    · rintro ω ⟨hi, hj⟩
      simp only [L, Set.mem_ofPred_eq] at hi hj
      by_cases hlt : i < j
      · exact hj.2 i hlt hi.1
      · have hlt' : j < i := by omega
        exact hi.2 j hlt' hj.1
    · simp
  have hsum : P (⋃ i, L i) = ∑' _ : ℤ, P (L 0) := by
    rw [measure_iUnion₀ hdisj (fun i => (hLm i).nullMeasurableSet)]
    exact tsum_congr fun i => hconst i
  have hzero : P (L 0) = 0 := by
    by_contra hne
    have htop : (∑' _ : ℤ, P (L 0)) = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hne
    have hle := prob_le_one (μ := P) (s := ⋃ i, L i)
    rw [hsum, htop] at hle
    simp at hle
  have hUnionZero : P (⋃ i, L i) = 0 := by
    rw [hsum, hzero]
    simp
  have hnoLeast : ∀ᵐ ω ∂P, ω ∉ ⋃ i, L i :=
    (measure_eq_zero_iff_ae_notMem).1 hUnionZero
  filter_upwards [hnonempty, hnoLeast] with ω hω hno b
  by_contra hnot
  let S : Set ℤ := {i | E ω i}
  have hS : S.Nonempty := by
    rcases hω with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hbdd : ∀ i ∈ S, b ≤ i := by
    intro i hi
    by_contra hbi
    have hib : i < b := by omega
    exact hnot ⟨i, hib, hi⟩
  obtain ⟨i₀, hi₀, hleast⟩ := Int.exists_least_of_bdd ⟨b, hbdd⟩ hS
  have hmin : ∀ j, j < i₀ → ¬ E ω j := by
    intro j hj hjE
    have hji := hleast j hjE
    omega
  have hmem : ω ∈ L i₀ := by
    exact ⟨hi₀, hmin⟩
  exact hno (Set.mem_iUnion.2 ⟨i₀, hmem⟩)

private theorem fixedGood_covariant_plus
    (P : Measure Config) {G : Config → Z2 → ℕ → Z2} (hG : IsCoalescingFamily P G)
    (n a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    ∀ᵐ ω ∂P, ∀ i : ℤ,
      fixedGood (G (latticeShift (fixedTau n) ω)) p i ↔ fixedGood (G ω) p (i + 1) := by
  have hτ : normalCoord n (fixedTau n) = 0 := by
    simp [normalCoord]
    ring
  have hpstep (i : ℤ) :
      (p (i + 1) : Z2) = (p i : Z2) + fixedTau n := by
    rw [hp (i + 1), hp i]
    simp only [fixedBoundaryPoint]
    rw [add_zsmul, one_zsmul]
    abel
  filter_upwards [hG.2.2.1] with ω hcov
  intro i
  have hseq : G (latticeShift (fixedTau n) ω) (p i : Z2) =
      fun k => G ω (p (i + 1) : Z2) k - fixedTau n := by
    rw [hcov (p i : Z2) (fixedTau n), ← hpstep i]
  change (∀ k, G (latticeShift (fixedTau n) ω) (p i : Z2) k ∈ fixedHalfPlane n a) ↔
    ∀ k, G ω (p (i + 1) : Z2) k ∈ fixedHalfPlane n a
  rw [hseq]
  constructor
  · intro h k
    have hk := h k
    change normalCoord n a ≤ normalCoord n
      (G ω (p (i + 1) : Z2) k - fixedTau n) at hk
    have heq : normalCoord n
        (G ω (p (i + 1) : Z2) k - fixedTau n) =
        normalCoord n (G ω (p (i + 1) : Z2) k) := by
      simp [normalCoord]
      ring
    rw [heq] at hk
    simpa [fixedHalfPlane] using hk
  · intro h k
    have hk := h k
    change normalCoord n a ≤ normalCoord n (G ω (p (i + 1) : Z2) k) at hk
    have heq : normalCoord n
        (G ω (p (i + 1) : Z2) k - fixedTau n) =
        normalCoord n (G ω (p (i + 1) : Z2) k) := by
      simp [normalCoord]
      ring
    change normalCoord n a ≤ normalCoord n
      (G ω (p (i + 1) : Z2) k - fixedTau n)
    rw [heq]
    exact hk

private theorem fixedGood_covariant_minus
    (P : Measure Config) {G : Config → Z2 → ℕ → Z2} (hG : IsCoalescingFamily P G)
    (n a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) :
    ∀ᵐ ω ∂P, ∀ i : ℤ,
      fixedGood (G (latticeShift (-fixedTau n) ω)) p i ↔ fixedGood (G ω) p (i - 1) := by
  have hτ : normalCoord n (fixedTau n) = 0 := by
    simp [normalCoord]
    ring
  have hpstepPlus (i : ℤ) :
      (p (i + 1) : Z2) = (p i : Z2) + fixedTau n := by
    rw [hp (i + 1), hp i]
    simp only [fixedBoundaryPoint]
    rw [add_zsmul, one_zsmul]
    abel
  have hpstep (i : ℤ) : (p (i - 1) : Z2) = (p i : Z2) - fixedTau n := by
    have h := hpstepPlus (i - 1)
    have hi : (i - 1) + 1 = i := by omega
    rw [hi] at h
    calc
      (p (i - 1) : Z2) = (p (i - 1) : Z2) + fixedTau n - fixedTau n := by abel
      _ = (p i : Z2) - fixedTau n := by rw [h]
  filter_upwards [hG.2.2.1] with ω hcov
  intro i
  have hseq : G (latticeShift (-fixedTau n) ω) (p i : Z2) =
      fun k => G ω (p (i - 1) : Z2) k + fixedTau n := by
    rw [hcov (p i : Z2) (-fixedTau n)]
    funext k
    have hroot : (p i : Z2) + (-fixedTau n) = (p (i - 1) : Z2) := by
      simpa [sub_eq_add_neg] using (hpstep i).symm
    rw [hroot]
    simp [fixedTau, sub_eq_add_neg]
  change (∀ k, G (latticeShift (-fixedTau n) ω) (p i : Z2) k ∈ fixedHalfPlane n a) ↔
    ∀ k, G ω (p (i - 1) : Z2) k ∈ fixedHalfPlane n a
  rw [hseq]
  constructor
  · intro h k
    have hk := h k
    change normalCoord n a ≤ normalCoord n
      (G ω (p (i - 1) : Z2) k + fixedTau n) at hk
    have heq : normalCoord n (G ω (p (i - 1) : Z2) k + fixedTau n) =
        normalCoord n (G ω (p (i - 1) : Z2) k) := by
      simp [normalCoord]
      ring
    rw [heq] at hk
    simpa [fixedHalfPlane] using hk
  · intro h k
    have hk := h k
    change normalCoord n a ≤ normalCoord n (G ω (p (i - 1) : Z2) k) at hk
    have heq : normalCoord n (G ω (p (i - 1) : Z2) k + fixedTau n) =
        normalCoord n (G ω (p (i - 1) : Z2) k) := by
      simp [normalCoord]
      ring
    change normalCoord n a ≤ normalCoord n
      (G ω (p (i - 1) : Z2) k + fixedTau n)
    rw [heq]
    exact hk

/-- Almost surely, the canonical coalescing rays have good roots arbitrarily far along both ends
of the fixed boundary. -/
theorem ae_fixed_good_indices
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → Z2 → ℕ → Z2} (hG : IsCoalescingFamily P G)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (hforward : ∀ᵐ ω ∂P, ∀ x : Z2,
      Tendsto (fun k => normalCoord n (G ω x k)) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ b : ℤ,
      (∃ i < b, fixedGood (G ω) p i) ∧ (∃ j > b, fixedGood (G ω) p j) := by
  classical
  let E : Config → ℤ → Prop := fun ω i => fixedGood (G ω) p i
  have hH : MeasurableSet (fixedHalfPlane n a) :=
    (Set.to_countable (fixedHalfPlane n a)).measurableSet
  have hEm : ∀ i, MeasurableSet {ω | E ω i} := by
    intro i
    dsimp only [E]
    have hEq : {ω | fixedGood (G ω) p i} =
        ⋂ k : ℕ, {ω | G ω (p i : Z2) k ∈ fixedHalfPlane n a} := by
      ext ω
      simp [fixedGood]
    rw [hEq]
    exact MeasurableSet.iInter fun k =>
      hH.preimage ((measurable_pi_iff.mp ((measurable_pi_iff.mp hG.1) (p i : Z2))) k)
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω :=
    AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hnonempty : ∀ᵐ ω ∂P, ∃ i, E ω i := by
    filter_upwards [hmetric, hG.2.1, hG.2.2.2, hforward] with ω hω hrays hcoal hf
    exact fixed_good_nonempty_of_escape hn hp hω hrays hcoal hf
  let T : Config → Config := latticeShift (fixedTau n)
  have hT : MeasurePreserving T P P := by
    dsimp [T]
    rw [AhlbergHoffman.A2.latticeShift_eq_shift]
    exact hP.ergodic.1.measurePreserving_shift (fixedTau n)
  have hcov : ∀ᵐ ω ∂P, ∀ i, E (T ω) i ↔ E ω (i + 1) := by
    simpa [E, T] using fixedGood_covariant_plus P hG n a p hp
  have hbelow := ae_good_unbounded_below P T hT E hEm hcov hnonempty
  let Tm : Config → Config := latticeShift (-fixedTau n)
  let Er : Config → ℤ → Prop := fun ω i => E ω (-i)
  have hEmr : ∀ i, MeasurableSet {ω | Er ω i} := by
    intro i
    simpa [Er] using hEm (-i)
  have hcovr : ∀ᵐ ω ∂P, ∀ i, Er (Tm ω) i ↔ Er ω (i + 1) := by
    filter_upwards [fixedGood_covariant_minus P hG n a p hp] with ω hω
    intro i
    change fixedGood (G (Tm ω)) p (-i) ↔ fixedGood (G ω) p (-(i + 1))
    have hi : -i - 1 = -(i + 1) := by omega
    simpa only [hi] using hω (-i)
  have hnonemptyr : ∀ᵐ ω ∂P, ∃ i, Er ω i := by
    filter_upwards [hnonempty] with ω hω
    rcases hω with ⟨i, hi⟩
    exact ⟨-i, by simpa [Er, E] using hi⟩
  have hTm : MeasurePreserving Tm P P := by
    dsimp [Tm]
    rw [AhlbergHoffman.A2.latticeShift_eq_shift]
    exact hP.ergodic.1.measurePreserving_shift (-fixedTau n)
  have habove := ae_good_unbounded_below P Tm hTm Er hEmr hcovr hnonemptyr
  filter_upwards [hbelow, habove] with ω hω hωr
  intro b
  constructor
  · exact hω b
  · rcases hωr (-b) with ⟨i, hi, hgood⟩
    refine ⟨-i, ?_, hgood⟩
    omega

end AhlbergHoffman.A2.PartA

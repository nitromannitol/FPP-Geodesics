/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Local.Events
public import AhlbergHoffman.R413.Network.Exterior

/-!
# Finite-range oriented percolation

If site events `G_v`, `v ∈ ℤ²`, are independent on separated families and each fails
with probability at most a small `ζ`, then with positive probability there is an infinite
oriented path of good sites from `0` with steps `(1, 0)`, `(0, 1)`. We prove the finite form
used in the contradiction in the fast-crossing lemma: for every `t`, with probability at least `1/2` there is an
oriented good path of `t` steps from `0` (`measure_orientedGood_ge`).

**Proof (a Peierls argument along a boundary orbit, replacing a winding-number contour).**
Let `S` be the set of sites reached from `0` by oriented paths whose sites other than the last
are good. A good site of `S` has both forward neighbours in `S`. If there is no good oriented
path of `t` steps, `S` lies in the triangle `x, y ≥ 0`, `x + y ≤ t`, so it is finite. Follow the
orbit of the boundary pair `(0, (0, -1))` of `fill S` under `bsucc` (the boundary successor of
`Network/Boundary`); it is periodic with some period `m`. Along one period the function
`p ↦ p₂ - p₁` of the dual side tails telescopes, so exactly half the pairs `(b, z)` of the orbit
are *forward*: `z = b + (1, 0)` or `z = b + (0, 1)`. For a forward pair, `b ∈ S` and `z ∉ S`, so
`b` is bad. Each site is the inner vertex of at most two forward pairs of the orbit, so at least
`m / 4` distinct sites are bad. The orbit is determined by its `m` turns (three choices each).
Choosing a residue class modulo `K` keeps `m / (4 K²)` sites with independent badness, and the
sum over `m` and the `3^m` turn words is at most `1/2` when `ζ ≤ 2^{-16 K²}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-! ### Oriented paths and the reached set -/

/-- An oriented step: `(1, 0)` or `(0, 1)`. -/
def OStep (x y : ℤ × ℤ) : Prop := y = x + (1, 0) ∨ y = x + (0, 1)

/-- An oriented path of `t` steps from `0` through sites satisfying `G`. -/
def OrientedGood (G : ℤ × ℤ → Prop) (t : ℕ) : Prop :=
  ∃ γ : ℕ → ℤ × ℤ, γ 0 = 0 ∧ (∀ i < t, OStep (γ i) (γ (i + 1))) ∧ ∀ i ≤ t, G (γ i)

/-- The sites reached from `0` by oriented paths whose sites other than the last satisfy `G`. -/
def reach (G : ℤ × ℤ → Prop) : Set (ℤ × ℤ) :=
  {v | ∃ (γ : ℕ → ℤ × ℤ) (k : ℕ), γ 0 = 0 ∧ (∀ i < k, OStep (γ i) (γ (i + 1))) ∧
    (∀ i < k, G (γ i)) ∧ γ k = v}

variable {G : ℤ × ℤ → Prop} {t : ℕ}

theorem zero_mem_reach : (0 : ℤ × ℤ) ∈ reach G :=
  ⟨fun _ => 0, 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h =>
    absurd h (Nat.not_lt_zero _), rfl⟩

theorem add_mem_reach {v e : ℤ × ℤ} (hv : v ∈ reach G) (hG : G v)
    (he : e = (1, 0) ∨ e = (0, 1)) : v + e ∈ reach G := by
  obtain ⟨γ, k, h0, hs, hg, hk⟩ := hv
  refine ⟨fun i => if i ≤ k then γ i else v + e, k + 1, by simp [h0], fun i hi => ?_,
    fun i hi => ?_, by simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [hi.le, Nat.succ_le_of_lt hi, ite_true]; exact hs i hi
    · simp only [le_rfl, ite_true, Nat.not_succ_le_self, ite_false, hk]
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [hi.le, ite_true]; exact hg i hi
    · simp only [le_rfl, ite_true, hk]; exact hG

theorem level_of_oStep {γ : ℕ → ℤ × ℤ} {k : ℕ} (h0 : γ 0 = 0)
    (hs : ∀ i < k, OStep (γ i) (γ (i + 1))) :
    ∀ i ≤ k, 0 ≤ (γ i).1 ∧ 0 ≤ (γ i).2 ∧ (γ i).1 + (γ i).2 = i := by
  intro i hi
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rcases hs i (by omega) with h | h <;> rw [h] <;> simp only [Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> omega

theorem reach_subset (h : ¬ OrientedGood G t) :
    reach G ⊆ {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ t} := by
  rintro v ⟨γ, k, h0, hs, hg, rfl⟩
  obtain ⟨h1, h2, h3⟩ := level_of_oStep h0 hs k le_rfl
  refine ⟨h1, h2, ?_⟩
  by_contra hlt
  exact h ⟨γ, h0, fun i hi => hs i (by omega), fun i hi => hg i (by omega)⟩

theorem reach_finite (h : ¬ OrientedGood G t) : (reach G).Finite := by
  refine (Finset.Icc ((0 : ℤ), (0 : ℤ)) ((t : ℤ), (t : ℤ))).finite_toSet.subset fun v hv => ?_
  obtain ⟨h1, h2, h3⟩ := reach_subset h hv
  simp only [Finset.coe_Icc, mem_Icc, Prod.le_def]
  omega

/-! ### Boundary orbits as turn words -/

/-- The three possible successors of a boundary pair. -/
def bmove (c : Fin 3) (x : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match c with
  | 0 => (x.2 + rot (x.2 - x.1), x.2)
  | 1 => (x.1 + rot (x.2 - x.1), x.2 + rot (x.2 - x.1))
  | 2 => (x.1, x.1 + rot (x.2 - x.1))

open Classical in
/-- The branch taken by `bsucc`. -/
noncomputable def bbranch (S : Set (ℤ × ℤ)) (x : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 3 :=
  if x.2 + rot (x.2 - x.1) ∈ S then 0 else if x.1 + rot (x.2 - x.1) ∈ S then 1 else 2

theorem bsucc_eq_bmove (S : Set (ℤ × ℤ)) (x : (ℤ × ℤ) × (ℤ × ℤ)) :
    bsucc S x = bmove (bbranch S x) x := by
  unfold bsucc bbranch
  split_ifs <;> rfl

/-- The starting pair: the origin and its lower neighbour. -/
def x₀ : (ℤ × ℤ) × (ℤ × ℤ) := ((0, 0), (0, -1))

/-- The pair sequence of a turn word. -/
def trail (c : ℕ → Fin 3) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => x₀
  | k + 1 => bmove (c k) (trail c k)

theorem bseq_eq_trail (S : Set (ℤ × ℤ)) (k : ℕ) :
    bseq S x₀ k = trail (fun i => bbranch S (bseq S x₀ i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bseq_succ, trail, ← ih, bsucc_eq_bmove]

/-- A forward pair `(b, b + (1, 0))` or `(b, b + (0, 1))`. -/
def IsFwd (x : (ℤ × ℤ) × (ℤ × ℤ)) : Prop := x.2 = x.1 + (1, 0) ∨ x.2 = x.1 + (0, 1)

instance (x : (ℤ × ℤ) × (ℤ × ℤ)) : Decidable (IsFwd x) := by unfold IsFwd; infer_instance

/-- The inner vertices of the forward pairs among the first `m` pairs of a turn word. -/
def fwdSet (c : ℕ → Fin 3) (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range m).filter fun k => IsFwd (trail c k)).image fun k => (trail c k).1

/-- Extend a finite turn word by zeros. -/
def extWord {m : ℕ} (c : Fin m → Fin 3) : ℕ → Fin 3 := fun k => if h : k < m then c ⟨k, h⟩ else 0

theorem trail_extWord_eq {m : ℕ} (c : ℕ → Fin 3) :
    ∀ k ≤ m, trail (extWord fun i : Fin m => c i) k = trail c k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trail, ih (by omega), extWord, dite_eq_left_of_eq_true (eq_true (show k < m by omega))]

theorem fwdSet_extWord {m : ℕ} (c : ℕ → Fin 3) :
    fwdSet (extWord fun i : Fin m => c i) m = fwdSet c m := by
  unfold fwdSet
  have h : ∀ k ∈ Finset.range m, trail (extWord fun i : Fin m => c i) k = trail c k :=
    fun k hk => trail_extWord_eq c k (Finset.mem_range.1 hk).le
  rw [Finset.filter_congr fun k hk => by rw [h k hk]]
  exact Finset.image_congr fun k hk => by rw [h k (Finset.mem_filter.1 hk).1]

/-! ### Half of a periodic orbit is forward -/

/-- The dual side of a boundary pair rises by `1` in `y - x` iff the pair is forward. -/
theorem psi_bhead_sub_btail {x : (ℤ × ℤ) × (ℤ × ℤ)} (h : Planar.squareLattice.Adj x.1 x.2) :
    ((bhead x).2 - (bhead x).1) - ((btail x).2 - (btail x).1) = if IsFwd x then 1 else -1 := by
  rw [adj_iff_coord] at h
  obtain ⟨⟨b1, b2⟩, ⟨z1, z2⟩⟩ := x
  simp only at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst z1 z2 <;>
    simp [IsFwd, btail, bhead, Prod.ext_iff] <;> omega

theorem two_mul_card_fwd {S : Set (ℤ × ℤ)} {m : ℕ} (hper : bseq S x₀ m = x₀)
    (hpair : ∀ k, IsBPair S (bseq S x₀ k)) :
    2 * ((Finset.range m).filter fun k => IsFwd (bseq S x₀ k)).card = m := by
  set ψ : ℤ × ℤ → ℤ := fun p => p.2 - p.1
  have htel : ∑ k ∈ Finset.range m, (if IsFwd (bseq S x₀ k) then (1 : ℤ) else -1) = 0 := by
    have : ∀ k ∈ Finset.range m, (if IsFwd (bseq S x₀ k) then (1 : ℤ) else -1) =
        ψ (btail (bseq S x₀ (k + 1))) - ψ (btail (bseq S x₀ k)) := by
      intro k _
      rw [← psi_bhead_sub_btail (hpair k).2.2, bseq_succ, ← bhead_eq_btail_bsucc (hpair k)]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun k => ψ (btail (bseq S x₀ k))), hper,
      bseq_zero, sub_self]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at htel
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.range m) (fun k => IsFwd (bseq S x₀ k))
  rw [Finset.card_range] at hc
  omega

/-! ### The Peierls bound -/

theorem card_le_four_mul_fwdSet {S : Set (ℤ × ℤ)} {m : ℕ} (hper : bseq S x₀ m = x₀)
    (hinj : ∀ i < m, ∀ j < m, bseq S x₀ i = bseq S x₀ j → i = j)
    (hpair : ∀ k, IsBPair S (bseq S x₀ k)) :
    m ≤ 4 * (fwdSet (fun i => bbranch S (bseq S x₀ i)) m).card := by
  classical
  set c : ℕ → Fin 3 := fun i => bbranch S (bseq S x₀ i)
  have htr : ∀ k, trail c k = bseq S x₀ k := fun k => (bseq_eq_trail S k).symm
  set A := (Finset.range m).filter fun k => IsFwd (bseq S x₀ k) with hA
  have hfwd : fwdSet c m = A.image fun k => (bseq S x₀ k).1 := by
    unfold fwdSet
    simp only [htr, hA]
  have h2 := two_mul_card_fwd hper hpair
  rw [← hA] at h2
  have hfib : ∀ v ∈ A.image (fun k => (bseq S x₀ k).1),
      (A.filter fun k => (bseq S x₀ k).1 = v).card ≤ 2 := by
    intro v _
    have hsub : ((A.filter fun k => (bseq S x₀ k).1 = v).image fun k => (bseq S x₀ k).2) ⊆
        {v + (1, 0), v + (0, 1)} := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_filter, hA, Finset.mem_range] at hy
      obtain ⟨k, ⟨⟨-, hk⟩, hkv⟩, rfl⟩ := hy
      rcases hk with h | h <;> rw [h, hkv] <;> simp
    have hinj' : Set.InjOn (fun k => (bseq S x₀ k).2)
        (A.filter fun k => (bseq S x₀ k).1 = v : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter, hA, Finset.mem_range] at hi hj
      exact hinj i hi.1.1 j hj.1.1 (Prod.ext (hi.2.trans hj.2.symm) hij)
    rw [← Finset.card_image_of_injOn hinj']
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have := Finset.card_le_mul_card_image A 2 hfib
  rw [hfwd]
  omega

variable {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- With failure probability at most `2^{-16 K²}` and independence in residue classes
modulo `K`, a finite set of sites is all bad with probability at most `2^{-16 |I|}`. -/
theorem measure_allFail_le (hP : IsIIDWeights P F) {K : ℕ} (hK : 1 ≤ K)
    (Gs : ℤ × ℤ → Set Config) (T : ℤ × ℤ → Set Edge)
    (hT : ∀ v w : ℤ × ℤ, v ≠ w → v.1 % (K : ℤ) = w.1 % (K : ℤ) → v.2 % (K : ℤ) = w.2 % (K : ℤ) →
      Disjoint (T v) (T w))
    (hG : ∀ v, MeasurableSet[csig (T v)] (Gs v))
    (hζ : ∀ v, P (Gs v)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2)) (I : Finset (ℤ × ℤ)) :
    P {ω | ∀ v ∈ I, ω ∉ Gs v} ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * I.card) := by
  classical
  set f : ℤ × ℤ → ℕ × ℕ := fun v => ((v.1 % K).toNat, (v.2 % K).toNat) with hf
  set t : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K with ht
  have hKpos : (0 : ℤ) < K := by exact_mod_cast hK
  have hmaps : ∀ v ∈ I, f v ∈ t := by
    intro v _
    simp only [hf, ht, Finset.mem_product, Finset.mem_range]
    have a1 := Int.emod_nonneg v.1 hKpos.ne'
    have a2 := Int.emod_lt_of_pos v.1 hKpos
    have a3 := Int.emod_nonneg v.2 hKpos.ne'
    have a4 := Int.emod_lt_of_pos v.2 hKpos
    constructor <;> omega
  have htcard : t.card = K ^ 2 := by simp [ht, sq]
  have hP1 : IsProbabilityMeasure P := by
    rw [eq_infinitePi_of_iIndepFun hP.1 hP.2]; infer_instance
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0, mul_zero, pow_zero]; exact prob_le_one
  have hK2 : 0 < K ^ 2 := by positivity
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := (I.card - 1) / K ^ 2) (by
      rw [htcard]
      have := Nat.div_mul_le_self (I.card - 1) (K ^ 2)
      rw [mul_comm] at this
      omega)
  set J := I.filter fun v => f v = c with hJ
  have hJcard : I.card ≤ K ^ 2 * J.card := by
    have h1 : (I.card - 1) / K ^ 2 + 1 ≤ J.card := hc
    have h2 := Nat.lt_div_mul_add (a := I.card - 1) hK2
    have h3 : ((I.card - 1) / K ^ 2 + 1) * K ^ 2 ≤ J.card * K ^ 2 := Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul] at h3
    have h4 : I.card - 1 < J.card * K ^ 2 := lt_of_lt_of_le h2 h3
    rw [mul_comm]
    omega
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  have hprod : P (⋂ v ∈ J, (Gs v)ᶜ) = ∏ v ∈ J, P (Gs v)ᶜ := by
    refine measure_biInter_eq_prod hP J T (fun v hv w hw hvw => ?_) _ fun v _ => (hG v).compl
    have hfv := (Finset.mem_filter.1 hv).2
    have hfw := (Finset.mem_filter.1 hw).2
    refine hT v w hvw ?_ ?_
    · have := congrArg Prod.fst (hfv.trans hfw.symm)
      simp only [hf] at this
      have a1 := Int.emod_nonneg v.1 hKpos.ne'
      have a2 := Int.emod_nonneg w.1 hKpos.ne'
      omega
    · have := congrArg Prod.snd (hfv.trans hfw.symm)
      simp only [hf] at this
      have a1 := Int.emod_nonneg v.2 hKpos.ne'
      have a2 := Int.emod_nonneg w.2 hKpos.ne'
      omega
  calc P {ω | ∀ v ∈ I, ω ∉ Gs v}
      ≤ P (⋂ v ∈ J, (Gs v)ᶜ) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_iInter, mem_compl_iff]
        exact fun v hv => hω v (hJsub hv)
    _ = ∏ v ∈ J, P (Gs v)ᶜ := hprod
    _ ≤ ∏ _v ∈ J, (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2) := Finset.prod_le_prod fun v _ => hζ v
    _ = (2⁻¹ : ℝ≥0∞) ^ (16 * (K ^ 2 * J.card)) := by rw [Finset.prod_const, ← pow_mul, mul_assoc]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * I.card) :=
        pow_le_pow_of_le_one zero_le (by norm_num) (by omega)

theorem two_inv_pow_four_mul (m : ℕ) :
    (3 : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ (4 * m) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * m) := by
  have h3 : (3 : ℝ≥0∞) ^ m ≤ (2 ^ 2 : ℝ≥0∞) ^ m := by gcongr; norm_num
  have e : ((2 : ℝ≥0∞) ^ 2) ^ m * (2⁻¹ : ℝ≥0∞) ^ (4 * m) = (2⁻¹ : ℝ≥0∞) ^ (2 * m) := by
    have h22 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [← pow_mul, show 4 * m = 2 * m + 2 * m by ring, pow_add, ← mul_assoc, ← mul_pow, h22,
      one_pow, one_mul]
  calc (3 : ℝ≥0∞) ^ m * (2⁻¹ : ℝ≥0∞) ^ (4 * m) ≤ ((2 : ℝ≥0∞) ^ 2) ^ m * (2⁻¹ : ℝ≥0∞) ^ (4 * m) :=
        mul_le_mul_left h3 _
    _ = _ := e

theorem tsum_two_inv_pow_le :
    ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * (m + 1)) ≤ 2⁻¹ := by
  calc ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * (m + 1)) ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹) ^ m := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [← pow_add]
        exact pow_le_pow_of_le_one zero_le (by norm_num) (by omega)
    _ = (2⁻¹ : ℝ≥0∞) ^ 2 * 2 := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    _ = 2⁻¹ := by
        rw [sq, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- **Finite-range oriented percolation.** If the site events `Gs v` are measurable for edge
sets `T v` that are disjoint for distinct sites in a common residue class modulo `K`, and each
fails with probability at most `2^{-16 K²}`, then for every `t`, with probability at least `1/2`
there is an oriented path of `t` steps from `0` through good sites. -/
theorem measure_orientedGood_ge (hP : IsIIDWeights P F) {K : ℕ} (hK : 1 ≤ K)
    (Gs : ℤ × ℤ → Set Config) (T : ℤ × ℤ → Set Edge)
    (hT : ∀ v w : ℤ × ℤ, v ≠ w → v.1 % (K : ℤ) = w.1 % (K : ℤ) → v.2 % (K : ℤ) = w.2 % (K : ℤ) →
      Disjoint (T v) (T w))
    (hG : ∀ v, MeasurableSet[csig (T v)] (Gs v))
    (hζ : ∀ v, P (Gs v)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2)) (t : ℕ) :
    2⁻¹ ≤ P {ω | OrientedGood (fun v => ω ∈ Gs v) t} := by
  classical
  have hP1 : IsProbabilityMeasure P := by
    rw [eq_infinitePi_of_iIndepFun hP.1 hP.2]; infer_instance
  -- the events of the union bound
  set E : (m : ℕ) → (Fin (m + 1) → Fin 3) → Set Config := fun m c =>
    if m + 1 ≤ 4 * (fwdSet (extWord c) (m + 1)).card then
      {ω | ∀ v ∈ fwdSet (extWord c) (m + 1), ω ∉ Gs v} else ∅ with hE
  have hEle : ∀ m c, P (E m c) ≤ (2⁻¹ : ℝ≥0∞) ^ (4 * (m + 1)) := by
    intro m c
    simp only [hE]
    split_ifs with h
    · refine (measure_allFail_le hP hK Gs T hT hG hζ _).trans ?_
      exact pow_le_pow_of_le_one zero_le (by norm_num) (by omega)
    · simp
  have hsub : {ω | OrientedGood (fun v => ω ∈ Gs v) t}ᶜ ⊆ ⋃ m, ⋃ c, E m c := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq] at hω
    set S := reach fun v => ω ∈ Gs v with hS
    have hfin : S.Finite := reach_finite hω
    have hx₀ : IsBPair (fill S) x₀ := by
      refine ⟨subset_fill S zero_mem_reach, fun h => h (escapes_down fun u hu => ?_), ?_⟩
      · have := (reach_subset hω hu).2.1
        show (-1 : ℤ) < u.2
        omega
      · rw [adj_iff_coord]; simp [x₀]
    obtain ⟨n, hn0, -, hper, hinj⟩ := exists_period hfin hx₀
    have hpair : ∀ k, IsBPair (fill S) (bseq (fill S) x₀ k) := isBPair_bseq hx₀
    have hcard := card_le_four_mul_fwdSet hper hinj hpair
    set c : ℕ → Fin 3 := fun i => bbranch (fill S) (bseq (fill S) x₀ i)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [mem_iUnion]
    refine ⟨m, fun i => c i, ?_⟩
    simp only [hE, fwdSet_extWord c]
    rw [ite_eq_left hcard]
    intro v hv
    simp only [fwdSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨k, ⟨-, hfw⟩, rfl⟩ := hv
    have htr : trail c k = bseq (fill S) x₀ k := (bseq_eq_trail (fill S) k).symm
    rw [htr] at hfw ⊢
    obtain ⟨hb, hz, -⟩ := hpair k
    have hbS : (bseq (fill S) x₀ k).1 ∈ S := IsBPair.fst_mem (hpair k)
    intro hgood
    apply hz
    refine subset_fill S ?_
    rcases hfw with h | h <;> rw [h]
    · exact add_mem_reach hbS hgood (Or.inl rfl)
    · exact add_mem_reach hbS hgood (Or.inr rfl)
  have hbound : P {ω | OrientedGood (fun v => ω ∈ Gs v) t}ᶜ ≤ 2⁻¹ := by
    calc P {ω | OrientedGood (fun v => ω ∈ Gs v) t}ᶜ ≤ P (⋃ m, ⋃ c, E m c) := measure_mono hsub
      _ ≤ ∑' m, ∑ c, P (E m c) := by
          refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => ?_)
          exact measure_iUnion_fintype_le _ _
      _ ≤ ∑' m : ℕ, (3 : ℝ≥0∞) ^ (m + 1) * (2⁻¹ : ℝ≥0∞) ^ (4 * (m + 1)) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          refine (Finset.sum_le_sum fun c _ => hEle m c).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact le_rfl
      _ ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * (m + 1)) :=
          ENNReal.tsum_le_tsum fun m => two_inv_pow_four_mul (m + 1)
      _ ≤ 2⁻¹ := tsum_two_inv_pow_le
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | OrientedGood (fun v => ω ∈ Gs v) t} + 2⁻¹ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P {ω | OrientedGood (fun v => ω ∈ Gs v) t} + P {ω | OrientedGood (fun v => ω ∈ Gs v) t}ᶜ :=
          (measure_mono (by simp)).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add le_rfl hbound
  have h2 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
  rw [h2] at h1
  exact (ENNReal.add_le_add_iff_right (by norm_num)).1 h1

end AhlbergHoffman.R413

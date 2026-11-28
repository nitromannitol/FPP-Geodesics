/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxBoundary

/-! # Cheap boundary competitors in the bounded and unbounded cases -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- Every crossing between the two finite cut intervals is more expensive than the full
unchanged boundary competitor. -/
def barrierCheap (c : ℤ → ℤ → Z2) (ω : Config) (m a b j k : ℤ) (lam : ℝ) : Prop :=
  ∀ ip iq : ℤ, a ≤ ip → ip ≤ b → j ≤ iq → iq ≤ k →
    barrierBoundaryCost c ω m a b j k < lam * (barrierL1 (c 0 ip) (c m iq) : ℝ)

theorem barrier_crossing_length_lower (c : ℤ → ℤ → Z2)
    (hdist : ∀ m a b, a ≤ b → barrierL1 (c m a) (c m b) = b - a)
    (m a b j k ip iq : ℤ) (hapi : a ≤ ip) (hipb : ip ≤ b)
    (hjqi : j ≤ iq) (hiqk : iq ≤ k) :
    barrierL1 (c 0 a) (c m j) ≤ (b - a) + barrierL1 (c 0 ip) (c m iq) + (k - j) := by
  have h1 := barrierL1_triangle (c 0 a) (c 0 ip) (c m j)
  have h2 := barrierL1_triangle (c 0 ip) (c m iq) (c m j)
  have hbase := hdist 0 a ip hapi
  have htop : barrierL1 (c m iq) (c m j) = iq - j :=
    (barrierL1_symm _ _).trans (hdist m j iq hjqi)
  omega

theorem barrierCheap_of_bounded (c : ℤ → ℤ → Z2) (ω : Config)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hdist : ∀ m a b, a ≤ b → barrierL1 (c m a) (c m b) = b - a)
    {M c₀ lam : ℝ} (hlam : 0 < lam) (hM : ∀ e : Edge, (ω e : ℝ) ≤ M)
    (m a b j k : ℤ) (hab : a ≤ b) (hjk : j ≤ k)
    (hfast : (passageTime ω (c 0 a) (c m j) : ℝ) ≤ c₀ * (barrierL1 (c 0 a) (c m j) : ℝ))
    (hgap : (M + lam) * ((b - a : ℤ) + (k - j : ℤ) : ℝ) <
      (lam - c₀) * (barrierL1 (c 0 a) (c m j) : ℝ)) :
    barrierCheap c ω m a b j k lam := by
  intro ip iq hapi hipb hjqi hiqk
  have hbase := barrierCutCost_le c ω hline hM 0 a b hab
  have htop := barrierCutCost_le c ω hline hM m j k hjk
  have hlen : (barrierL1 (c 0 a) (c m j) : ℝ) ≤
      ((b - a : ℤ) : ℝ) + (barrierL1 (c 0 ip) (c m iq) : ℝ) + ((k - j : ℤ) : ℝ) := by
    exact_mod_cast barrier_crossing_length_lower c hdist m a b j k ip iq hapi hipb hjqi hiqk
  have hmul := mul_le_mul_of_nonneg_left hlen hlam.le
  unfold barrierBoundaryCost
  push_cast at hgap hmul hfast ⊢
  nlinarith only [hbase, htop, hfast, hgap, hmul]

theorem barrierCheap_exists_large_threshold {n : Z2} (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2) (ω : Config)
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (m a b j k : ℤ) (hm : cutThickness n < m) :
    ∃ K : ℕ, 0 < K ∧ barrierCheap c ω m a b j k (K : ℝ) := by
  let K : ℕ := ⌈barrierBoundaryCost c ω m a b j k⌉₊ + 1
  have hK : 0 < K := Nat.zero_lt_succ _
  have hcost : barrierBoundaryCost c ω m a b j k < (K : ℝ) := by
    dsimp only [K]
    push_cast
    linarith only [Nat.le_ceil (barrierBoundaryCost c ω m a b j k)]
  refine ⟨K, hK, ?_⟩
  intro ip iq _ _ _ _
  have hp : normalCoord n (c 0 ip) ≤ cutThickness n := by
    have hh : c 0 ip ∈ range (c 0) := ⟨ip, rfl⟩
    rw [hrange] at hh
    exact (by simpa only [zero_add] using hh.2)
  have hq : m ≤ normalCoord n (c m iq) := by
    have hh : c m iq ∈ range (c m) := ⟨iq, rfl⟩
    rw [hrange] at hh
    exact hh.1
  have hlen : (1 : ℝ) ≤ (barrierL1 (c 0 ip) (c m iq) : ℝ) := by
    have hb := barrier_normal_le_length hn (c 0 ip) (c m iq)
    have ha := le_abs_self (normalCoord n (c m iq) - normalCoord n (c 0 ip))
    have hi : (1 : ℤ) ≤ barrierL1 (c 0 ip) (c m iq) := by omega
    exact_mod_cast hi
  exact hcost.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg K))

/-- A sublinear top interval makes the bounded-weight comparison strict at sufficiently large
normal levels. The base interval is fixed. -/
theorem barrier_exists_tolerance {M lam c : ℝ} (hS : 0 < M + lam) (hgap : c < lam)
    (B b : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ L H : ℤ,
      (m : ℤ) - b ≤ L → (H : ℝ) ≤ ε * m →
        (M + lam) * ((B : ℝ) + H) < (lam - c) * (L : ℝ) := by
  let δ : ℝ := lam - c
  have hδ : 0 < δ := sub_pos.2 hgap
  let ε : ℝ := δ / (2 * (M + lam))
  have hε : 0 < ε := div_pos hδ (mul_pos (by norm_num) hS)
  have hεeq : (M + lam) * ε = δ / 2 := by
    dsimp only [ε]
    field_simp
  let C : ℝ := (M + lam) * B + δ * b
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_gt_atTop ⌈C / (δ / 2)⌉₊] with m hm L H hL hH
  have hm' : C / (δ / 2) < (m : ℝ) := by
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hm)
  have hCm := (div_lt_iff₀ (half_pos hδ)).1 hm'
  have hL' : (m : ℝ) - b ≤ (L : ℝ) := by exact_mod_cast hL
  have hLm := mul_le_mul_of_nonneg_left hL' hδ.le
  have hHm := mul_le_mul_of_nonneg_left hH hS.le
  have hH' : (M + lam) * H ≤ (δ / 2) * m := by
    simpa only [← mul_assoc, hεeq] using hHm
  change (M + lam) * ((B : ℝ) + H) < δ * (L : ℝ)
  dsimp only [C] at hCm
  nlinarith only [hCm, hLm, hH']

end AhlbergHoffman.A2.PartA

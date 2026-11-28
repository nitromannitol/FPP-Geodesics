/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Shield.Core
public import AhlbergHoffman.R418.Shield.Energy

/-!
# The `shield` lemma: a protected ray

`exists_protected`: given three disjoint selected rays from `(0, a)`, `(0, b)`, `(0, c)`, a line
`{s = N}` and a level `λ` such that, with positive probability, the boundary competitor (base
interval, prefix of the lower ray to its first hit of `{s = N}`, top interval) is cheaper than `λ`
times every base-to-top `ℓ¹` distance (`Cheap`), there are a box `D = {0 ≤ s ≤ N, |t| ≤ R}` and a
point `x_*` of `{s = N}` such that with positive probability no selected ray from a point
`z ∉ D` with `s(z) ≤ N` meets `G(x_*)`.

`x_*` is the last visit of the middle ray to `{s = N}`; `R`, `x_*` and the traces of the outer
rays in `{s ≤ N}` are fixed by countably many refinements; the barrier edges are raised to at least
`λ` by `finite_energy`; the `stability` lemma keeps the outer rays and `G(x_*)`; the recorded geometry
and the competitor costs are unchanged; and `protected_of_barrier` concludes.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.R418.Shield

open Planar Trap Three
open Exist (wt)

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {ω ω' : Config} {P : Measure Config}

/-- The boundary competitor is cheap: for the lower ray `A` with first hit `(N, ta)` and every base
point `(0, tp)` and top point `(N, tq)`, `ta < tq < tc`, the cost of the base interval, the prefix
of `A`, and the top interval is less than `λ (N + |tq - tp|)`. -/
def Cheap (F : Frame) (ω : Config) (a c N ta tc : ℤ) (lam : ℝ) : Prop :=
  ∀ tp tq : ℤ, a < tp → tp < c → ta < tq → tq < tc →
    (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
      (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
      (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) <
      lam * (N + |tq - tp|)

theorem base_adj (F : Frame) (s t : ℤ) : grid.Adj (base F s t) (base F s (t + 1)) := by
  rw [Glue.grid_eq_squareLattice, ← F.adj_iff, R_base, R_base, squareLattice_adj_iff]
  simp

/-- The competitor bound in a raised configuration. -/
theorem passageTime_le_cheap {B : Barriers μ ρ F} (hreg : Regular B ω) (hreg' : Regular B ω')
    {E₀ : Finset Edge} (heq : ∀ f, f ∉ E₀ → ω' f = ω f) {a c N R ta : ℤ} (hN : 1 ≤ N)
    (hA' : upper F μ ρ ω' (base F 0 a) = upper F μ ρ ω (base F 0 a))
    (hE₀ : ∀ f ∈ E₀, ∃ u v, ∃ h : grid.Adj u v, f = ⟨s(u, v), h⟩ ∧
      barrierEdge F N R (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)) u v)
    (hta : fhT F (upper F μ ρ ω (base F 0 a)) N = ta) {tp tq : ℤ} (hap : a ≤ tp) (htq : ta ≤ tq) :
    (passageTime ω' (base F 0 tp) (base F N tq) : ℝ) ≤
      (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
      (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
      (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) := by
  have hA := isTop_upper hreg (base F 0 a)
  set A := upper F μ ρ ω (base F 0 a)
  -- edges that are not barrier edges keep their weights
  have hwt : ∀ u v, grid.Adj u v → (∀ u' v', s(u, v) = s(u', v') →
      ¬ barrierEdge F N R A (upper F μ ρ ω (base F 0 c)) u' v') → wt ω' u v = wt ω u v := by
    intro u v huv hnb
    simp only [wt, huv, dite_true]
    rw [heq]
    intro hf
    obtain ⟨u', v', h', he, hb⟩ := hE₀ _ hf
    exact hnb u' v' (congrArg Subtype.val he) hb
  have hnb0 : ∀ s₀ t, (s₀ = 0 ∨ s₀ = N) → ∀ u' v', s(base F s₀ t, base F s₀ (t + 1)) = s(u', v') →
      ¬ barrierEdge F N R A (upper F μ ρ ω (base F 0 c)) u' v' := by
    intro s₀ t hs u' v' he hb
    have hu : (F.R u').1 = s₀ ∧ (F.R v').1 = s₀ := by
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, R_base, R_base]; exact ⟨rfl, rfl⟩
      · rw [← h1, ← h2, R_base, R_base]; exact ⟨rfl, rfl⟩
    rcases hs with rfl | rfl
    · exact hb.2.2.1 hu
    · exact hb.2.2.2 hu
  -- three legs
  have h1 : (passageTime ω' (base F 0 a) (base F 0 tp) : ℝ) ≤
      ∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1)) := by
    have := passageTime_le_sum ω' (g := fun k : ℕ => base F 0 (a + k))
      (fun k => by simpa [add_assoc] using base_adj F 0 (a + k)) 0 (tp - a).toNat
    simp only [zero_add, Nat.cast_zero, add_zero] at this
    rw [show a + ((tp - a).toNat : ℤ) = tp by omega] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    have := hwt _ _ (base_adj F 0 (a + k)) (hnb0 0 (a + k) (Or.inl rfl))
    simpa [add_assoc] using this
  have h3 : (passageTime ω' (base F N ta) (base F N tq) : ℝ) ≤
      ∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1)) := by
    have := passageTime_le_sum ω' (g := fun k : ℕ => base F N (ta + k))
      (fun k => by simpa [add_assoc] using base_adj F N (ta + k)) 0 (tq - ta).toNat
    simp only [zero_add, Nat.cast_zero, add_zero] at this
    rw [show ta + ((tq - ta).toNat : ℤ) = tq by omega] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    have := hwt _ _ (base_adj F N (ta + k)) (hnb0 N (ta + k) (Or.inr rfl))
    simpa [add_assoc] using this
  -- the prefix of `A` keeps its cost
  have hAs := tendsto_fst_of_mem hreg hA.1
  obtain ⟨μA, hμA, hμA1, -⟩ := firstHit_spec (f := fun k => F.R (A k))
    (fun k => F.adj_grid (hA.1.1.2.1 k)) hAs (M := N)
    (show (F.R (A 0)).1 ≤ N by rw [hA.1.1.1, R_base]; omega)
  have haN : A μA = base F N ta := by
    apply F.injective
    rw [R_base]
    refine Prod.ext hμA1 ?_
    rw [← hta]; unfold fhT
    rw [show Planar.firstHit (F.R ∘ A) N = F.R (A μA) from hμA]
  have h2 : (passageTime ω' (base F 0 a) (base F N ta) : ℝ) = passageTime ω (base F 0 a) (base F N ta) := by
    have hA'' := isTop_upper hreg' (base F 0 a)
    rw [hA'] at hA''
    have e1 := ((Exist.isRay_iff ω' A).1 hA''.1.1.2).2 0 μA
    have e2 := ((Exist.isRay_iff ω A).1 hA.1.1.2).2 0 μA
    simp only [zero_add] at e1 e2
    rw [hA.1.1.1, haN] at e1 e2
    rw [e1, e2]
    refine Finset.sum_congr rfl fun k _ => hwt _ _ (hA.1.1.2.1 k) fun u' v' he hb => ?_
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hb.1.2.2.2.1 ⟨k, h1⟩
    · exact hb.1.2.2.2.1 ⟨k + 1, h2⟩
  have htri := Shape.passageTime_triangle ω' (base F 0 tp) (base F 0 a) (base F N tq)
  have htri2 := Shape.passageTime_triangle ω' (base F 0 a) (base F N ta) (base F N tq)
  have hsym := Shape.passageTime_symm ω' (base F 0 tp) (base F 0 a)
  have htri' : (passageTime ω' (base F 0 tp) (base F N tq) : ℝ) ≤
      passageTime ω' (base F 0 tp) (base F 0 a) + passageTime ω' (base F 0 a) (base F N tq) := by
    exact_mod_cast htri
  have htri2' : (passageTime ω' (base F 0 a) (base F N tq) : ℝ) ≤
      passageTime ω' (base F 0 a) (base F N ta) + passageTime ω' (base F N ta) (base F N tq) := by
    exact_mod_cast htri2
  rw [hsym] at htri'
  linarith

/-- The recorded geometry: the triple event, `x_*` is the last visit of the middle ray to
`{s = N}`, and the corridor line is in `{|t| ≤ R}` within `{s ≤ N}`. -/
structure Recorded (F : Frame) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (ω : Config) (a b c N R : ℤ)
    (xs : ℤ × ℤ) : Prop where
  trip : ω ∈ tripleEv F μ ρ a b c
  last : ∃ lv, upper F μ ρ ω (base F 0 b) lv = xs ∧
    ∀ n, lv < n → N < (F.R (upper F μ ρ ω (base F 0 b) n)).1
  xsN : (F.R xs).1 = N
  bound : ∀ v ∈ range (cline (F.R ∘ upper F μ ρ ω (base F 0 a))
    (F.R ∘ upper F μ ρ ω (base F 0 c)) a c), v.1 ≤ N → |v.2| ≤ R

/-- The corridor of the outer rays of the triple. -/
theorem corridor_of_trip {B : Barriers μ ρ F} (hreg : Regular B ω) {a b c : ℤ} (hac : a < c)
    (h : ω ∈ tripleEv F μ ρ a b c) :
    Corridor (F.R ∘ upper F μ ρ ω (base F 0 a)) (F.R ∘ upper F μ ρ ω (base F 0 c)) a c := by
  have hA := isTop_upper hreg (base F 0 a)
  have hC := isTop_upper hreg (base F 0 c)
  exact
    { hac := hac
      adjA := fun n => F.adj_grid (hA.1.1.2.1 n)
      adjC := fun n => F.adj_grid (hC.1.1.2.1 n)
      injA := F.injective.comp (isRay_injective_of_pos hreg.pos hA.1.1.2)
      injC := F.injective.comp (isRay_injective_of_pos hreg.pos hC.1.1.2)
      A0 := by simp [Function.comp, hA.1.1.1, R_base]
      C0 := by simp [Function.comp, hC.1.1.1, R_base]
      sA := h.2.2.2.1
      sC := h.2.2.2.2.2
      disj := fun i j e => h.2.1 i j (F.injective e)
      tA := tendsto_fst_of_mem hreg hA.1
      tC := tendsto_fst_of_mem hreg hC.1 }

/-- Consequences of the recorded geometry. -/
theorem Recorded.props {B : Barriers μ ρ F} (hreg : Regular B ω) {a b c N R : ℤ} (hab : a < b)
    (hbc : b < c) (hN : 1 ≤ N) {xs : ℤ × ℤ} (h : Recorded F μ ρ ω a b c N R xs) :
    Disj (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω xs) ∧
      Disj (upper F μ ρ ω (base F 0 c)) (upper F μ ρ ω xs) ∧ Stay F N (upper F μ ρ ω xs) ∧
      IsRightOf (cline (F.R ∘ upper F μ ρ ω (base F 0 a)) (F.R ∘ upper F μ ρ ω (base F 0 c)) a c)
        (F.R xs) := by
  obtain ⟨lv, hlv, hlv2⟩ := h.last
  have hBm := isTop_upper hreg (base F 0 b)
  have hX : upper F μ ρ ω xs = fun n => upper F μ ρ ω (base F 0 b) (lv + n) := by
    rw [← hlv, upper_suffix hreg]
  obtain ⟨hdab, hdac, hdbc, hsa, hsb, hsc⟩ := h.trip
  have hcor := corridor_of_trip hreg (hab.trans hbc) h.trip
  have hxN := h.xsN
  set Bm := upper F μ ρ ω (base F 0 b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX]; exact fun i j => hdab i (lv + j)
  · rw [hX]; exact fun i j e => hdbc (lv + j) i e.symm
  · rw [hX]; intro i hi; exact hlv2 (lv + i) (by omega)
  · -- the middle ray enters the corridor and stays in it
    have hB0 : F.R (Bm 0) = (0, b) := by rw [hBm.1.1.1, R_base]
    have hoff : ∀ k, 1 ≤ k → F.R (Bm k) ∉ range (cline (F.R ∘ upper F μ ρ ω (base F 0 a))
        (F.R ∘ upper F μ ρ ω (base F 0 c)) a c) := by
      intro k hk hm
      rcases (mem_range_cline hcor).1 hm with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨h0, -, -⟩
      · exact hdab i k (F.injective hi)
      · exact hdbc k i (F.injective hi).symm
      · have := hsb k hk; omega
    have hB1 : F.R (Bm 1) = (1, b) := by
      have hadj := F.adj_grid (hBm.1.1.2.1 0)
      simp only [zero_add] at hadj
      rw [hB0, squareLattice_adj_iff] at hadj
      have hs := hsb 1 le_rfl
      refine Prod.ext ?_ ?_ <;> simp only at hadj hs ⊢ <;> omega
    have hright1 : IsRightOf (cline (F.R ∘ upper F μ ρ ω (base F 0 a))
        (F.R ∘ upper F μ ρ ω (base F 0 c)) a c) (F.R (Bm 1)) := by
      rw [hB1]
      exact isRightOf_base hcor hab hbc (hB1 ▸ hoff 1 le_rfl)
    have hlv1 : 1 ≤ lv := by
      by_contra h0
      have : lv = 0 := by omega
      rw [this] at hlv
      rw [← hlv, hB0] at hxN
      simp at hxN; omega
    rw [← hlv]
    exact (isRightOf_iff_of_steps (f := fun k => F.R (Bm k)) hlv1
      (fun k _ _ => F.adj_grid (hBm.1.1.2.1 k)) fun k hk _ => hoff k hk).1 hright1

/-- **Protection after raising** the barrier edges. -/
theorem protected_of_raise {B : Barriers μ ρ F} (hreg : Regular B ω) {a b c N R ta tc : ℤ}
    (hab : a < b) (hbc : b < c) (hN : 1 ≤ N) {xs : ℤ × ℤ} {lam : ℝ≥0}
    (hrec : Recorded F μ ρ ω a b c N R xs)
    (hta : fhT F (upper F μ ρ ω (base F 0 a)) N = ta)
    (htc : fhT F (upper F μ ρ ω (base F 0 c)) N = tc) (hcheap : Cheap F ω a c N ta tc lam)
    {E₀ : Finset Edge}
    (hE₀ : ∀ f ∈ E₀, ∃ u v, ∃ h : grid.Adj u v, f = ⟨s(u, v), h⟩ ∧
      barrierEdge F N R (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)) u v)
    (hE₀' : ∀ u v (h : grid.Adj u v),
      barrierEdge F N R (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)) u v →
        (⟨s(u, v), h⟩ : Edge) ∈ E₀)
    (hle : ∀ f, ω f ≤ ω' f) (heq : ∀ f, f ∉ E₀ → ω' f = ω f) (hlam : ∀ f ∈ E₀, lam ≤ ω' f)
    (hmix : ∀ A ⊆ E₀, Regular B (mix ω ω' A)) (z : ℤ × ℤ)
    (hzD : ¬ (0 ≤ (F.R z).1 ∧ |(F.R z).2| ≤ R)) (hzN : (F.R z).1 ≤ N) :
    Disj (upper F μ ρ ω' z) (upper F μ ρ ω' xs) := by
  have hac : a < c := hab.trans hbc
  have hmixE : mix ω ω' E₀ = ω' := by
    funext f; simp only [mix]; split_ifs with hf
    · rfl
    · exact (heq f hf).symm
  have hreg' : Regular B ω' := hmixE ▸ hmix E₀ le_rfl
  obtain ⟨hAx, hCx, hsx, hxR⟩ := hrec.props hreg hab hbc hN
  set A := upper F μ ρ ω (base F 0 a)
  set C := upper F μ ρ ω (base F 0 c)
  set X := upper F μ ρ ω xs
  -- the recorded rays avoid the raised edges
  have hoffA : ∀ k, ∀ f ∈ E₀, s(A k, A (k + 1)) ≠ (f : Sym2 (ℤ × ℤ)) := by
    intro k f hf he
    obtain ⟨u, v, h, rfl, hb⟩ := hE₀ f hf
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hb.1.2.2.2.1 ⟨k, h1⟩
    · exact hb.1.2.2.2.1 ⟨k + 1, h2⟩
  have hoffC : ∀ k, ∀ f ∈ E₀, s(C k, C (k + 1)) ≠ (f : Sym2 (ℤ × ℤ)) := by
    intro k f hf he
    obtain ⟨u, v, h, rfl, hb⟩ := hE₀ f hf
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hb.1.2.2.2.2 ⟨k, h1⟩
    · exact hb.1.2.2.2.2 ⟨k + 1, h2⟩
  have hoffX : ∀ k, ∀ f ∈ E₀, s(X k, X (k + 1)) ≠ (f : Sym2 (ℤ × ℤ)) := by
    intro k f hf he
    obtain ⟨u, v, h, rfl, hb⟩ := hE₀ f hf
    have hs := hsx (k + 1) (by omega)
    rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2] at hs; have := hb.2.1.2.1; omega
    · rw [h2] at hs; have := hb.1.2.1; omega
  have hA' : upper F μ ρ ω' (base F 0 a) = A := upper_raise_finset E₀ _ hle heq hmix hoffA
  have hC' : upper F μ ρ ω' (base F 0 c) = C := upper_raise_finset E₀ _ hle heq hmix hoffC
  have hX' : upper F μ ρ ω' xs = X := upper_raise_finset E₀ _ hle heq hmix hoffX
  rw [hX']
  refine protected_of_barrier (lam := lam) hreg' hac hN (hA' ▸ hC' ▸ hrec.trip.2.1)
    (by rw [hA', hX']; exact hAx) (by rw [hC', hX']; exact hCx)
    (by rw [hA']; exact hrec.trip.2.2.2.1) (by rw [hC']; exact hrec.trip.2.2.2.2.2)
    (by rw [hX']; exact hsx) hrec.xsN (by rw [hA', hC']; exact hxR)
    (by rw [hA', hC']; exact hrec.bound) ?_ ?_ z hzD hzN |> fun h => by rwa [hX'] at h
  · intro u v h hb
    rw [hA', hC'] at hb
    exact hlam _ (hE₀' u v h hb)
  · intro p q hp0 hpa hpc hqN hqa hqc
    rw [hA'] at hqa
    rw [hC'] at hqc
    rw [hta] at hqa
    rw [htc] at hqc
    have ep : p = base F 0 (F.R p).2 := by
      apply F.injective; rw [R_base]; exact Prod.ext hp0 rfl
    have eq : q = base F N (F.R q).2 := by
      apply F.injective; rw [R_base]; exact Prod.ext hqN rfl
    have hle' := passageTime_le_cheap hreg hreg' heq hN hA' hE₀ hta (tp := (F.R p).2)
      (tq := (F.R q).2) hpa.le hqa.le
    have hlt := hcheap _ _ hpa hpc hqa hqc
    rw [← ep, ← eq] at hle'
    rw [hp0, hqN, sub_zero, abs_of_pos (by omega : (0 : ℤ) < N)]
    push_cast at hlt ⊢
    exact hle'.trans_lt hlt

/-! ### The probabilistic assembly -/

theorem measurable_wt (u v : ℤ × ℤ) : Measurable fun ω : Config => wt ω u v := by
  by_cases h : grid.Adj u v
  · simp only [wt, h, dite_true]
    exact (measurable_pi_apply (⟨s(u, v), h⟩ : Edge)).coe_nnreal_real
  · simp only [wt, h, dite_false]
    exact measurable_const

theorem measurableSet_cheap (a c N ta tc : ℤ) (lam : ℝ) :
    MeasurableSet {ω | Cheap F ω a c N ta tc lam} := by
  have e : {ω | Cheap F ω a c N ta tc lam} = ⋂ tp : ℤ, ⋂ tq : ℤ,
      {ω | a < tp → tp < c → ta < tq → tq < tc →
        (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
          (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
          (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) <
          lam * (N + |tq - tp|)} := by
    ext ω; simp only [Cheap, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun tp => MeasurableSet.iInter fun tq => ?_
  by_cases hcond : a < tp ∧ tp < c ∧ ta < tq ∧ tq < tc
  · have : {ω : Config | a < tp → tp < c → ta < tq → tq < tc →
        (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
          (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
          (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) <
          lam * (N + |tq - tp|)} = {ω |
        (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
          (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
          (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) <
          lam * (N + |tq - tp|)} := by
      ext ω; simp only [mem_ofPred_eq, hcond, forall_true_left]
    rw [this]
    refine measurableSet_lt ?_ measurable_const
    exact ((Finset.measurable_sum _ fun k _ => measurable_wt _ _).add
      (Shape.measurable_passageTime_real _ _)).add (Finset.measurable_sum _ fun k _ => measurable_wt _ _)
  · have : {ω : Config | a < tp → tp < c → ta < tq → tq < tc →
        (∑ k ∈ Finset.range (tp - a).toNat, wt ω (base F 0 (a + k)) (base F 0 (a + k + 1))) +
          (passageTime ω (base F 0 a) (base F N ta) : ℝ) +
          (∑ k ∈ Finset.range (tq - ta).toNat, wt ω (base F N (ta + k)) (base F N (ta + k + 1))) <
          lam * (N + |tq - tp|)} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h1 h2 h3 h4
      exact absurd ⟨h1, h2, h3, h4⟩ hcond
    rw [this]; exact MeasurableSet.univ

/-- The barrier edges of a box, given the traces of the outer rays. -/
def barrierEdge' (F : Frame) (N R : ℤ) (SA SC : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  (0 ≤ (F.R u).1 ∧ (F.R u).1 ≤ N ∧ |(F.R u).2| ≤ R ∧ u ∉ SA ∧ u ∉ SC) ∧
  (0 ≤ (F.R v).1 ∧ (F.R v).1 ≤ N ∧ |(F.R v).2| ≤ R ∧ v ∉ SA ∧ v ∉ SC) ∧
  ¬ ((F.R u).1 = 0 ∧ (F.R v).1 = 0) ∧ ¬ ((F.R u).1 = N ∧ (F.R v).1 = N)

theorem finite_barrierEdges (F : Frame) (N R : ℤ) (SA SC : Finset (ℤ × ℤ)) :
    {f : Edge | ∃ u v, ∃ h : grid.Adj u v, f = ⟨s(u, v), h⟩ ∧ barrierEdge' F N R SA SC u v}.Finite := by
  have hD : {v : ℤ × ℤ | 0 ≤ (F.R v).1 ∧ (F.R v).1 ≤ N ∧ |(F.R v).2| ≤ R}.Finite := by
    have : {v : ℤ × ℤ | 0 ≤ (F.R v).1 ∧ (F.R v).1 ≤ N ∧ |(F.R v).2| ≤ R} ⊆
        F.R.symm '' (Icc 0 N ×ˢ Icc (-R) R) := by
      intro v hv
      refine ⟨F.R v, ⟨⟨hv.1, hv.2.1⟩, abs_le.1 hv.2.2⟩, by simp⟩
    exact ((finite_Icc _ _).prod (finite_Icc _ _)).image _ |>.subset this
  have hS : ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => s(p.1, p.2)) '' (_ ×ˢ _)).Finite := (hD.prod hD).image _
  refine (hS.preimage Subtype.val_injective.injOn).subset ?_
  rintro f ⟨u, v, h, rfl, hb⟩
  exact ⟨(u, v), ⟨⟨hb.1.1, hb.1.2.1, hb.1.2.2.1⟩, ⟨hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2.1⟩⟩, rfl⟩

theorem nullMeasurableSet_iff_const {S : Set Config} (hS : NullMeasurableSet S P) (p q : Prop) :
    NullMeasurableSet {ω | (ω ∈ S ∧ p) ↔ q} P := by
  by_cases hp : p <;> by_cases hq : q
  · have : {ω | (ω ∈ S ∧ p) ↔ q} = S := by ext; simp [hp, hq]
    rw [this]; exact hS
  · have : {ω | (ω ∈ S ∧ p) ↔ q} = Sᶜ := by ext; simp [hp, hq]
    rw [this]; exact hS.compl
  · have : {ω | (ω ∈ S ∧ p) ↔ q} = ∅ := by ext; simp [hp, hq]
    rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  · have : {ω | (ω ∈ S ∧ p) ↔ q} = univ := by ext; simp [hp, hq]
    rw [this]; exact MeasurableSet.univ.nullMeasurableSet

theorem nullMeasurableSet_mem_range [IsProbabilityMeasure P] {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) (x v : ℤ × ℤ) :
    NullMeasurableSet {ω | v ∈ range (upper F μ ρ ω x)} P := by
  have : {ω | v ∈ range (upper F μ ρ ω x)} = ⋃ i, {ω | upper F μ ρ ω x i = v} := by
    ext ω; simp [mem_range]
  rw [this]
  exact NullMeasurableSet.iUnion fun i => nullMeasurableSet_upper_eq hreg x i v

/-- **A protected ray** (Lemma `shield`, display `protected`). -/
theorem exists_protected [IsProbabilityMeasure P] {F₀ : Measure ℝ≥0} [IsProbabilityMeasure F₀]
    (hiid : IsIIDWeights P F₀) (hF0 : ∀ x : ℝ≥0, F₀ {x} = 0) {B : Barriers μ ρ F}
    (hreg : ∀ᵐ ω ∂P, Regular B ω) {a b c N ta tc : ℤ} (hab : a < b) (hbc : b < c) (hN : 1 ≤ N)
    {lam : ℝ≥0} (hlam : F₀ (Ici lam) ≠ 0)
    (hpos : P {ω | ω ∈ tripleEv F μ ρ a b c ∧ fhT F (upper F μ ρ ω (base F 0 a)) N = ta ∧
      fhT F (upper F μ ρ ω (base F 0 c)) N = tc ∧ Cheap F ω a c N ta tc lam} ≠ 0) :
    ∃ (R : ℤ) (xs : ℤ × ℤ), (F.R xs).1 = N ∧
      P {ω' | Regular B ω' ∧ ∀ z, ¬ (0 ≤ (F.R z).1 ∧ |(F.R z).2| ≤ R) → (F.R z).1 ≤ N →
        Disj (upper F μ ρ ω' z) (upper F μ ρ ω' xs)} ≠ 0 := by
  classical
  set Ev₁ := {ω | ω ∈ tripleEv F μ ρ a b c ∧ fhT F (upper F μ ρ ω (base F 0 a)) N = ta ∧
      fhT F (upper F μ ρ ω (base F 0 c)) N = tc ∧ Cheap F ω a c N ta tc lam}
  -- the pieces of the refined event
  set Last : ℤ × ℤ → Set Config := fun xs => {ω | ∃ lv, upper F μ ρ ω (base F 0 b) lv = xs ∧
      ∀ n, lv < n → N < (F.R (upper F μ ρ ω (base F 0 b) n)).1}
  set Det : ℤ → ℤ × ℤ → Finset (ℤ × ℤ) → Finset (ℤ × ℤ) → Prop := fun R xs SA SC =>
      (F.R xs).1 = N ∧ |a| ≤ R ∧ |c| ≤ R ∧ (∀ w ∈ SA, |(F.R w).2| ≤ R) ∧
      (∀ w ∈ SC, |(F.R w).2| ≤ R)
  set Tr : ℤ → Finset (ℤ × ℤ) → Set Config := fun t S => {ω | ∀ v,
      (v ∈ range (upper F μ ρ ω (base F 0 t)) ∧ (F.R v).1 ≤ N) ↔ v ∈ S}
  set Ev₂ : ℤ → ℤ × ℤ → Finset (ℤ × ℤ) → Finset (ℤ × ℤ) → Set Config := fun R xs SA SC =>
    Ev₁ ∩ Last xs ∩ {_ω | Det R xs SA SC} ∩ Tr a SA ∩ Tr c SC
  -- finite traces of the outer rays in `{s ≤ N}`
  have htrace : ∀ ω, Regular B ω → ∀ t, {v | v ∈ range (upper F μ ρ ω (base F 0 t)) ∧
      (F.R v).1 ≤ N}.Finite := by
    intro ω hr t
    have hg := isTop_upper hr (base F 0 t)
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_fst_of_mem hr hg.1).eventually
      (eventually_gt_atTop N))
    refine ((finite_Iio K).image (upper F μ ρ ω (base F 0 t))).subset ?_
    rintro v ⟨⟨i, rfl⟩, hv⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    have := hK i (not_lt.1 hi)
    omega
  obtain ⟨⟨⟨⟨R, xs⟩, SA⟩, SC⟩, hpos₂⟩ : ∃ q : ((ℤ × (ℤ × ℤ)) × Finset (ℤ × ℤ)) × Finset (ℤ × ℤ),
      P (Ev₂ q.1.1.1 q.1.1.2 q.1.2 q.2) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hpos (measure_mono_null (fun ω hω => ?_) (measure_union_null (ae_iff.1 hreg)
      (measure_iUnion_null hall)))
    by_cases hr : Regular B ω
    · right
      obtain ⟨lv, t, hlv, hst, hsuf⟩ := exists_lastVisit_upper hr (base F 0 b)
        (show (F.R (base F 0 b)).1 ≤ N by rw [R_base]; omega)
      set SA := (htrace ω hr a).toFinset
      set SC := (htrace ω hr c).toFinset
      set R := |a| + |c| + ∑ w ∈ SA ∪ SC, |(F.R w).2|
      have hle : ∀ w ∈ SA ∪ SC, |(F.R w).2| ≤ R := by
        intro w hw
        have := Finset.single_le_sum (f := fun w => |(F.R w).2|) (fun w _ => abs_nonneg _) hw
        have h1 := abs_nonneg a
        have h2 := abs_nonneg c
        have h3 : ∑ w ∈ SA ∪ SC, |(F.R w).2| ≤ R := by simp only [R]; linarith
        exact this.trans h3
      refine mem_iUnion.2 ⟨(((R, base F N t), SA), SC), ⟨⟨⟨⟨hω, lv, hlv, fun n hn => ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · have := hst (n - lv) (by omega)
        rw [hsuf] at this
        simpa [show lv + (n - lv) = n by omega] using this
      · refine ⟨by rw [R_base], ?_, ?_, fun w hw => hle w (Finset.mem_union_left _ hw),
          fun w hw => hle w (Finset.mem_union_right _ hw)⟩
        · have := Finset.sum_nonneg (s := SA ∪ SC) (f := fun w => |(F.R w).2|)
            fun w _ => abs_nonneg _
          have := abs_nonneg c
          simp only [R]; linarith
        · have := Finset.sum_nonneg (s := SA ∪ SC) (f := fun w => |(F.R w).2|)
            fun w _ => abs_nonneg _
          have := abs_nonneg a
          simp only [R]; linarith
      · intro v; simp [SA]
      · intro v; simp [SC]
    · exact Or.inl hr
  -- measurability of the refined event
  have hEv₁m : NullMeasurableSet Ev₁ P := by
    refine (nullMeasurableSet_tripleEv hreg a b c).inter
      ((nullMeasurableSet_fh_pred hreg (base F 0 a) N (fun v => v.2 = ta)).inter
        ((nullMeasurableSet_fh_pred hreg (base F 0 c) N (fun v => v.2 = tc)).inter
          (measurableSet_cheap a c N ta tc lam).nullMeasurableSet))
  have hLastm : NullMeasurableSet (Last xs) P := by
    have : Last xs = ⋃ lv, {ω | upper F μ ρ ω (base F 0 b) lv = xs} ∩
        ⋂ n, {ω | lv < n → N < (F.R (upper F μ ρ ω (base F 0 b) n)).1} := by
      ext ω; simp [Last]
    rw [this]
    exact NullMeasurableSet.iUnion fun lv => (nullMeasurableSet_upper_eq hreg _ lv xs).inter
      (NullMeasurableSet.iInter fun n =>
        nullMeasurableSet_upper_pred hreg _ n (fun w => lv < n → N < (F.R w).1))
  have hTrm : ∀ t S, NullMeasurableSet (Tr t S) P := by
    intro t S
    have : Tr t S = ⋂ v, {ω | (ω ∈ {ω | v ∈ range (upper F μ ρ ω (base F 0 t))} ∧
        (F.R v).1 ≤ N) ↔ v ∈ S} := by
      ext ω; simp [Tr]
    rw [this]
    exact NullMeasurableSet.iInter fun v =>
      nullMeasurableSet_iff_const (nullMeasurableSet_mem_range hreg _ v) _ _
  have hEv₂m : NullMeasurableSet (Ev₂ R xs SA SC) P :=
    (((hEv₁m.inter hLastm).inter (MeasurableSet.const _).nullMeasurableSet).inter
      (hTrm a SA)).inter (hTrm c SC)
  -- raising the barrier edges
  set E₀ := (finite_barrierEdges F N R SA SC).toFinset
  have hfe := finite_energy hiid hF0 E₀ hlam hEv₂m hpos₂ (Good := {ω | Regular B ω}) hreg
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hpos₂
  have hdet : Det R xs SA SC := hω₀.1.1.2
  refine ⟨R, xs, hdet.1, fun h0 => hfe (measure_mono_null ?_ h0)⟩
  rintro ω' ⟨ω, ⟨⟨⟨⟨hω1, hlast⟩, hdet'⟩, hTA⟩, hTC⟩, hagree, hle, hlamω', hmix⟩
  have hregω : Regular B ω := by
    have : mix ω ω' ∅ = ω := by funext f; simp [mix]
    simpa [this] using hmix ∅ (Finset.empty_subset _)
  have hmixE : mix ω ω' E₀ = ω' := by
    funext f; simp only [mix]; split_ifs with hf
    · rfl
    · exact (hagree f hf).symm
  refine ⟨hmixE ▸ hmix E₀ le_rfl, ?_⟩
  obtain ⟨hxN, haR, hcR, hSAR, hSCR⟩ := hdet'
  have hrec : Recorded F μ ρ ω a b c N R xs := by
    refine ⟨hω1.1, hlast, hxN, fun v hv hvN => ?_⟩
    have hcor := corridor_of_trip hregω (hab.trans hbc) hω1.1
    rcases (mem_range_cline hcor).1 hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h0, h1, h2⟩
    · exact hSAR _ ((hTA _).1 ⟨⟨i, rfl⟩, hvN⟩)
    · exact hSCR _ ((hTC _).1 ⟨⟨i, rfl⟩, hvN⟩)
    · rw [abs_le] at haR hcR ⊢; constructor <;> omega
  have hcheap : Cheap F ω a c N ta tc lam := hω1.2.2.2
  -- barrier edges and the raised set
  have hiffA : ∀ u, (F.R u).1 ≤ N → (u ∈ range (upper F μ ρ ω (base F 0 a)) ↔ u ∈ SA) :=
    fun u hu => ⟨fun h => (hTA u).1 ⟨h, hu⟩, fun h => ((hTA u).2 h).1⟩
  have hiffC : ∀ u, (F.R u).1 ≤ N → (u ∈ range (upper F μ ρ ω (base F 0 c)) ↔ u ∈ SC) :=
    fun u hu => ⟨fun h => (hTC u).1 ⟨h, hu⟩, fun h => ((hTC u).2 h).1⟩
  have hbe : ∀ u v, barrierEdge F N R (upper F μ ρ ω (base F 0 a))
      (upper F μ ρ ω (base F 0 c)) u v ↔ barrierEdge' F N R SA SC u v := by
    intro u v
    unfold barrierEdge barrierEdge'
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩
      exact ⟨⟨h1, h2, h3, fun h => h4 ((hiffA u h2).2 h), fun h => h5 ((hiffC u h2).2 h)⟩,
        ⟨g1, g2, g3, fun h => g4 ((hiffA v g2).2 h), fun h => g5 ((hiffC v g2).2 h)⟩, h6, h7⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩
      exact ⟨⟨h1, h2, h3, fun h => h4 ((hiffA u h2).1 h), fun h => h5 ((hiffC u h2).1 h)⟩,
        ⟨g1, g2, g3, fun h => g4 ((hiffA v g2).1 h), fun h => g5 ((hiffC v g2).1 h)⟩, h6, h7⟩
  have hE₀ : ∀ f ∈ E₀, ∃ u v, ∃ h : grid.Adj u v, f = ⟨s(u, v), h⟩ ∧
      barrierEdge F N R (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)) u v := by
    intro f hf
    obtain ⟨u, v, h, rfl, hb⟩ := (Set.Finite.mem_toFinset _).1 hf
    exact ⟨u, v, h, rfl, (hbe u v).2 hb⟩
  have hE₀' : ∀ u v (h : grid.Adj u v), barrierEdge F N R (upper F μ ρ ω (base F 0 a))
      (upper F μ ρ ω (base F 0 c)) u v → (⟨s(u, v), h⟩ : Edge) ∈ E₀ :=
    fun u v h hb => (Set.Finite.mem_toFinset _).2 ⟨u, v, h, rfl, (hbe u v).1 hb⟩
  exact fun z hzD hzN => protected_of_raise hregω hab hbc hN hrec hω1.2.1 hω1.2.2.1 hcheap hE₀
    hE₀' hle hagree hlamω' hmix z hzD hzN

end AhlbergHoffman.R418.Shield

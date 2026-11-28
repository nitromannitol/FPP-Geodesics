/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Shield.Region

/-!
# The deterministic barrier argument

`protected_of_barrier`: in a regular environment, let the selected rays `A`, `C` from `(0, a)`,
`(0, c)` and `G(x_*)` be pairwise disjoint, `A, C` in `{s > 0}` and `G(x_*)` in `{s > N}` after
their start, `x_*` on `{s = N}` inside the corridor of `A` and `C`. Suppose every edge of the box
`D = {0 ≤ s ≤ N, |t| ≤ R}` (which contains the corridor in `{s ≤ N}`) that touches neither `A` nor
`C` and is not a base or top edge has weight at least `λ`, and that every passage time from a base
point to a top point between the first hits is less than `λ` times their `ℓ¹` distance. Then no
selected ray from a point `z ∉ D` with `s(z) ≤ N` meets `G(x_*)`.

The argument: let `y` be the first vertex of `G(z)` on `G(x_*)`;
`G(z)` avoids `A, C`, starts on the left of the corridor line and reaches `y` on its right, so it
crosses the base; from its last base visit `p` before `y` to its first visit `q` of `{s = N}` after
`p` it stays in the corridor and uses only raised edges, and `q` lies between the first hits of `A`
and `C` by the strip lemma. Its cost there, at least `λ |q - p|₁`, exceeds the passage time.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Shield

open Planar Trap Three
open Exist (wt)

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {ω : Config}

/-- The barrier edges: edges of the box `D = {0 ≤ s ≤ N, |t| ≤ R}` with no endpoint on `A` or
`C`, not on the base `{s = 0}` and not on the top `{s = N}`. -/
def barrierEdge (F : Frame) (N R : ℤ) (A C : ℕ → ℤ × ℤ) (u v : ℤ × ℤ) : Prop :=
  (0 ≤ (F.R u).1 ∧ (F.R u).1 ≤ N ∧ |(F.R u).2| ≤ R ∧ u ∉ range A ∧ u ∉ range C) ∧
  (0 ≤ (F.R v).1 ∧ (F.R v).1 ≤ N ∧ |(F.R v).2| ≤ R ∧ v ∉ range A ∧ v ∉ range C) ∧
  ¬ ((F.R u).1 = 0 ∧ (F.R v).1 = 0) ∧ ¬ ((F.R u).1 = N ∧ (F.R v).1 = N)

theorem barrierEdge_symm {N R : ℤ} {A C : ℕ → ℤ × ℤ} {u v : ℤ × ℤ}
    (h : barrierEdge F N R A C u v) : barrierEdge F N R A C v u :=
  ⟨h.2.1, h.1, fun h' => h.2.2.1 ⟨h'.2, h'.1⟩, fun h' => h.2.2.2 ⟨h'.2, h'.1⟩⟩

/-- The `ℓ¹` displacement along a nearest-neighbour path is at most the number of steps. -/
theorem abs_add_abs_le_steps {f : ℕ → ℤ × ℤ} (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (i k : ℕ) : |(f (i + k)).1 - (f i).1| + |(f (i + k)).2 - (f i).2| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hf (i + k)
    rw [squareLattice_adj_iff] at h
    rw [show i + (k + 1) = i + k + 1 by omega]
    push_cast
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      [have := abs_sub_le ((f (i + k)).1 + 1) (f (i + k)).1 (f i).1;
       have := abs_sub_le ((f (i + k)).2 + 1) (f (i + k)).2 (f i).2;
       have := abs_sub_le ((f (i + k)).1 - 1) (f (i + k)).1 (f i).1;
       have := abs_sub_le ((f (i + k)).2 - 1) (f (i + k)).2 (f i).2] <;>
      simp at this <;> linarith

/-- **The barrier argument.** -/
theorem protected_of_barrier {B : Barriers μ ρ F} (hreg : Regular B ω) {a c N R : ℤ} (hac : a < c)
    (hN : 1 ≤ N) {xs : ℤ × ℤ} {lam : ℝ}
    (hAC : Disj (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω (base F 0 c)))
    (hAx : Disj (upper F μ ρ ω (base F 0 a)) (upper F μ ρ ω xs))
    (hCx : Disj (upper F μ ρ ω (base F 0 c)) (upper F μ ρ ω xs))
    (hsA : Stay F 0 (upper F μ ρ ω (base F 0 a))) (hsC : Stay F 0 (upper F μ ρ ω (base F 0 c)))
    (hsx : Stay F N (upper F μ ρ ω xs)) (hxN : (F.R xs).1 = N)
    (hxR : IsRightOf (cline (F.R ∘ upper F μ ρ ω (base F 0 a)) (F.R ∘ upper F μ ρ ω (base F 0 c))
      a c) (F.R xs))
    (hR : ∀ v ∈ range (cline (F.R ∘ upper F μ ρ ω (base F 0 a))
      (F.R ∘ upper F μ ρ ω (base F 0 c)) a c), v.1 ≤ N → |v.2| ≤ R)
    (hlam : ∀ u v (h : grid.Adj u v), barrierEdge F N R (upper F μ ρ ω (base F 0 a))
      (upper F μ ρ ω (base F 0 c)) u v → lam ≤ ω ⟨s(u, v), h⟩)
    (hcomp : ∀ p q : ℤ × ℤ, (F.R p).1 = 0 → a < (F.R p).2 → (F.R p).2 < c → (F.R q).1 = N →
      fhT F (upper F μ ρ ω (base F 0 a)) N < (F.R q).2 →
      (F.R q).2 < fhT F (upper F μ ρ ω (base F 0 c)) N →
      (passageTime ω p q : ℝ) < lam * (|(F.R q).1 - (F.R p).1| + |(F.R q).2 - (F.R p).2|))
    (z : ℤ × ℤ) (hzD : ¬ (0 ≤ (F.R z).1 ∧ |(F.R z).2| ≤ R)) (hzN : (F.R z).1 ≤ N) :
    Disj (upper F μ ρ ω z) (upper F μ ρ ω xs) := by
  have hA := isTop_upper hreg (base F 0 a)
  have hC := isTop_upper hreg (base F 0 c)
  have hX := isTop_upper hreg xs
  have hZ := isTop_upper hreg z
  set A := upper F μ ρ ω (base F 0 a)
  set C := upper F μ ρ ω (base F 0 c)
  set X := upper F μ ρ ω xs
  set Z := upper F μ ρ ω z
  have hAdj : ∀ {g : ℕ → ℤ × ℤ} {w : ℤ × ℤ}, g ∈ directedRays ω (contactArc μ ρ) w →
      ∀ n, squareLattice.Adj (F.R (g n)) (F.R (g (n + 1))) := fun hg n => F.adj_grid (hg.1.2.1 n)
  -- the corridor
  have hcor : Corridor (F.R ∘ A) (F.R ∘ C) a c :=
    { hac := hac
      adjA := hAdj hA.1
      adjC := hAdj hC.1
      injA := F.injective.comp (isRay_injective_of_pos hreg.pos hA.1.1.2)
      injC := F.injective.comp (isRay_injective_of_pos hreg.pos hC.1.1.2)
      A0 := by simp [Function.comp, hA.1.1.1, R_base]
      C0 := by simp [Function.comp, hC.1.1.1, R_base]
      sA := hsA
      sC := hsC
      disj := fun i j e => hAC i j (F.injective e)
      tA := tendsto_fst_of_mem hreg hA.1
      tC := tendsto_fst_of_mem hreg hC.1 }
  set Λ := cline (F.R ∘ A) (F.R ∘ C) a c
  have hL := isLine_cline hcor
  have hcf := columnFinite_cline hcor
  have hnot := not_isLeftOf_and_isRightOf hL hcf
  have hmemΛ : ∀ {v : ℤ × ℤ}, F.R v ∈ range Λ → v ∈ range A ∨ v ∈ range C ∨
      ((F.R v).1 = 0 ∧ a ≤ (F.R v).2 ∧ (F.R v).2 ≤ c) := by
    intro v hv
    rcases (mem_range_cline hcor).1 hv with h | h | h
    · exact Or.inl (F.mem_range_comp_iff.1 h)
    · exact Or.inr (Or.inl (F.mem_range_comp_iff.1 h))
    · exact Or.inr (Or.inr h)
  by_contra hmeet
  simp only [Disj, not_forall, not_not] at hmeet
  -- `Z` avoids `A` and `C`
  have hZA : ∀ k, Z k ∉ range A := by
    rintro k ⟨m, hm⟩
    obtain ⟨i, j, hij⟩ := hmeet
    exact not_disj_of_coalesce (Coalesce.trans' (Coalesce.symm' (coalesce_of_meet hreg hm.symm))
      (coalesce_of_meet hreg hij)) hAx
  have hZC : ∀ k, Z k ∉ range C := by
    rintro k ⟨m, hm⟩
    obtain ⟨i, j, hij⟩ := hmeet
    exact not_disj_of_coalesce (Coalesce.trans' (Coalesce.symm' (coalesce_of_meet hreg hm.symm))
      (coalesce_of_meet hreg hij)) hCx
  -- the first vertex of `Z` on `X`
  classical
  have hex : ∃ i, ∃ j, Z i = X j := hmeet
  set iy := Nat.find hex
  obtain ⟨jy, hjy⟩ := Nat.find_spec hex
  -- `X` lies on the right of the corridor line
  have hXright : ∀ j, IsRightOf Λ (F.R (X j)) := by
    intro j
    have hoff : ∀ k, F.R (X k) ∉ range Λ := by
      intro k hk
      rcases hmemΛ hk with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨h0, -, -⟩
      · exact hAx m k hm
      · exact hCx m k hm
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hX.1.1.1, hxN] at h0; omega
        · have := hsx k hk0; omega
    have := isRightOf_iff_of_steps (ℓ := Λ) (f := fun k => F.R (X k)) (k := 0) (j := j)
      (Nat.zero_le _) (fun k _ _ => hAdj hX.1 k) (fun k _ _ => hoff k)
    rw [← this, hX.1.1.1]
    exact hxR
  have hsX : ∀ j, N ≤ (F.R (X j)).1 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hX.1.1.1, hxN]
    · exact (hsx j hj).le
  -- `Z` starts on the left
  have hzL : IsLeftOf Λ (F.R z) := by
    by_cases hz0 : (F.R z).1 < 0
    · exact isLeftOf_neg hcor hz0
    · refine isLeftOf_far hcor hR hzN ?_
      by_contra hle
      exact hzD ⟨by omega, not_lt.1 hle⟩
  -- `Z` crosses the base before `y`
  have hbase : ∃ k ≤ iy, (F.R (Z k)).1 = 0 ∧ a ≤ (F.R (Z k)).2 ∧ (F.R (Z k)).2 ≤ c := by
    have hyR : IsRightOf Λ (F.R (Z iy)) := by rw [hjy]; exact hXright jy
    obtain ⟨v, hv, hvΛ⟩ := exists_mem_range_of_isLeftOf_of_isRightOf hL hcf hzL hyR
      ((seqWalk (fun k => F.R (Z k)) (hAdj hZ.1) 0 iy).copy (by simp [hZ.1.1.1]) (by simp))
    rw [SimpleGraph.Walk.support_copy] at hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff _ _ 0 iy).1 hv
    rcases hmemΛ (by simpa using hvΛ) with h | h | h
    · exact absurd h (hZA _)
    · exact absurd h (hZC _)
    · exact ⟨0 + k, by omega, by simpa using h⟩
  -- the last base visit `p` before `y`
  have hyR : IsRightOf Λ (F.R (Z iy)) := by rw [hjy]; exact hXright jy
  set Pb : ℕ → Prop := fun k => (F.R (Z k)).1 = 0 ∧ a ≤ (F.R (Z k)).2 ∧ (F.R (Z k)).2 ≤ c
  obtain ⟨k0, hk0, hk0b⟩ := hbase
  set ip := Nat.findGreatest Pb iy
  have hip : Pb ip := Nat.findGreatest_spec hk0 hk0b
  have hip_le : ip ≤ iy := Nat.findGreatest_le iy
  have hip_max : ∀ k, ip < k → k ≤ iy → ¬ Pb k := fun k h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hbaseΛ : ∀ k, Pb k → F.R (Z k) ∈ range Λ := fun k hk =>
    (mem_range_cline hcor).2 (Or.inr (Or.inr hk))
  have hoffZ : ∀ k, ip < k → k ≤ iy → F.R (Z k) ∉ range Λ := by
    intro k h1 h2 hk
    rcases hmemΛ hk with h | h | h
    · exact hZA k h
    · exact hZC k h
    · exact hip_max k h1 h2 h
  have hip_lt : ip < iy := by
    rcases hip_le.lt_or_eq with h | h
    · exact h
    · exact absurd (hbaseΛ ip hip) (by rw [h]; exact hyR.notMem_range)
  have hright : ∀ k, ip < k → k ≤ iy → IsRightOf Λ (F.R (Z k)) := by
    intro k h1 h2
    exact (isRightOf_iff_of_steps (ℓ := Λ) (f := fun k => F.R (Z k)) h2
      (fun m _ _ => hAdj hZ.1 m) (fun m hm1 hm2 => hoffZ m (by omega) hm2)).2 hyR
  -- the first visit `q` of `{s = N}` after `p`
  have hsy : N ≤ (F.R (Z iy)).1 := by rw [hjy]; exact hsX jy
  have hQex : ∃ k, ip < k ∧ (F.R (Z k)).1 = N ∧ k ≤ iy := by
    obtain ⟨n, h1, h2, h3⟩ := seq_ivt_up (f := fun k => F.R (Z k)) (hAdj hZ.1) (i := ip)
      (M := N) (by rw [hip.1]; omega) iy hip_le hsy
    refine ⟨n, ?_, h3, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact h
    · subst h; rw [hip.1] at h3; omega
  have hQ : ∃ k, ip < k ∧ (F.R (Z k)).1 = N := by
    obtain ⟨k, h1, h2, -⟩ := hQex; exact ⟨k, h1, h2⟩
  set iq := Nat.find hQ
  obtain ⟨hiq1, hiq2⟩ := Nat.find_spec hQ
  have hiq_le : iq ≤ iy := by
    obtain ⟨k, h1, h2, h3⟩ := hQex
    exact (Nat.find_min' hQ ⟨h1, h2⟩).trans h3
  have hbelow : ∀ k, ip < k → k < iq → (F.R (Z k)).1 < N := by
    intro k h1 h2
    by_contra hge
    obtain ⟨n, hn1, hn2, hn3⟩ := seq_ivt_up (f := fun k => F.R (Z k)) (hAdj hZ.1) (i := ip)
      (M := N) (by rw [hip.1]; omega) k h1.le (not_lt.1 hge)
    have hn : ip < n := by
      rcases hn1.lt_or_eq with h | h
      · exact h
      · subst h; rw [hip.1] at hn3; omega
    exact Nat.find_min hQ (lt_of_le_of_lt hn2 h2) ⟨hn, hn3⟩
  -- the crossing stays in the box
  have hin : ∀ k, ip < k → k ≤ iq → 1 ≤ (F.R (Z k)).1 ∧ (F.R (Z k)).1 ≤ N ∧
      |(F.R (Z k)).2| ≤ R := by
    intro k h1 h2
    have hsN : (F.R (Z k)).1 ≤ N := by
      rcases h2.lt_or_eq with h | h
      · exact (hbelow k h1 h).le
      · rw [h, hiq2]
    obtain ⟨h3, h4⟩ := right_bounds hcor hR (hright k h1 (h2.trans hiq_le)) hsN
    exact ⟨h3, hsN, h4⟩
  have hpR : |(F.R (Z ip)).2| ≤ R := hR _ (hbaseΛ ip hip) (by rw [hip.1]; omega)
  have hpa : a < (F.R (Z ip)).2 := by
    rcases hip.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hZA ip
      refine ⟨0, F.injective ?_⟩
      rw [hA.1.1.1, R_base]
      exact Prod.ext hip.1.symm h
  have hpc : (F.R (Z ip)).2 < c := by
    rcases hip.2.2.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hZC ip
      refine ⟨0, F.injective ?_⟩
      rw [hC.1.1.1, R_base]
      exact Prod.ext hip.1.symm h.symm
  -- the crossing uses only barrier edges
  have hedge : ∀ k, ip ≤ k → k < iq → barrierEdge F N R A C (Z k) (Z (k + 1)) := by
    intro k h1 h2
    have hu : 0 ≤ (F.R (Z k)).1 ∧ (F.R (Z k)).1 ≤ N ∧ |(F.R (Z k)).2| ≤ R ∧ Z k ∉ range A ∧
        Z k ∉ range C := by
      rcases h1.lt_or_eq with h | h
      · obtain ⟨h3, h4, h5⟩ := hin k h h2.le
        exact ⟨by omega, h4, h5, hZA k, hZC k⟩
      · subst h
        exact ⟨by rw [hip.1], by rw [hip.1]; omega, hpR, hZA _, hZC _⟩
    obtain ⟨h3, h4, h5⟩ := hin (k + 1) (by omega) h2
    refine ⟨hu, ⟨by omega, h4, h5, hZA _, hZC _⟩, fun h => by omega, fun h => ?_⟩
    rcases h1.lt_or_eq with h' | h'
    · have := hbelow k h' h2; omega
    · subst h'; rw [hip.1] at h; omega
  -- the first hits of `A` and `C`
  have hAs := tendsto_fst_of_mem hreg hA.1
  have hCs := tendsto_fst_of_mem hreg hC.1
  have hA0 : F.R (A 0) = (0, a) := by rw [hA.1.1.1, R_base]
  have hC0 : F.R (C 0) = (0, c) := by rw [hC.1.1.1, R_base]
  obtain ⟨μA, hμA, hμA1, hμA2⟩ := firstHit_spec (f := fun k => F.R (A k)) (hAdj hA.1) hAs
    (M := N) (show (F.R (A 0)).1 ≤ N by rw [hA0]; omega)
  obtain ⟨μC, hμC, hμC1, hμC2⟩ := firstHit_spec (f := fun k => F.R (C k)) (hAdj hC.1) hCs
    (M := N) (show (F.R (C 0)).1 ≤ N by rw [hC0]; omega)
  have hAstrip : ∀ v ∈ (seqWalk (fun k => F.R (A k)) (hAdj hA.1) 0 μA).support,
      0 ≤ v.1 ∧ v.1 ≤ N := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff _ _ 0 μA).1 hv
    refine ⟨fst_nonneg_A hcor _, ?_⟩
    rcases hk.lt_or_eq with h | h
    · exact (hμA2 _ (by omega)).le
    · simp only [zero_add, h]; exact hμA1.le
  have hCstrip : ∀ v ∈ (seqWalk (fun k => F.R (C k)) (hAdj hC.1) 0 μC).support,
      0 ≤ v.1 ∧ v.1 ≤ N := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff _ _ 0 μC).1 hv
    refine ⟨fst_nonneg_C hcor _, ?_⟩
    rcases hk.lt_or_eq with h | h
    · exact (hμC2 _ (by omega)).le
    · simp only [zero_add, h]; exact hμC1.le
  have hZstrip : ∀ v ∈ (seqWalk (fun k => F.R (Z k)) (hAdj hZ.1) ip (iq - ip)).support,
      0 ≤ v.1 ∧ v.1 ≤ N := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (mem_support_seqWalk_iff _ _ ip (iq - ip)).1 hv
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp only [add_zero]; rw [hip.1]; omega
    · obtain ⟨h3, h4, -⟩ := hin (ip + k) (by omega) (by omega); exact ⟨by omega, h4⟩
  have hiqe : ip + (iq - ip) = iq := by omega
  have hqA : fhT F A N < (F.R (Z iq)).2 := by
    unfold fhT
    have hfh : Planar.firstHit (F.R ∘ A) N = F.R (A μA) := hμA
    rw [hfh]
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · obtain ⟨v, hv1, hv2⟩ := exists_mem_support_of_strip
        (seqWalk (fun k => F.R (A k)) (hAdj hA.1) 0 μA)
        (seqWalk (fun k => F.R (Z k)) (hAdj hZ.1) ip (iq - ip)) hAstrip hZstrip
        (by simp [hA0]) (show (F.R (Z ip)).1 = 0 from hip.1) (by simpa using hμA1)
        (show (F.R (Z (ip + (iq - ip)))).1 = N by rw [hiqe]; exact hiq2)
        (show (F.R (A (0 + 0))).2 < (F.R (Z ip)).2 by rw [zero_add, hA0]; exact hpa)
        (by simpa [hiqe] using h)
      obtain ⟨m, -, rfl⟩ := (mem_support_seqWalk_iff _ _ 0 μA).1 hv1
      obtain ⟨k, -, hk⟩ := (mem_support_seqWalk_iff _ _ ip (iq - ip)).1 hv2
      exact hZA _ ⟨0 + m, F.injective hk.symm⟩
    · exact hZA iq ⟨μA, F.injective (Prod.ext (hμA1.trans hiq2.symm) h.symm)⟩
  have hqC : (F.R (Z iq)).2 < fhT F C N := by
    unfold fhT
    have hfh : Planar.firstHit (F.R ∘ C) N = F.R (C μC) := hμC
    rw [hfh]
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · obtain ⟨v, hv1, hv2⟩ := exists_mem_support_of_strip
        (seqWalk (fun k => F.R (Z k)) (hAdj hZ.1) ip (iq - ip))
        (seqWalk (fun k => F.R (C k)) (hAdj hC.1) 0 μC) hZstrip hCstrip
        (show (F.R (Z ip)).1 = 0 from hip.1) (by simp [hC0])
        (show (F.R (Z (ip + (iq - ip)))).1 = N by rw [hiqe]; exact hiq2)
        (by simpa using hμC1) (show (F.R (Z ip)).2 < (F.R (C (0 + 0))).2 by rw [zero_add, hC0]; exact hpc)
        (by simpa [hiqe] using h)
      obtain ⟨k, -, hk⟩ := (mem_support_seqWalk_iff _ _ ip (iq - ip)).1 hv1
      obtain ⟨m, -, rfl⟩ := (mem_support_seqWalk_iff _ _ 0 μC).1 hv2
      exact hZC _ ⟨0 + m, F.injective hk.symm⟩
    · exact hZC iq ⟨μC, F.injective (Prod.ext (hμC1.trans hiq2.symm) h)⟩
  -- the cost comparison
  have hcmp := hcomp (Z ip) (Z iq) hip.1 hpa hpc hiq2 hqA hqC
  have hsum : (passageTime ω (Z ip) (Z (ip + (iq - ip))) : ℝ) =
      ∑ k ∈ Finset.range (iq - ip), wt ω (Z (ip + k)) (Z (ip + k + 1)) :=
    ((Exist.isRay_iff ω Z).1 hZ.1.1.2).2 ip (iq - ip)
  rw [hiqe] at hsum
  have hlow : ((iq - ip : ℕ) : ℝ) * lam ≤ passageTime ω (Z ip) (Z iq) := by
    rw [hsum]
    have : ∀ k ∈ Finset.range (iq - ip), lam ≤ wt ω (Z (ip + k)) (Z (ip + k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hadj := hZ.1.1.2.1 (ip + k)
      simp only [wt, hadj, dite_true]
      exact hlam _ _ hadj (hedge (ip + k) (by omega) (by omega))
    calc ((iq - ip : ℕ) : ℝ) * lam = ∑ k ∈ Finset.range (iq - ip), lam := by simp
      _ ≤ _ := Finset.sum_le_sum this
  have hsteps := abs_add_abs_le_steps (f := fun k => F.R (Z k)) (hAdj hZ.1) ip (iq - ip)
  rw [hiqe] at hsteps
  have hsteps' : (|(F.R (Z iq)).1 - (F.R (Z ip)).1| + |(F.R (Z iq)).2 - (F.R (Z ip)).2| : ℝ) ≤
      ((iq - ip : ℕ) : ℝ) := by exact_mod_cast hsteps
  have hT0 : (0 : ℝ) ≤ passageTime ω (Z ip) (Z iq) := NNReal.coe_nonneg _
  have hl0 : (0 : ℝ) ≤ |((F.R (Z iq)).1 : ℝ) - (F.R (Z ip)).1| +
      |((F.R (Z iq)).2 : ℝ) - (F.R (Z ip)).2| := by positivity
  push_cast at hcmp
  have hlam0 : 0 < lam := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hl0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsteps' hlam0.le
  push_cast at hmul
  linarith

end AhlbergHoffman.R418.Shield
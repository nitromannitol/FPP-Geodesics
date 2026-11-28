/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Planar.ChartCrossUp
public import AhlbergHoffman.Bigeo.Part1.Planar.ChartOrder
public import AhlbergHoffman.Infra.RayGlue

/-!
# Trapping a ray between two rays in a cone

Deterministic core of `confined_of_endpoints`: if two rays `a`, `b` from `z` lie in the cone, and a
third ray `p` from `z` arrives strictly between them on a row `N`, then `p` lies in the cone (for the upper
cone with high rows; the lower cone with low rows is symmetric).
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open SimpleGraph AhlbergHoffman

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

theorem exists_walk_seg {f : ℕ → ℤ × ℤ} (hf : ∀ n, grid.Adj (f n) (f (n + 1))) {i j : ℕ} (hij : i ≤ j) :
    ∃ W : grid.Walk (f i) (f j), ∀ v, v ∈ W.support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ f k = v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine ⟨raySegment f hf i d, fun v => ?_⟩
  rw [Glue.support_raySegment, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨i + k, by omega, by simp at hk; omega, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k - i, by simp; omega, by rw [show i + (k - i) = k by omega]⟩

theorem x2_adj {u v : ℤ × ℤ} (h : grid.Adj u v) : J.x2 v ≤ J.x2 u + 1 ∧ J.x2 u ≤ J.x2 v + 1 := by
  have := J.F.adj_grid h
  rw [Planar.squareLattice_adj_iff] at this
  simp only [Chart.x2]
  omega

theorem le_of_isFirstArrival {f : ℕ → ℤ × ℤ} (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (h : ℤ × ℤ → ℤ) (hh : ∀ u v, grid.Adj u v → h v ≤ h u + 1) {N : ℤ} {i : ℕ}
    (hi : IsFirstArrival f {w | h w = N} i) (h0 : h (f 0) ≤ N) : ∀ m ≤ i, h (f m) ≤ N := by
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 : h (f m) ≠ N := fun e => hi.2 m (by omega) e
    have := hh _ _ (hf m)
    omega

theorem inner_e1_sub (v z : ℤ × ℤ) :
    inner ℝ J.F.e₁ (toPlane v - toPlane z) = ((J.x1 v - J.x1 z : ℤ) : ℝ) := by
  rw [inner_sub_right, ← J.F.fst_eq, ← J.F.fst_eq]; simp [Chart.x1]

theorem inner_e2_sub (v z : ℤ × ℤ) :
    inner ℝ J.F.e₂ (toPlane v - toPlane z) = ((J.x2 v - J.x2 z : ℤ) : ℝ) := by
  rw [inner_sub_right, ← J.F.snd_eq, ← J.F.snd_eq]; simp [Chart.x2]

theorem not_mem_upperCone_of_le {z : ℤ × ℤ} {H : ℝ} {u w : ℤ × ℤ}
    (hw : toPlane w ∉ upperCone J z H) (h1 : J.x1 u = J.x1 w) (h2 : J.x2 u ≤ J.x2 w) :
    toPlane u ∉ upperCone J z H := by
  rw [mem_upperCone, inner_e1_sub, inner_e2_sub] at hw ⊢
  intro hu
  apply hw
  rw [h1] at hu
  have : ((J.x2 u - J.x2 z : ℤ) : ℝ) ≤ ((J.x2 w - J.x2 z : ℤ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

theorem not_mem_lowerCone_of_ge {z : ℤ × ℤ} {H : ℝ} {u w : ℤ × ℤ}
    (hw : toPlane w ∉ lowerCone J z H) (h1 : J.x1 u = J.x1 w) (h2 : J.x2 w ≤ J.x2 u) :
    toPlane u ∉ lowerCone J z H := by
  rw [mem_lowerCone, inner_e1_sub, inner_e2_sub] at hw ⊢
  intro hu
  apply hw
  rw [h1] at hu
  have : ((J.x2 w - J.x2 z : ℤ) : ℝ) ≤ ((J.x2 u - J.x2 z : ℤ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

/-- The concatenated walk `a[0..ia]⁻¹ ++ b[0..ib]` with its support. -/
theorem exists_walk_two {a b : ℕ → ℤ × ℤ} (ha : ∀ n, grid.Adj (a n) (a (n + 1)))
    (hb : ∀ n, grid.Adj (b n) (b (n + 1))) (h0 : a 0 = b 0) (ia ib : ℕ) :
    ∃ P : grid.Walk (a ia) (b ib), ∀ v, v ∈ P.support ↔
      (∃ k, k ≤ ia ∧ a k = v) ∨ (∃ k, k ≤ ib ∧ b k = v) := by
  obtain ⟨Wa, hWa⟩ := exists_walk_seg ha (Nat.zero_le ia)
  obtain ⟨Wb, hWb⟩ := exists_walk_seg hb (Nat.zero_le ib)
  refine ⟨Wa.reverse.append (Wb.copy h0.symm rfl), fun v => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_copy, hWa, hWb]
  constructor
  · rintro (⟨k, -, h, rfl⟩ | ⟨k, -, h, rfl⟩)
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr ⟨k, h, rfl⟩
  · rintro (⟨k, h, rfl⟩ | ⟨k, h, rfl⟩)
    · exact Or.inl ⟨k, Nat.zero_le _, h, rfl⟩
    · exact Or.inr ⟨k, Nat.zero_le _, h, rfl⟩

theorem exists_abs_le (f : ℕ → ℤ) (n : ℕ) : ∃ M : ℤ, ∀ k ≤ n, |f k| ≤ M :=
  ⟨∑ k ∈ Finset.range (n + 1), |f k|, fun k hk =>
    Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))⟩

theorem upper_trap {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {z : ℤ × ℤ} {H : ℝ} {a b p : ℕ → ℤ × ℤ} (ha : a ∈ rays ω z) (hb : b ∈ rays ω z)
    (hp : p ∈ rays ω z) (hac : ∀ n, toPlane (a n) ∈ upperCone J z H)
    (hbc : ∀ n, toPlane (b n) ∈ upperCone J z H) {n₀ : ℕ}
    (hn₀ : toPlane (p n₀) ∉ upperCone J z H) {N : ℤ} (hN : ∀ k ≤ n₀, J.x2 (p k) < N)
    (hab : J.ArrivesLeft a p N) (hpb : J.ArrivesLeft p b N) : False := by
  have hta := Glue.treeLike_of_mem_rays hu hp ha
  have htb := Glue.treeLike_of_mem_rays hu hp hb
  obtain ⟨ha0, hga, -⟩ := ha
  obtain ⟨hb0, hgb, -⟩ := hb
  obtain ⟨hp0, hgp, -⟩ := hp
  obtain ⟨ia, ip, hia, hip, hx1⟩ := hab
  obtain ⟨ip', ib, hip', hib, hx2⟩ := hpb
  have e : ip' = ip := isFirstArrival_unique hip' hip
  rw [e] at hx2
  have hh : ∀ u v, grid.Adj u v → J.x2 v ≤ J.x2 u + 1 := fun u v h => (x2_adj J h).1
  have hz : J.x2 (p 0) < N := hN 0 (Nat.zero_le _)
  have bA := le_of_isFirstArrival hga J.x2 hh hia (by rw [ha0, ← hp0]; exact hz.le)
  have bB := le_of_isFirstArrival hgb J.x2 hh hib (by rw [hb0, ← hp0]; exact hz.le)
  have bP := le_of_isFirstArrival hgp J.x2 hh hip hz.le
  have hn : n₀ ≤ ip := by
    by_contra hc
    have := hN ip (by omega)
    have h2 : J.x2 (p ip) = N := hip.1
    omega
  obtain ⟨P, hPm⟩ := exists_walk_two hga hgb (ha0.trans hb0.symm) ia ib
  obtain ⟨Wq, hWq⟩ := exists_walk_seg hgp hn
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_chartHalfPlane J P Wq.reverse (N := N)
    (fun v hv => by
      rcases (hPm v).1 hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact bA k hk
      · exact bB k hk)
    (fun v hv => by
      rw [Walk.support_reverse, List.mem_reverse, hWq] at hv
      obtain ⟨k, -, hk, rfl⟩ := hv
      exact bP k hk)
    hia.1 hib.1 hip.1 hx1 hx2
    (fun k hk => by
      rw [hPm] at hk
      have h1 : J.x1 (J.F.R.symm (J.x1 (p n₀), J.x2 (p n₀) - k)) = J.x1 (p n₀) := by
        simp [Chart.x1]
      have h2 : J.x2 (J.F.R.symm (J.x1 (p n₀), J.x2 (p n₀) - k)) ≤ J.x2 (p n₀) := by
        simp [Chart.x2]
      rcases hk with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
      · exact not_mem_upperCone_of_le J hn₀ h1 h2 (by rw [← hj]; exact hac j)
      · exact not_mem_upperCone_of_le J hn₀ h1 h2 (by rw [← hj]; exact hbc j))
  rw [Walk.support_reverse, List.mem_reverse, hWq] at hvQ
  obtain ⟨m, hm1, hm2, rfl⟩ := hvQ
  rcases (hPm _).1 hvP with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · have := (hta m j hj.symm).2 n₀ (by have := (hta m j hj.symm).1; omega)
    exact hn₀ (this ▸ hac n₀)
  · have := (htb m j hj.symm).2 n₀ (by have := (htb m j hj.symm).1; omega)
    exact hn₀ (this ▸ hbc n₀)

theorem lower_trap {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {z : ℤ × ℤ} {H : ℝ} {a b p : ℕ → ℤ × ℤ} (ha : a ∈ rays ω z) (hb : b ∈ rays ω z)
    (hp : p ∈ rays ω z) (hac : ∀ n, toPlane (a n) ∈ lowerCone J z H)
    (hbc : ∀ n, toPlane (b n) ∈ lowerCone J z H) {n₀ : ℕ}
    (hn₀ : toPlane (p n₀) ∉ lowerCone J z H) {N : ℤ} (hN : ∀ k ≤ n₀, N < J.x2 (p k))
    (hab : J.ArrivesLeft a p N) (hpb : J.ArrivesLeft p b N) : False := by
  have hta := Glue.treeLike_of_mem_rays hu hp ha
  have htb := Glue.treeLike_of_mem_rays hu hp hb
  obtain ⟨ha0, hga, -⟩ := ha
  obtain ⟨hb0, hgb, -⟩ := hb
  obtain ⟨hp0, hgp, -⟩ := hp
  obtain ⟨ia, ip, hia, hip, hx1⟩ := hab
  obtain ⟨ip', ib, hip', hib, hx2⟩ := hpb
  have e : ip' = ip := isFirstArrival_unique hip' hip
  rw [e] at hx2
  have hh : ∀ u v, grid.Adj u v → (fun w => -J.x2 w) v ≤ (fun w => -J.x2 w) u + 1 :=
    fun u v h => by have := (x2_adj J h).2; show -J.x2 v ≤ -J.x2 u + 1; omega
  have row : ∀ {f : ℕ → ℤ × ℤ} {i : ℕ}, IsFirstArrival f (J.row N) i →
      IsFirstArrival f {w | (fun w => -J.x2 w) w = -N} i := by
    intro f i h
    have : {w | (fun w => -J.x2 w) w = -N} = J.row N := by
      ext w; simp only [Chart.row, Set.mem_ofPred_eq]; omega
    rw [this]; exact h
  have hz : J.x2 (p 0) > N := hN 0 (Nat.zero_le _)
  have bA := le_of_isFirstArrival hga _ hh (row hia) (by rw [ha0, ← hp0]; omega)
  have bB := le_of_isFirstArrival hgb _ hh (row hib) (by rw [hb0, ← hp0]; omega)
  have bP := le_of_isFirstArrival hgp _ hh (row hip) (by omega)
  have hn : n₀ ≤ ip := by
    by_contra hc
    have := hN ip (by omega)
    have h2 : J.x2 (p ip) = N := hip.1
    omega
  obtain ⟨P, hPm⟩ := exists_walk_two hga hgb (ha0.trans hb0.symm) ia ib
  obtain ⟨Wq, hWq⟩ := exists_walk_seg hgp hn
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_chartHalfPlane_up J P Wq.reverse (N := N)
    (fun v hv => by
      rcases (hPm v).1 hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · have := bA k hk; omega
      · have := bB k hk; omega)
    (fun v hv => by
      rw [Walk.support_reverse, List.mem_reverse, hWq] at hv
      obtain ⟨k, -, hk, rfl⟩ := hv
      have := bP k hk; omega)
    hia.1 hib.1 hip.1 hx1 hx2
    (fun k hk => by
      rw [hPm] at hk
      have h1 : J.x1 (J.F.R.symm (J.x1 (p n₀), J.x2 (p n₀) + k)) = J.x1 (p n₀) := by
        simp [Chart.x1]
      have h2 : J.x2 (p n₀) ≤ J.x2 (J.F.R.symm (J.x1 (p n₀), J.x2 (p n₀) + k)) := by
        simp [Chart.x2]
      rcases hk with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
      · exact not_mem_lowerCone_of_ge J hn₀ h1 h2 (by rw [← hj]; exact hac j)
      · exact not_mem_lowerCone_of_ge J hn₀ h1 h2 (by rw [← hj]; exact hbc j))
  rw [Walk.support_reverse, List.mem_reverse, hWq] at hvQ
  obtain ⟨m, hm1, hm2, rfl⟩ := hvQ
  rcases (hPm _).1 hvP with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · have := (hta m j hj.symm).2 n₀ (by have := (hta m j hj.symm).1; omega)
    exact hn₀ (this ▸ hac n₀)
  · have := (htb m j hj.symm).2 n₀ (by have := (htb m j hj.symm).1; omega)
    exact hn₀ (this ▸ hbc n₀)

end AhlbergHoffman.Bigeo.Part1

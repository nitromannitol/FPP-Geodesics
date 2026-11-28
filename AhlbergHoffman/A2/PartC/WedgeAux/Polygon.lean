/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Curve

/-!
# A lattice polygon through two ray steps

The finite box construction used to prove the polygonal approximation statement for the wedge curve.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

private theorem coord_eq_of_mem_segment {a b p : Plane} {i : Fin 2} (hab : a.ofLp i = b.ofLp i)
    (hp : p ∈ segment ℝ a b) : p.ofLp i = a.ofLp i := by
  rw [segment_eq_image'] at hp
  rcases hp with ⟨t, ht, rfl⟩
  simp [hab]

private theorem coords_bounded_by_steps {f : ℕ → ℤ × ℤ} {x : ℤ × ℤ}
    (hf0 : f 0 = x) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) (i : ℕ) :
    -(abs x.1 + (i : ℤ)) ≤ (f i).1 ∧ (f i).1 ≤ abs x.1 + (i : ℤ) ∧
      -(abs x.2 + (i : ℤ)) ≤ (f i).2 ∧ (f i).2 ≤ abs x.2 + (i : ℤ) := by
  induction i with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [hf0]
      constructor
      · simpa only [neg_neg] using neg_le_neg (neg_le_abs x.1)
      constructor
      · exact le_abs_self _
      constructor
      · simpa only [neg_neg] using neg_le_neg (neg_le_abs x.2)
      · exact le_abs_self _
  | succ i ih =>
      have ha := hf i
      rw [squareLattice_adj_iff] at ha
      rcases ih with ⟨h1, h2, h3, h4⟩
      rcases ha with h | h | h | h <;> constructor <;> omega

private theorem inBox_of_prefix_index {f : ℕ → ℤ × ℤ} {x : ℤ × ℤ} {r : ℤ} {K i : ℕ}
    (hf0 : f 0 = x) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (h1 : abs x.1 + (K : ℤ) < r) (h2 : abs x.2 + (K : ℤ) < r) (hi : i ≤ K) :
    InBox r (f i) := by
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := coords_bounded_by_steps hf0 hf i
  unfold InBox
  constructor <;> omega

private theorem mem_segment_coord_eq {a b : ℤ × ℤ} {i : Fin 2} {p : Plane}
    (hab : (toPlane a).ofLp i = (toPlane b).ofLp i)
    (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) : p.ofLp i = (toPlane a).ofLp i :=
  coord_eq_of_mem_segment hab hp

private theorem norm_ge_of_boundary_edge {r : ℤ} (hr : 0 < r) {u v : ℤ × ℤ}
    (hu : InClosedBox r u) (hu' : ¬ InBox r u)
    (hv : InClosedBox r v) (hv' : ¬ InBox r v)
    (hadj : squareLattice.Adj u v) {p : Plane}
    (hp : p ∈ segment ℝ (toPlane u) (toPlane v)) : (r : ℝ) ≤ ‖p‖ := by
  unfold InClosedBox at hu hv
  unfold InBox at hu' hv'
  have huB : u.1 = r ∨ u.1 = -r ∨ u.2 = r ∨ u.2 = -r := by
    omega
  rw [squareLattice_adj_iff] at hadj
  have hside : (u.1 = r ∧ v.1 = r) ∨ (u.1 = -r ∧ v.1 = -r) ∨
      (u.2 = r ∧ v.2 = r) ∨ (u.2 = -r ∧ v.2 = -r) := by
    rcases hadj with h | h | h | h <;> rcases huB with hB | hB | hB | hB <;> omega
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr.le
  rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hp0 := mem_segment_coord_eq (i := 0) (by simp [toPlane, hu, hv]) hp
    have hn := Convex.abs_apply_le_norm p (0 : Fin 2)
    rw [hp0] at hn
    simpa [toPlane, hu, abs_of_nonneg hrR] using hn
  · have hp0 := mem_segment_coord_eq (i := 0) (by simp [toPlane, hu, hv]) hp
    have hn := Convex.abs_apply_le_norm p (0 : Fin 2)
    rw [hp0] at hn
    simpa [toPlane, hu, abs_of_nonneg hrR] using hn
  · have hp1 := mem_segment_coord_eq (i := 1) (by simp [toPlane, hu, hv]) hp
    have hn := Convex.abs_apply_le_norm p (1 : Fin 2)
    rw [hp1] at hn
    simpa [toPlane, hu, abs_of_nonneg hrR] using hn
  · have hp1 := mem_segment_coord_eq (i := 1) (by simp [toPlane, hu, hv]) hp
    have hn := Convex.abs_apply_le_norm p (1 : Fin 2)
    rw [hp1] at hn
    simpa [toPlane, hu, abs_of_nonneg hrR] using hn

/-- For two distinct rays from `x` on the metric event and a step `k` after their fork, there is a simple lattice
polygon through the `k`-th steps of both rays whose curve coincides with the wedge curve `Υ` inside any given
Euclidean ball around the origin. -/
theorem exists_isCycle_wedgeCurve {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) (ρ : ℝ)
    {k : ℕ} (hk : ¬ AgreeUpTo Rm Rp (k + 1)) :
    ∃ (u : ℤ × ℤ) (c : squareLattice.Walk u u), c.IsCycle ∧
      ((Rm k, Rm (k + 1)) ∈ c.darts.map (·.toProd) ∨ (Rm (k + 1), Rm k) ∈ c.darts.map (·.toProd)) ∧
      ((Rp k, Rp (k + 1)) ∈ c.darts.map (·.toProd) ∨ (Rp (k + 1), Rp k) ∈ c.darts.map (·.toProd)) ∧
      ∀ p ∈ walkCurve c, ‖p‖ < ρ → p ∈ wedgeCurve Rm Rp hω hRm hRp hne := by
  classical
  obtain ⟨hRm0, hRmRay⟩ := hRm
  obtain ⟨hRp0, hRpRay⟩ := hRp
  have hroot : Rm 0 = Rp 0 := hRm0.trans hRp0.symm
  have hTree := Glue.treeLike_of_mem_rays hω.2.2 ⟨hRm0, hRmRay⟩ ⟨hRp0, hRpRay⟩
  let d : ℕ := splitIndex Rm Rp
  have hd := splitIndex_spec hroot hne
  have hdFork : (∀ i ≤ d, Rm i = Rp i) ∧ Rm (d + 1) ≠ Rp (d + 1) := by
    simpa only [d] using hd
  have hdk : d ≤ k := by
    by_contra h
    have hlt : k < d := Nat.lt_of_not_ge h
    apply hk
    intro i hi
    exact hdFork.1 i (by omega)
  have hRmPlanar := Glue.isRay_planar hω.1 hRmRay
  have hRpPlanar := Glue.isRay_planar hω.1 hRpRay
  obtain ⟨Nρ, hNρ⟩ := exists_int_gt ρ
  let r : ℤ := max Nρ (max (abs x.1 + (k : ℤ) + 3) (abs x.2 + (k : ℤ) + 3))
  have hr : 0 < r := by
    dsimp [r]
    have h1 : 0 ≤ abs x.1 := abs_nonneg _
    have h2 : 0 ≤ abs x.2 := abs_nonneg _
    omega
  have hrho : ρ < (r : ℝ) := by
    dsimp [r]
    exact lt_of_lt_of_le hNρ (Int.cast_le.mpr (le_max_left _ _))
  have hR1 : abs x.1 + ((k + 1 : ℕ) : ℤ) < r := by
    dsimp [r]
    omega
  have hR2 : abs x.2 + ((k + 1 : ℕ) : ℤ) < r := by
    dsimp [r]
    omega
  have hRmBox : ∀ i ≤ k + 1, InBox r (Rm i) := by
    intro i hi
    exact inBox_of_prefix_index hRm0 hRmPlanar.adj hR1 hR2 hi
  have hRpBox : ∀ i ≤ k + 1, InBox r (Rp i) := by
    intro i hi
    exact inBox_of_prefix_index hRp0 hRpPlanar.adj hR1 hR2 hi
  obtain ⟨ta, hRmInside, hRmClosed, hRmOutside⟩ :=
    exists_exit hRmPlanar r (hRmBox 0 (by omega))
  obtain ⟨tb, hRpInside, hRpClosed, hRpOutside⟩ :=
    exists_exit hRpPlanar r (hRpBox 0 (by omega))
  have hta : k + 1 < ta := by
    by_contra h
    exact hRmOutside (hRmBox ta (by omega))
  have htb : k + 1 < tb := by
    by_contra h
    exact hRpOutside (hRpBox tb (by omega))
  have hdta : d ≤ ta := by omega
  have hdtb : d ≤ tb := by omega
  let L₁ : ℕ := tb - d
  let L₃ : ℕ := ta - d
  have hL₁pos : 0 < L₁ := by dsimp [L₁]; omega
  have hL₃pos : 0 < L₃ := by dsimp [L₃]; omega
  have htb' : d + L₁ = tb := by dsimp [L₁]; omega
  have hta' : d + L₃ = ta := by dsimp [L₃]; omega
  obtain ⟨s, hs0, hsPeriod, hRpExit⟩ := exists_sqPt_eq hr 0 hRpClosed hRpOutside
  have hExitNe : Rm ta ≠ Rp tb := by
    intro he
    obtain ⟨hidx, hpre⟩ := hTree ta tb he
    exact hdFork.2 (hpre (d + 1) (by omega))
  obtain ⟨ell, hell0, hellPeriod, hRmExit⟩ := exists_sqPt_eq hr s hRmClosed hRmOutside
  have hellPos : 0 < ell := by
    by_contra h
    have hellZero : ell = 0 := by omega
    apply hExitNe
    calc
      Rm ta = sqPt r (s + ell) := hRmExit.symm
      _ = sqPt r s := by rw [hellZero, add_zero]
      _ = Rp tb := by simpa using hRpExit
  let L₂ : ℕ := ell.toNat
  have hL₂cast : (L₂ : ℤ) = ell := by
    dsimp [L₂]
    exact Int.toNat_of_nonneg hell0
  have hL₂pos : 0 < L₂ := by omega
  have hL₂period : (L₂ : ℤ) < 8 * r := by rw [hL₂cast]; exact hellPeriod
  have hRpEnd : Rp (d + L₁) = sqPt r s := by
    rw [htb']
    simpa using hRpExit.symm
  have hRmEnd : Rm (d + L₃) = sqPt r (s + L₂) := by
    rw [hta', hL₂cast]
    exact hRmExit.symm
  have hbin : ∀ i < d + L₁, InBox r (Rp i) := by
    intro i hi
    rw [htb'] at hi
    exact hRpInside i hi
  have hain : ∀ i < d + L₃, InBox r (Rm i) := by
    intro i hi
    rw [hta'] at hi
    exact hRmInside i hi
  have hcross : ∀ i j, Rm i = Rp j → j ≤ d := by
    intro i j he
    obtain ⟨hidx, hpre⟩ := hTree i j he
    by_contra hj
    exact hdFork.2 (hpre (d + 1) (by omega))
  have hpolyInj := polyFn_injOn (a := Rm) (b := Rp) hr hRpEnd hRmEnd hL₂pos hL₂period
    hbin hain hRpPlanar.injective hRmPlanar.injective hcross
  let f : ℕ → ℤ × ℤ := polyFn Rm Rp r s d L₁ L₂ L₃
  let N : ℕ := L₁ + L₂ + L₃
  have hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)) := by
    intro n
    dsimp [f]
    exact polyFn_adj hRmPlanar.adj hRpPlanar.adj hr hRpEnd hRmEnd hL₂pos hL₃pos n
  have hEndA : polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + L₂ + L₃) = Rm d := by
    rw [polyFn_a hL₂pos hRmEnd (j := L₃) (by omega)]
    simp
  have hStartB : polyFn Rm Rp r s d L₁ L₂ L₃ 0 = Rp d := by
    rw [polyFn_b (a := Rm) (b := Rp) (r := r) (s := s) (d := d)
      (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (i := 0) (by omega)]
    simp
  have hclosed : f (0 + N) = f 0 := by
    simp only [Nat.zero_add]
    dsimp [f, N]
    rw [hEndA, hStartB]
    exact hdFork.1 d le_rfl
  have hN : 3 ≤ N := by dsimp [N]; omega
  let c : squareLattice.Walk (f 0) (f 0) := (seqWalk f hf 0 N).copy rfl hclosed
  have hcycle : c.IsCycle := by
    dsimp [c]
    exact isCycle_seqWalk hf hN hclosed hpolyInj
  have hdarts : c.darts.map (·.toProd) = (List.range N).map (fun j => (f j, f (j + 1))) := by
    dsimp [c]
    rw [SimpleGraph.Walk.darts_copy, darts_seqWalk]
    simp only [Nat.zero_add]
  have hRpStep : (Rp k, Rp (k + 1)) ∈ c.darts.map (·.toProd) := by
    rw [hdarts]
    apply List.mem_map.mpr
    refine ⟨k - d, List.mem_range.mpr ?_, ?_⟩
    · dsimp [N]
      omega
    · dsimp [f]
      rw [polyFn_b (a := Rm) (b := Rp) (i := k - d) (by omega),
        polyFn_b (a := Rm) (b := Rp) (i := k - d + 1) (by omega)]
      have h0 : d + (k - d) = k := Nat.add_sub_of_le hdk
      have h1 : d + (k - d + 1) = k + 1 := by omega
      rw [h0, h1]
  have hRmStep : (Rm (k + 1), Rm k) ∈ c.darts.map (·.toProd) := by
    rw [hdarts]
    apply List.mem_map.mpr
    let j : ℕ := ta - (k + 1)
    refine ⟨L₁ + L₂ + j, List.mem_range.mpr ?_, ?_⟩
    · dsimp [N, j]
      omega
    · have hj : j < L₃ := by dsimp [j, L₃]; omega
      have hval₀ : d + (L₃ - j) = k + 1 := by dsimp [j, L₃]; omega
      have hval₁ : d + (L₃ - (j + 1)) = k := by dsimp [j, L₃]; omega
      have h0 : f (L₁ + L₂ + j) = Rm (k + 1) := by
        dsimp [f]
        rw [polyFn_a hL₂pos hRmEnd (j := j) (by omega), hval₀]
      have h1 : f (L₁ + L₂ + j + 1) = Rm k := by
        dsimp [f]
        change polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + L₂ + (j + 1)) = Rm k
        rw [polyFn_a hL₂pos hRmEnd (j := j + 1) (by omega), hval₁]
      rw [h0, h1]
  have hafterFork : ∀ i, d ≤ i → ¬ AgreeUpTo Rm Rp (i + 1) := by
    intro i hi hagree
    exact hdFork.2 (hagree (d + 1) (by omega))
  refine ⟨f 0, c, hcycle, Or.inr hRmStep, Or.inl hRpStep, ?_⟩
  intro p hpCurve hpNorm
  simp only [walkCurve, Set.mem_iUnion] at hpCurve
  obtain ⟨dart, hdart, hpseg⟩ := hpCurve
  have hdartProd : dart.toProd ∈ c.darts.map (·.toProd) :=
    List.mem_map.mpr ⟨dart, hdart, rfl⟩
  rw [hdarts] at hdartProd
  obtain ⟨n, hn, heq⟩ := List.mem_map.mp hdartProd
  have hnN : n < N := List.mem_range.mp hn
  have hfst : dart.fst = f n := by
    have h := congrArg Prod.fst heq
    simpa using h.symm
  have hsnd : dart.snd = f (n + 1) := by
    have h := congrArg Prod.snd heq
    simpa using h.symm
  rw [hfst, hsnd] at hpseg
  by_cases hnRp : n < L₁
  · have h0 : f n = Rp (d + n) := by
      dsimp [f]
      exact polyFn_b (a := Rm) (b := Rp) (i := n) (by omega)
    have h1 : f (n + 1) = Rp (d + n + 1) := by
      dsimp [f]
      rw [polyFn_b (a := Rm) (b := Rp) (i := n + 1) (by omega)]
      congr 1
    rw [h0, h1] at hpseg
    simp only [wedgeCurve, Set.mem_iUnion]
    exact ⟨d + n, hafterFork (d + n) (by omega), Or.inr hpseg⟩
  · by_cases hnArc : n < L₁ + L₂
    · obtain ⟨j, rfl⟩ : ∃ j, n = L₁ + j := ⟨n - L₁, by omega⟩
      have hj : j + 1 ≤ L₂ := by omega
      have h0 : f (L₁ + j) = sqPt r (s + j) := by
        dsimp [f]
        exact polyFn_arc hRpEnd (by omega)
      have h1 : f (L₁ + j + 1) = sqPt r (s + (j + 1)) := by
        dsimp [f]
        change polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + (j + 1)) = _
        exact polyFn_arc hRpEnd hj
      rw [h0, h1] at hpseg
      have hu := sqPt_mem hr (s + j)
      have hv := sqPt_mem hr (s + (j + 1))
      have hadjArc : squareLattice.Adj (sqPt r (s + j)) (sqPt r (s + (j + 1))) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using sqPt_adj hr (s + j)
      have hbound := norm_ge_of_boundary_edge hr hu.1 hu.2 hv.1 hv.2 hadjArc hpseg
      have : ρ < ‖p‖ := lt_of_lt_of_le hrho hbound
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, n = L₁ + L₂ + j := ⟨n - (L₁ + L₂), by omega⟩
      have hj : j < L₃ := by omega
      let i : ℕ := d + (L₃ - (j + 1))
      have hi : d ≤ i := by dsimp [i]; omega
      have hval₀ : d + (L₃ - j) = i + 1 := by dsimp [i]; omega
      have hval₁ : d + (L₃ - (j + 1)) = i := by dsimp [i]
      have h0 : f (L₁ + L₂ + j) = Rm (i + 1) := by
        dsimp [f]
        rw [polyFn_a hL₂pos hRmEnd (j := j) (by omega), hval₀]
      have h1 : f (L₁ + L₂ + j + 1) = Rm i := by
        dsimp [f]
        change polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + L₂ + (j + 1)) = _
        rw [polyFn_a hL₂pos hRmEnd (j := j + 1) (by omega), hval₁]
      rw [h0, h1] at hpseg
      have hpseg' : p ∈ segment ℝ (toPlane (Rm i)) (toPlane (Rm (i + 1))) := by
        simpa only [segment_symm] using hpseg
      simp only [wedgeCurve, Set.mem_iUnion]
      exact ⟨i, hafterFork i hi, Or.inl hpseg'⟩

end AhlbergHoffman.A2.PartC

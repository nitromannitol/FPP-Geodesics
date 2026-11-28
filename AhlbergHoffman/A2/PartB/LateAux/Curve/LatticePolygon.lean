/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.LinePolygon.BoxBounds

/-!
# Closing a finite window of a lattice line

The polygon construction needs simple lattice rays with a common initial
segment. It does not need their geodesicity or a metric configuration.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartC

/-- Close a prescribed window of a line of tree-like lattice rays to a simple
polygon. Inside the prescribed box, every polygon step is a line step. -/
theorem exists_isCycle_lineOfRays_of_treeLike
    {Rm Rp : ℕ → ℤ × ℤ} (hRmPlanar : Planar.IsRay squareLattice Rm)
    (hRpPlanar : Planar.IsRay squareLattice Rp) (hroot : Rm 0 = Rp 0)
    (hTree : TreeLike Rm Rp) (hne : Rm ≠ Rp) (M : ℕ)
    (r₀ : ℤ) :
    ∃ (u : ℤ × ℤ) (c : squareLattice.Walk u u), c.IsCycle ∧
      (∀ m : ℤ, -(M : ℤ) ≤ m → m < M →
        (lineOfRays Rm Rp m, lineOfRays Rm Rp (m + 1)) ∈ c.darts.map (·.toProd)) ∧
      ∀ d ∈ c.darts, InBox r₀ d.fst ∨ InBox r₀ d.snd →
        ∃ m : ℤ, d.toProd = (lineOfRays Rm Rp m, lineOfRays Rm Rp (m + 1)) := by
  classical
  let x := Rm 0
  have hRm0 : Rm 0 = x := rfl
  have hRp0 : Rp 0 = x := hroot.symm
  let d : ℕ := splitIndex Rm Rp
  have hd := splitIndex_spec hroot hne
  have hdFork : (∀ i ≤ d, Rm i = Rp i) ∧ Rm (d + 1) ≠ Rp (d + 1) := by
    simpa only [d] using hd
  let K : ℕ := d + M + 1
  let r : ℤ := max (r₀ + 1)
    (max (abs x.1 + (K : ℤ) + 1) (abs x.2 + (K : ℤ) + 1))
  have hr : 0 < r := by
    dsimp [r]
    have hK : 0 ≤ (K : ℤ) := Int.natCast_nonneg _
    have hx₁ : 0 ≤ abs x.1 := abs_nonneg _
    have hx₂ : 0 ≤ abs x.2 := abs_nonneg _
    omega
  have hr₀ : r₀ < r := by dsimp [r]; omega
  have hR1 : abs x.1 + (K : ℤ) < r := by dsimp [r]; omega
  have hR2 : abs x.2 + (K : ℤ) < r := by dsimp [r]; omega
  have hRmBox : ∀ i ≤ K, InBox r (Rm i) := by
    intro i hi
    exact LinePolygon.inBox_of_prefix_index hRm0 hRmPlanar.adj hR1 hR2 hi
  have hRpBox : ∀ i ≤ K, InBox r (Rp i) := by
    intro i hi
    exact LinePolygon.inBox_of_prefix_index hRp0 hRpPlanar.adj hR1 hR2 hi
  obtain ⟨ta, hRmInside, hRmClosed, hRmOutside⟩ :=
    exists_exit hRmPlanar r (hRmBox 0 (Nat.zero_le _))
  obtain ⟨tb, hRpInside, hRpClosed, hRpOutside⟩ :=
    exists_exit hRpPlanar r (hRpBox 0 (Nat.zero_le _))
  have hta : K < ta := by
    by_contra h
    exact hRmOutside (hRmBox ta (Nat.le_of_not_gt h))
  have htb : K < tb := by
    by_contra h
    exact hRpOutside (hRpBox tb (Nat.le_of_not_gt h))
  have hdta : d ≤ ta := by dsimp [K] at hta; omega
  have hdtb : d ≤ tb := by dsimp [K] at htb; omega
  let L₁ : ℕ := tb - d
  let L₃ : ℕ := ta - d
  have hL₁pos : 0 < L₁ := by dsimp [L₁]; omega
  have hL₃pos : 0 < L₃ := by dsimp [L₃]; omega
  have htb' : d + L₁ = tb := by dsimp [L₁]; omega
  have hta' : d + L₃ = ta := by dsimp [L₃]; omega
  have hL₁M : M + 1 < L₁ := by dsimp [K] at htb; omega
  have hL₃M : M + 1 < L₃ := by dsimp [K] at hta; omega
  obtain ⟨s, hs0, hsPeriod, hRpExit⟩ := exists_sqPt_eq hr 0 hRpClosed hRpOutside
  have hExitNe : Rm ta ≠ Rp tb := by
    intro he
    obtain ⟨_, hpre⟩ := hTree ta tb he
    exact hdFork.2 (hpre (d + 1) (by dsimp [K] at hta; omega))
  obtain ⟨ell, hell0, hellPeriod, hRmExit⟩ :=
    exists_sqPt_eq hr s hRmClosed hRmOutside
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
  have hpolyInj := polyFn_injOn (a := Rm) (b := Rp) hr hRpEnd hRmEnd hL₂pos
    hL₂period hbin hain hRpPlanar.injective hRmPlanar.injective hcross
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
    rw [polyFn_b (a := Rm) (b := Rp) (i := 0) (by omega)]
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
  have hlineStep : ∀ m : ℤ, -(M : ℤ) ≤ m → m < M →
      (lineOfRays Rm Rp m, lineOfRays Rm Rp (m + 1)) ∈ c.darts.map (·.toProd) := by
    intro m hmlo hmhi
    by_cases hm : 0 ≤ m
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have hnM : n < M := by omega
      rw [hdarts]
      apply List.mem_map.mpr
      refine ⟨n, List.mem_range.mpr ?_, ?_⟩
      · dsimp [N]
        omega
      · have h0 : f n = Rp (d + n) := by
          dsimp [f]
          rw [polyFn_b (by omega)]
        have h1 : f (n + 1) = Rp (d + (n + 1)) := by
          dsimp [f]
          rw [polyFn_b (by omega)]
        rw [h0, h1]
        apply Prod.ext
        · simpa [d] using (lineOfRays_natCast Rm Rp n).symm
        · rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by norm_num]
          simpa [d, Nat.add_assoc] using (lineOfRays_natCast Rm Rp (n + 1)).symm
    · have hmneg : m < 0 := lt_of_not_ge hm
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have hmval : m = -((n : ℕ) : ℤ) := by omega
      have hnpos : 1 ≤ n := by omega
      have hnM : n ≤ M := by omega
      let j : ℕ := L₃ - n
      have hjL₃ : j < L₃ := by dsimp [j]; omega
      have hval₀ : d + (L₃ - j) = d + n := by dsimp [j]; omega
      have hval₁ : d + (L₃ - (j + 1)) = d + (n - 1) := by dsimp [j]; omega
      have hline₀ : lineOfRays Rm Rp m = Rm (d + n) := by
        rw [hmval]
        exact lineOfRays_neg' hroot hne n
      have hline₁ : lineOfRays Rm Rp (m + 1) = Rm (d + (n - 1)) := by
        rw [show m + 1 = -((n - 1 : ℕ) : ℤ) by rw [hmval]; omega]
        exact lineOfRays_neg' hroot hne (n - 1)
      rw [hdarts]
      apply List.mem_map.mpr
      refine ⟨L₁ + L₂ + j, List.mem_range.mpr ?_, ?_⟩
      · dsimp [N]
        omega
      · have h0 : f (L₁ + L₂ + j) = Rm (d + n) := by
          dsimp [f]
          rw [polyFn_a hL₂pos hRmEnd (j := j) (by omega), hval₀]
        have h1 : f (L₁ + L₂ + j + 1) = Rm (d + (n - 1)) := by
          dsimp [f]
          change polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + L₂ + (j + 1)) = _
          rw [polyFn_a hL₂pos hRmEnd (j := j + 1) (by omega), hval₁]
        rw [h0, h1, ← hline₀, ← hline₁]
  refine ⟨f 0, c, hcycle, hlineStep, ?_⟩
  intro dart hdart hbox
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
  have hbox' : InBox r₀ (f n) ∨ InBox r₀ (f (n + 1)) := by
    simpa only [hfst, hsnd] using hbox
  by_cases hnRp : n < L₁
  · have h0 : f n = Rp (d + n) := by
      dsimp [f]
      exact polyFn_b hnRp.le
    have h1 : f (n + 1) = Rp (d + n + 1) := by
      dsimp [f]
      rw [polyFn_b (by omega)]
      congr 1
    refine ⟨(n : ℤ), ?_⟩
    change (dart.toProd.1, dart.toProd.2) = _
    rw [hfst, hsnd, h0, h1]
    apply Prod.ext
    · simpa [d] using (lineOfRays_natCast Rm Rp n).symm
    · rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by norm_num]
      simpa [d, Nat.add_assoc] using (lineOfRays_natCast Rm Rp (n + 1)).symm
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
      rcases hbox' with hleft | hright
      · have hleft' : InBox r (sqPt r (s + j)) :=
          LinePolygon.inBox_mono hr₀ (by simpa only [h0] using hleft)
        exact False.elim ((sqPt_mem hr (s + j)).2 hleft')
      · have hright' : InBox r (sqPt r (s + (j + 1))) :=
          LinePolygon.inBox_mono hr₀ (by simpa only [h1] using hright)
        exact False.elim ((sqPt_mem hr (s + (j + 1))).2 hright')
    · obtain ⟨j, rfl⟩ : ∃ j, n = L₁ + L₂ + j :=
        ⟨n - (L₁ + L₂), by omega⟩
      have hj : j < L₃ := by omega
      let q : ℕ := L₃ - j
      have hqpos : 1 ≤ q := by dsimp [q]; omega
      have hval₀ : d + (L₃ - j) = d + q := by dsimp [q]
      have hval₁ : d + (L₃ - (j + 1)) = d + (q - 1) := by dsimp [q]; omega
      have h0 : f (L₁ + L₂ + j) = Rm (d + q) := by
        dsimp [f]
        rw [polyFn_a hL₂pos hRmEnd (j := j) (by omega), hval₀]
      have h1 : f (L₁ + L₂ + j + 1) = Rm (d + (q - 1)) := by
        dsimp [f]
        change polyFn Rm Rp r s d L₁ L₂ L₃ (L₁ + L₂ + (j + 1)) = _
        rw [polyFn_a hL₂pos hRmEnd (j := j + 1) (by omega), hval₁]
      have hline₀ : lineOfRays Rm Rp (-((q : ℕ) : ℤ)) = Rm (d + q) :=
        lineOfRays_neg' hroot hne q
      have hline₁ : lineOfRays Rm Rp (-((q : ℕ) : ℤ) + 1) = Rm (d + (q - 1)) := by
        rw [show -((q : ℕ) : ℤ) + 1 = -((q - 1 : ℕ) : ℤ) by omega]
        exact lineOfRays_neg' hroot hne (q - 1)
      refine ⟨-((q : ℕ) : ℤ), ?_⟩
      change (dart.toProd.1, dart.toProd.2) = _
      rw [hfst, hsnd, h0, h1, hline₀, hline₁]

end AhlbergHoffman.A2.PartB.Late

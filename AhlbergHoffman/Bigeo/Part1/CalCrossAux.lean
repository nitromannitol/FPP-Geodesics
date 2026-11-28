/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Planar.ChartCross
public import AhlbergHoffman.Bigeo.Part1.Planar.ChartOrder
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

/-!
# Calibrated crossing

The deterministic crossing argument in the proof of `le_r_of_arrivesLeft`. A finite geodesic followed by
an exact ray has uniformly bounded calibration defect. Tail invariance of first
arrivals and strip crossing compare the two Busemann functions.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open Filter SimpleGraph
open scoped Topology
open Planar

/-- Follow a finite walk and then the ray starting at its endpoint. -/
def calSplice {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) (n : ℕ) : ℤ × ℤ :=
  if n < P.length then P.getVert n else p (j + (n - P.length))

theorem calSplice_tail {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) (n : ℕ) : calSplice P (P.length + n) = p (j + n) := by
  simp only [calSplice, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem calSplice_prefix {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) {n : ℕ} (hn : n ≤ P.length) :
    calSplice P n = P.getVert n := by
  rcases hn.lt_or_eq with h | rfl
  · simp only [calSplice, h, ↓reduceIte]
  · simp only [calSplice, lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.add_zero,
      Walk.getVert_length]

theorem calSplice_zero {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) : calSplice P 0 = v := by
  rw [calSplice_prefix P (Nat.zero_le _), Walk.getVert_zero]

theorem calSplice_adj {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) (hp : ∀ n, grid.Adj (p n) (p (n + 1))) :
    ∀ n, grid.Adj (calSplice P n) (calSplice P (n + 1)) := by
  intro n
  by_cases hn : n < P.length
  · rw [calSplice_prefix P hn.le, calSplice_prefix P (by omega)]
    exact P.adj_getVert_succ hn
  · have h1 : ¬ n + 1 < P.length := by omega
    simp only [calSplice, hn, h1, ↓reduceIte]
    convert hp (j + (n - P.length)) using 1
    congr 1
    omega

theorem calSplice_tendsto {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) {α : Type*} {l : Filter α} (f : ℤ × ℤ → α)
    (hp : Tendsto (fun n => f (p n)) atTop l) :
    Tendsto (fun n => f (calSplice P n)) atTop l := by
  apply (tendsto_add_atTop_iff_nat P.length).1
  have ht := (tendsto_add_atTop_iff_nat j).2 hp
  convert ht using 1
  funext n
  rw [Nat.add_comm n P.length, calSplice_tail, Nat.add_comm j n]

/-- Uniform defect bound, including the finite prefix. -/
theorem calSplice_defect {ω : Config} {v : ℤ × ℤ} {p : ℕ → ℤ × ℤ} {j : ℕ}
    (P : grid.Walk v (p j)) (hP : IsGeodesic ω P) (hp : IsRay ω p)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω p B) (n : ℕ) :
    (passageTime ω v (calSplice P n) : ℝ) - B v (calSplice P n) ≤
      (passageTime ω v (p j) : ℝ) - B v (p j) := by
  by_cases hn : n < P.length
  · rw [calSplice_prefix P hn.le]
    have hc : walkCost ω (P.take n) + walkCost ω (P.drop n) = passageTime ω v (p j) := by
      rw [← Glue.walkCost_append, Walk.append_take_drop_eq]
      exact hP
    have h1 : (passageTime ω v (P.getVert n) : ℝ) ≤ walkCost ω (P.take n) :=
      NNReal.coe_le_coe.mpr (Glue.passageTime_le ω (P.take n))
    have h2 : (passageTime ω (P.getVert n) (p j) : ℝ) ≤ walkCost ω (P.drop n) :=
      NNReal.coe_le_coe.mpr (Glue.passageTime_le ω (P.drop n))
    have h3 := (le_abs_self (B (P.getVert n) (p j))).trans
      (R418.isBusemann_abs_le hB (P.getVert n) (p j))
    have h4 := R418.isBusemann_add hB v (P.getVert n) (p j)
    have hc' : (walkCost ω (P.take n) : ℝ) + walkCost ω (P.drop n) = passageTime ω v (p j) :=
      by exact_mod_cast hc
    linarith only [h1, h2, h3, h4, hc']
  · simp only [calSplice, hn, ↓reduceIte]
    have h1 : (passageTime ω v (p (j + (n - P.length))) : ℝ) ≤
        passageTime ω v (p j) + passageTime ω (p j) (p (j + (n - P.length))) := by
      exact_mod_cast Shape.passageTime_triangle ω v (p j) (p (j + (n - P.length)))
    have h2 := R418.isBusemann_add hB v (p j) (p (j + (n - P.length)))
    have h3 := R418.isBusemann_calibration hB hp (Nat.le_add_right j (n - P.length))
    linarith only [h1, h2, h3]

/-- Opposite orders at row zero and at distant first arrivals force a meeting. -/
theorem exists_eq_of_zero_order {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => (f n).1) atTop atTop)
    (hgu : Tendsto (fun n => (g n).1) atTop atTop)
    (hf0 : (f 0).1 = 0) (hg0 : (g 0).1 = 0)
    (hbot : ∀ m n, (f m).1 = 0 → (g n).1 = 0 → (f m).2 < (g n).2)
    (hord : EventuallyBelow g f) : ∃ m n, f m = g n := by
  obtain ⟨N, hN, hN0⟩ := (hord.and (eventually_ge_atTop (0 : ℤ))).exists
  obtain ⟨tf, htf, htfN, hflt⟩ := firstHit_spec hf hfu (hf0 ▸ hN0)
  obtain ⟨tg, htg, htgN, hglt⟩ := firstHit_spec hg hgu (hg0 ▸ hN0)
  rw [htf, htg] at hN
  obtain ⟨m, n, -, -, -, -, he⟩ := exists_eq_of_strip_up hf hg
    (Nat.zero_le tf) (Nat.zero_le tg) hf0 htfN hg0 htgN
    (fun n _ hn => hflt n hn) (fun n _ hn => hglt n hn)
    (fun m n _ _ _ _ hm hn => hbot m n hm hn) hN
  exact ⟨m, n, he⟩

/-- The comparison in arbitrary injective square-lattice coordinates. -/
theorem busemann_le_of_crossing_map (φ : grid →g squareLattice) (hinj : Function.Injective φ)
    {ω : Config} (hgeo : ∀ a b : ℤ × ℤ, ∃ π : grid.Walk a b, IsGeodesic ω π)
    {p q : ℕ → ℤ × ℤ} (hp : IsRay ω p) (hq : IsRay ω q)
    {Bp Bq : ℤ × ℤ → ℤ × ℤ → ℝ} (hBp : IsBusemann ω p Bp) (hBq : IsBusemann ω q Bq)
    (hpu : Tendsto (fun n => (φ (p n)).1) atTop atTop)
    (hqu : Tendsto (fun n => (φ (q n)).1) atTop atTop)
    (hord : EventuallyBelow (φ ∘ p) (φ ∘ q))
    {u v : ℤ × ℤ} (hu : (φ u).1 = 0) (hv : (φ v).1 = 0) {θ c : ℝ}
    (hθ : 0 < θ)
    (hsepv : ∀ w, (φ w).1 = 0 → (passageTime ω v w : ℝ) - Bp v w < θ → c < (φ w).2)
    (hsepu : ∀ w, (φ w).1 = 0 → (passageTime ω u w : ℝ) - Bq u w < θ → ((φ w).2 : ℝ) < c) :
    Bp u v ≤ Bq u v := by
  have hδ := (calibration_defect ω p hp Bp hBp v).2
  have hδ' := (calibration_defect ω q hq Bq hBq u).2
  have hlim := ((tendsto_const_nhds (x := Bq u v) (f := atTop)).add hδ).add hδ'
  have hlim' : Tendsto (fun j => Bq u v +
      ((passageTime ω v (p j) : ℝ) - Bp v (p j)) +
      ((passageTime ω u (q j) : ℝ) - Bq u (q j))) atTop (𝓝 (Bq u v)) := by
    simpa only [add_zero] using hlim
  apply ge_of_tendsto hlim'
  filter_upwards [hδ.eventually (gt_mem_nhds hθ), hδ'.eventually (gt_mem_nhds hθ)] with j hj hj'
  obtain ⟨P, hP⟩ := hgeo v (p j)
  obtain ⟨Q, hQ⟩ := hgeo u (q j)
  let g := calSplice P
  let f := calSplice Q
  have hga := calSplice_adj P hp.choose
  have hfa := calSplice_adj Q hq.choose
  have hgu := calSplice_tendsto P (fun w => (φ w).1) hpu
  have hfu := calSplice_tendsto Q (fun w => (φ w).1) hqu
  have hgp : ∀ᶠ N in atTop, firstHit (φ ∘ p) N = firstHit (φ ∘ g) N :=
    firstHit_eventually_eq_of_tail (fun n => φ.map_rel (hp.choose n)) hpu
      ⟨j, P.length, fun n => by simp only [Function.comp_apply, g, calSplice_tail]⟩
  have hfq : ∀ᶠ N in atTop, firstHit (φ ∘ q) N = firstHit (φ ∘ f) N :=
    firstHit_eventually_eq_of_tail (fun n => φ.map_rel (hq.choose n)) hqu
      ⟨j, Q.length, fun n => by simp only [Function.comp_apply, f, calSplice_tail]⟩
  have hgf : EventuallyBelow (φ ∘ g) (φ ∘ f) := by
    filter_upwards [hord, hgp, hfq] with N hN hpg hqf
    rwa [← hpg, ← hqf]
  obtain ⟨m, n, hmn⟩ := exists_eq_of_zero_order
    (fun n => φ.map_rel (hfa n)) (fun n => φ.map_rel (hga n)) hfu hgu
    (by simpa only [Function.comp_apply, f, calSplice_zero] using hu)
    (by simpa only [Function.comp_apply, g, calSplice_zero] using hv)
    (fun m n hm hn => by
      have h1 := hsepu (f m) hm ((calSplice_defect Q hQ hq hBq m).trans_lt hj')
      have h2 := hsepv (g n) hn ((calSplice_defect P hP hp hBp n).trans_lt hj)
      exact_mod_cast h1.trans h2) hgf
  have he : f m = g n := hinj hmn
  have hdq := calSplice_defect Q hQ hq hBq m
  have hdp := calSplice_defect P hP hp hBp n
  change (passageTime ω u (f m) : ℝ) - Bq u (f m) ≤ _ at hdq
  change (passageTime ω v (g n) : ℝ) - Bp v (g n) ≤ _ at hdp
  rw [← he] at hdp
  have h1 := (le_abs_self (Bp u (f m))).trans (R418.isBusemann_abs_le hBp u (f m))
  have h2 := (le_abs_self (Bq v (f m))).trans (R418.isBusemann_abs_le hBq v (f m))
  have h3 := R418.isBusemann_add hBp u v (f m)
  have h4 := R418.isBusemann_add hBq u v (f m)
  linarith only [hdp, hdq, h1, h2, h3, h4]

theorem eventuallyBelow_of_arrLeftGen {φ : ℤ × ℤ → ℤ × ℤ} {p q : ℕ → ℤ × ℤ}
    (h : ∀ᶠ N in atTop, ArrLeftGen φ p q N) : EventuallyBelow (φ ∘ p) (φ ∘ q) := by
  filter_upwards [h] with N hN
  obtain ⟨i, j, hi, hj, hij⟩ := hN
  rw [firstHit_eq_of_isFirstArrival hi, firstHit_eq_of_isFirstArrival hj]
  exact hij

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Calibrated crossing (proof of `le_r_of_arrivesLeft`), upward. -/
theorem busemann_le_of_crossing_up {ω : Config}
    (hgeo : ∀ a b : ℤ × ℤ, ∃ π : grid.Walk a b, IsGeodesic ω π)
    {x y : ℤ × ℤ} {p q : ℕ → ℤ × ℤ} (hp : p ∈ rays ω x) (hq : q ∈ rays ω y)
    {Bp Bq : ℤ × ℤ → ℤ × ℤ → ℝ} (hBp : IsBusemann ω p Bp) (hBq : IsBusemann ω q Bq)
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atTop) (hqu : Tendsto (fun n => J.x2 (q n)) atTop atTop)
    (hord : ∀ᶠ N in atTop, J.ArrivesLeft p q N)
    {u v : ℤ × ℤ} (hu : J.x2 u = 0) (hv : J.x2 v = 0) {θ c : ℝ} (hθ : 0 < θ)
    (hsepv : ∀ w, J.x2 w = 0 → (passageTime ω v w : ℝ) - Bp v w < θ → c < J.x1 w)
    (hsepu : ∀ w, J.x2 w = 0 → (passageTime ω u w : ℝ) - Bq u w < θ → (J.x1 w : ℝ) < c) :
    Bp u v ≤ Bq u v := by
  exact busemann_le_of_crossing_map (chartSwap J) (chartSwap_injective J)
    hgeo hp.2 hq.2 hBp hBq hpu hqu (eventuallyBelow_of_arrLeftGen hord)
    hu hv hθ hsepv hsepu

/-- The same, downward (lower rays, low rows). -/
theorem busemann_le_of_crossing_down {ω : Config}
    (hgeo : ∀ a b : ℤ × ℤ, ∃ π : grid.Walk a b, IsGeodesic ω π)
    {x y : ℤ × ℤ} {p q : ℕ → ℤ × ℤ} (hp : p ∈ rays ω x) (hq : q ∈ rays ω y)
    {Bp Bq : ℤ × ℤ → ℤ × ℤ → ℝ} (hBp : IsBusemann ω p Bp) (hBq : IsBusemann ω q Bq)
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atBot) (hqu : Tendsto (fun n => J.x2 (q n)) atTop atBot)
    (hord : ∀ᶠ N in atBot, J.ArrivesLeft p q N)
    {u v : ℤ × ℤ} (hu : J.x2 u = 0) (hv : J.x2 v = 0) {θ c : ℝ} (hθ : 0 < θ)
    (hsepv : ∀ w, J.x2 w = 0 → (passageTime ω v w : ℝ) - Bp v w < θ → c < J.x1 w)
    (hsepu : ∀ w, J.x2 w = 0 → (passageTime ω u w : ℝ) - Bq u w < θ → (J.x1 w : ℝ) < c) :
    Bp u v ≤ Bq u v := by
  have hord' : ∀ᶠ M in atTop, ArrLeftGen (chartTurn J) p q M := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hord] with M hM
    obtain ⟨i, j, hi, hj, hij⟩ := hM
    refine ⟨i, j, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hij⟩
    · change -J.x2 (p i) = M
      have he : J.x2 (p i) = -M := hi.1
      omega
    · intro k hk he
      apply hi.2 k hk
      change J.x2 (p k) = -M
      change -J.x2 (p k) = M at he
      omega
    · change -J.x2 (q j) = M
      have he : J.x2 (q j) = -M := hj.1
      omega
    · intro k hk he
      apply hj.2 k hk
      change J.x2 (q k) = -M
      change -J.x2 (q k) = M at he
      omega
  apply busemann_le_of_crossing_map (chartTurn J) (chartTurn_injective J)
    hgeo hp.2 hq.2 hBp hBq (tendsto_neg_atBot_atTop.comp hpu)
    (tendsto_neg_atBot_atTop.comp hqu) (eventuallyBelow_of_arrLeftGen hord')
    (by change -J.x2 u = 0; rw [hu, neg_zero])
    (by change -J.x2 v = 0; rw [hv, neg_zero]) hθ
  · intro w hw
    exact hsepv w (neg_eq_zero.mp hw)
  · intro w hw
    exact hsepu w (neg_eq_zero.mp hw)

end AhlbergHoffman.Bigeo.Part1

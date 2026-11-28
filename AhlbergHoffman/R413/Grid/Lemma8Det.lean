/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Entrance

/-!
# The deficient-path lemma, deterministic part

`GP.lemma8_det`: on the grid event with small holes, a path in `{|x| ≤ A L, |r| ≤ R s}` with
`H_a < -εs` is trimmed to its first and last usable vertices `p, q`, entered from the coarse
column `X₁ = X_p^-` and left to `X₂ = X_q^+`; the resulting path, translated by
`(X₁, ⌊b X₁⌋)`, is a crossing of the fast-crossing event with span `X₂ - X₁ ≥ l_J`, parameters
`A', R'` and tolerance `ε/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

namespace GP

variable {G : GP}

/-- Trimming the path of the deficient-path event. -/
theorem trim_path {XB RB A R : ℝ} {ω : Config}
    (hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y)
    (hb : |G.b| ≤ 1) (hXB : A * 2 ^ G.m ≤ XB) (hRB : R * 2 ^ G.k ≤ RB) {a ε : ℝ}
    (hlip : (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 < ε * 2 ^ G.k)
    {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l)
    (hreg : ∀ k ≤ l, |((z k).1 : ℝ)| ≤ A * 2 ^ G.m ∧ |rc G.b (z k)| ≤ R * 2 ^ G.k)
    (hcost : segCost ω z 0 l < linZ G.m₀ a G.b (z l) - linZ G.m₀ a G.b (z 0) - ε * 2 ^ G.k) :
    ∃ i i', ∃ hii : i ≤ i', ∃ hil : i' ≤ l, z i ∈ usableSet (badSet G.M ω) ∧
      z i' ∈ usableSet (badSet G.M ω) ∧
        (walkCost ω (subWalk z hz i i' hii hil) : ℝ) < linZ G.m₀ a G.b (z i') -
          linZ G.m₀ a G.b (z i) + (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 - ε * 2 ^ G.k := by
  have hsmz : ∀ k ≤ l, SmallAt (badSet G.M ω) G.h₀ (z k) := fun k hk =>
    hsm _ ((hreg k hk).1.trans hXB) ((hreg k hk).2.trans hRB)
  have hC : ∃ k ≤ l, z k ∈ usableSet (badSet G.M ω) := by
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2⟩ := near_of_forall_notMem hz (hsmz 0 (Nat.zero_le _)) hne l le_rfl
    have hl := abs_linZ_sub_le G.m₀ a G.b hb (z 0) (z l) (c := ((2 * G.h₀ : ℕ) : ℝ))
      (FP.abs_cast_le_of_abs_le (by exact_mod_cast n1))
      (FP.abs_cast_le_of_abs_le (by exact_mod_cast n2))
    have h0 := segCost_nonneg ω z 0 l
    rw [abs_le] at hl
    push_cast at hl
    have : (|G.m₀| + 2 * |a|) * (2 * (G.h₀ : ℝ)) ≤ (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 := by
      have : (0 : ℝ) ≤ |G.m₀| + 2 * |a| := by positivity
      nlinarith
    linarith
  obtain ⟨i, i', hii, hil, hiC, hi'C, hi1, hi2, hi'1, hi'2⟩ := exists_trim hz
    (hsmz 0 (Nat.zero_le _)) (hsmz l le_rfl) hC
  refine ⟨i, i', hii, hil, hiC, hi'C, ?_⟩
  rw [walkCost_subWalk]
  have hmono : segCost ω z i i' ≤ segCost ω z 0 l := segCost_mono (Nat.zero_le _) hil
  have l1 := abs_linZ_sub_le G.m₀ a G.b hb (z 0) (z i) (c := ((2 * G.h₀ + 1 : ℕ) : ℝ))
    (FP.abs_cast_le_of_abs_le (by exact_mod_cast hi1))
    (FP.abs_cast_le_of_abs_le (by exact_mod_cast hi2))
  have l2 := abs_linZ_sub_le G.m₀ a G.b hb (z i') (z l) (c := ((2 * G.h₀ + 1 : ℕ) : ℝ))
    (FP.abs_cast_le_of_abs_le (by rw [abs_sub_comm]; exact_mod_cast hi'1))
    (FP.abs_cast_le_of_abs_le (by rw [abs_sub_comm]; exact_mod_cast hi'2))
  push_cast at l1 l2
  rw [abs_le] at l1 l2
  linarith [l1.1, l1.2, l2.1, l2.2]

theorem rc_shift (b : ℝ) (x : ℤ × ℤ) (X : ℤ) :
    rc b (x - (X, ⌊b * X⌋)) = rc b x - ((⌊b * X⌋ : ℝ) - b * X) := by
  simp only [rc, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem order_arith {m₀ a xp xq rp rq R s c lam ε : ℝ} (hc : 0 ≤ c)
    (h : c < m₀ * (xq - xp) + a * (rq - rp) + lam - ε * s) (hlam : lam ≤ ε * s)
    (hrp : |rp| ≤ R * s) (hrq : |rq| ≤ R * s) : -(2 * |a| * (R * s)) ≤ m₀ * (xq - xp) := by
  have hra : |a * (rq - rp)| ≤ 2 * |a| * (R * s) := by
    rw [abs_mul]
    have : |rq - rp| ≤ 2 * (R * s) := by
      rw [abs_le] at hrp hrq ⊢; constructor <;> linarith
    nlinarith [abs_nonneg a]
  rw [abs_le] at hra
  linarith

theorem cost_arith {m₀ a c₁ c₂ c₃ x₁ x₂ xp xq r₁ r₂ rp rq E lam η ε s : ℝ}
    (h1 : c₁ ≤ m₀ * (xp - x₁) + E) (h2 : c₂ < m₀ * (xq - xp) + a * (rq - rp) + lam - ε * s)
    (h3 : c₃ ≤ m₀ * (x₂ - xq) + E) (hr1 : |r₁ - rp| ≤ η) (hr2 : |r₂ - rq| ≤ η)
    (hN : lam + |a| * (2 * η) + 2 * E ≤ ε * s / 2) :
    c₁ + c₂ + c₃ < m₀ * (x₂ - x₁) + a * (r₂ - r₁) - ε / 2 * s := by
  have t1 : |a * (r₁ - rp)| ≤ |a| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg a)
  have t2 : |a * (r₂ - rq)| ≤ |a| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg a)
  rw [abs_le] at t1 t2
  have e : a * (r₂ - r₁) = a * (rq - rp) + a * (r₂ - rq) - a * (r₁ - rp) := by ring
  rw [e]
  linarith

/-- Translating a walk with a cost bound and a region bound gives the event (4.4). -/
theorem fastEvent_of_walk {ω : Config} {y₁ y₂ : ℤ × ℤ} (Q : grid.Walk y₁ y₂) {m₀ a b A' R' ε' : ℝ}
    {s : ℕ} (hX : y₁.1 ≤ y₂.1)
    (hc : (walkCost ω Q : ℝ) < linZ m₀ a b y₂ - linZ m₀ a b y₁ - ε' * s)
    (hreg : ∀ x ∈ Q.support, -(A' * (((y₂.1 - y₁.1).toNat : ℕ) : ℝ)) ≤
      (((x - (y₁.1, ⌊b * y₁.1⌋)).1 : ℤ) : ℝ) ∧
      (((x - (y₁.1, ⌊b * y₁.1⌋)).1 : ℤ) : ℝ) ≤ (1 + A') * (((y₂.1 - y₁.1).toNat : ℕ) : ℝ) ∧
        |rc b (x - (y₁.1, ⌊b * y₁.1⌋))| ≤ R' * s) :
    ω ∘ edgeShift (y₁.1, ⌊b * y₁.1⌋) ∈ fastEvent m₀ a b A' R' ε' s (y₂.1 - y₁.1).toNat := by
  set τ : ℤ × ℤ := (y₁.1, ⌊b * y₁.1⌋)
  obtain ⟨hQp, hQ0, hQl, hQmem, hQcost⟩ := walk_toSeq ω Q
  refine ⟨fun k => Q.getVert k - τ, Q.length, fun k hk => (grid_adj_sub_iff τ).2 (hQp k hk),
    ?_, ?_, fun k _ => hreg _ (hQmem k), ?_⟩
  · simp only [hQ0, τ, Prod.fst_sub, sub_self]
  · simp only [hQl, τ, Prod.fst_sub]
    rw [Int.toNat_of_nonneg (by omega)]
  · have hc' := segCost_comp_edgeShift ω τ Q.getVert (i := 0) (l := Q.length)
      (fun k hk => by simpa using hQp k hk)
    simp only [zero_add] at hc'
    rw [hc', hQcost, linZ_sub_sub, hQ0, hQl]
    exact hc

/-- **The deficient-path lemma, deterministic part.** -/
theorem lemma8_det {J : ℕ} {A R XB RB : ℝ} (H : G.EHyp J A R XB RB) {ω : Config}
    (hgrid : G.gridGood J A R ω)
    (hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y)
    (hm₀ : 0 < G.m₀) {a ε A' R' : ℝ}
    (hN1 : (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 + |a| * (2 * (2 * G.h₀ + 1)) +
      2 * MChain.Etot G.ex J ((G.m + 2) / 4) ≤ ε * 2 ^ G.k / 2)
    (hε : 0 < ε) (hN3 : 2 * |a| * (R * 2 ^ G.k) ≤ G.m₀ * G.l J)
    (hΛ : 10 * (G.V J : ℝ) ≤ G.l J) (hA' : (2 * A + 4) * 2 ^ G.m ≤ A' * G.l J) (hA'0 : 0 ≤ A')
    (hR' : R * 2 ^ G.k + 23 * G.V J + 1 ≤ R' * 2 ^ G.k)
    {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l)
    (hreg : ∀ k ≤ l, |((z k).1 : ℝ)| ≤ A * 2 ^ G.m ∧ |rc G.b (z k)| ≤ R * 2 ^ G.k)
    (hcost : segCost ω z 0 l < linZ G.m₀ a G.b (z l) - linZ G.m₀ a G.b (z 0) - ε * 2 ^ G.k) :
    ∃ X₁ X₂ : ℤ, (G.l J : ℤ) ∣ X₁ ∧ (G.l J : ℤ) ∣ X₂ ∧ |(X₁ : ℝ)| ≤ (A + 1) * 2 ^ G.m ∧
      |(X₂ : ℝ)| ≤ (A + 1) * 2 ^ G.m ∧ X₁ + G.l J ≤ X₂ ∧
        ω ∘ edgeShift (X₁, ⌊G.b * X₁⌋) ∈
          fastEvent G.m₀ a G.b A' R' (ε / 2) (2 ^ G.k) (X₂ - X₁).toNat := by
  have hb := H.hb
  have hEt : 0 ≤ MChain.Etot G.ex J ((G.m + 2) / 4) :=
    MChain.Etot_nonneg (ex_nonneg H.hK) _ _
  have hs0 : (0 : ℝ) < 2 ^ G.k := by positivity
  have hXB0 : A * 2 ^ G.m ≤ XB := by
    have := H.hXB
    have hA1 : A ≤ ⌈A⌉₊ := Nat.le_ceil A
    have : (0 : ℝ) ≤ 2 * G.l J + 10 * G.V J := by positivity
    have h2m : (0 : ℝ) ≤ 2 ^ G.m := by positivity
    nlinarith
  have hRB0 : R * 2 ^ G.k ≤ RB := by
    have := H.hRB
    have : (0 : ℝ) ≤ 23 * G.V J := by positivity
    nlinarith
  have hlam : (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 ≤ ε * 2 ^ G.k := by
    have : (0 : ℝ) ≤ |a| * (2 * (2 * G.h₀ + 1)) := by positivity
    nlinarith
  have hεs : 0 < ε * 2 ^ G.k := by positivity
  have hlam' : (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 < ε * 2 ^ G.k := by
    have : (0 : ℝ) ≤ |a| * (2 * (2 * G.h₀ + 1)) := by positivity
    linarith
  obtain ⟨i, i', hii, hil, hiC, hi'C, hP'⟩ := trim_path hsm hb hXB0 hRB0 (a := a) (ε := ε)
    hlam' hz hreg hcost
  obtain ⟨hpx, hpr⟩ := hreg i (by omega)
  obtain ⟨hqx, hqr⟩ := hreg i' hil
  obtain ⟨y₁, hd₁, hy₁a, hy₁b, hy₁r, w₁, hw₁c, hw₁s⟩ := exists_entrance H hgrid hsm hiC hpx hpr
  obtain ⟨y₂, hd₂, hy₂a, hy₂b, hy₂r, w₂, hw₂c, hw₂s⟩ := exists_exit' H hgrid hsm hi'C hqx hqr
  have hlJL := H.hlJ
  have hlJ0 : (0 : ℝ) ≤ G.l J := by positivity
  have e2 : linZ G.m₀ a G.b (z i') - linZ G.m₀ a G.b (z i) =
      G.m₀ * (((z i').1 : ℝ) - (z i).1) + a * (rc G.b (z i') - rc G.b (z i)) := by
    simp only [linZ, rc]; ring
  rw [e2] at hP'
  -- the longitudinal order
  have hord := order_arith (NNReal.coe_nonneg _) hP' hlam hpr hqr
  have hqp : -(G.l J : ℝ) ≤ ((z i').1 : ℝ) - (z i).1 := by
    have : G.m₀ * (-(G.l J : ℝ)) ≤ G.m₀ * (((z i').1 : ℝ) - (z i).1) := by linarith
    exact le_of_mul_le_mul_left this hm₀
  have hX12 : (y₁.1 : ℝ) + G.l J ≤ y₂.1 := by linarith
  have hX12' : y₁.1 + G.l J ≤ y₂.1 := by exact_mod_cast hX12
  have hn' : (((y₂.1 - y₁.1).toNat : ℕ) : ℝ) = (y₂.1 : ℝ) - y₁.1 := by
    have : ((y₂.1 - y₁.1).toNat : ℤ) = y₂.1 - y₁.1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hc1 : ((((z i).1 - y₁.1 : ℤ)) : ℝ) = ((z i).1 : ℝ) - y₁.1 := by push_cast; ring
  have hc2 : (((y₂.1 - (z i').1 : ℤ)) : ℝ) = (y₂.1 : ℝ) - (z i').1 := by push_cast; ring
  rw [hc1] at hw₁c
  rw [hc2] at hw₂c
  refine ⟨y₁.1, y₂.1, hd₁, hd₂, ?_, ?_, hX12', ?_⟩
  · have hL0 : (0 : ℝ) ≤ 2 ^ G.m := by positivity
    have hpx' := hpx
    rw [abs_le] at hpx' ⊢; constructor <;> linarith
  · have hL0 : (0 : ℝ) ≤ 2 ^ G.m := by positivity
    have hqx' := hqx
    rw [abs_le] at hqx' ⊢; constructor <;> linarith
  refine fastEvent_of_walk ((w₁.append (subWalk z hz i i' hii hil)).append w₂) (by omega) ?_ ?_
  · rw [AhlbergHoffman.Glue.walkCost_append, AhlbergHoffman.Glue.walkCost_append,
      NNReal.coe_add, NNReal.coe_add]
    have e1 : linZ G.m₀ a G.b y₂ - linZ G.m₀ a G.b y₁ =
        G.m₀ * ((y₂.1 : ℝ) - y₁.1) + a * (rc G.b y₂ - rc G.b y₁) := by simp only [linZ, rc]; ring
    rw [e1]
    push_cast
    exact cost_arith hw₁c hP' hw₂c hy₁r hy₂r hN1
  · intro x hx
    rw [hn']
    have hxτ : (((x - (y₁.1, ⌊G.b * y₁.1⌋)).1 : ℤ) : ℝ) = (x.1 : ℝ) - y₁.1 := by
      simp only [Prod.fst_sub]; push_cast; ring
    rw [hxτ, rc_shift]
    push_cast
    have hrτ : |((⌊G.b * y₁.1⌋ : ℤ) : ℝ) - G.b * y₁.1| ≤ 1 := by
      have h1 := Int.floor_le (G.b * (y₁.1 : ℝ))
      have h2 := Int.lt_floor_add_one (G.b * (y₁.1 : ℝ))
      rw [abs_le]; constructor <;> linarith
    have hlong : (y₁.1 : ℝ) - (2 * A * 2 ^ G.m + 4 * G.l J) ≤ x.1 ∧
        (x.1 : ℝ) ≤ y₂.1 + 2 * A * 2 ^ G.m + 4 * G.l J ∧
          |rc G.b x| ≤ R * 2 ^ G.k + 23 * G.V J := by
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx
      have hpx' := hpx; have hqx' := hqx
      rw [abs_le] at hpx' hqx'
      rcases hx with (hx | hx) | hx
      · obtain ⟨a1, a2, a3⟩ := hw₁s x hx
        refine ⟨by linarith, by linarith, ?_⟩
        have := abs_sub_abs_le_abs_sub (rc G.b x) (rc G.b (z i))
        linarith
      · obtain ⟨i₀, hi₀1, hi₀2, rfl⟩ := mem_support_subWalk hx
        obtain ⟨a1, a2⟩ := hreg i₀ (by omega)
        rw [abs_le] at a1
        refine ⟨by linarith, by linarith, by linarith [show (0:ℝ) ≤ 23 * G.V J by positivity]⟩
      · obtain ⟨a1, a2, a3⟩ := hw₂s x hx
        refine ⟨by linarith, by linarith, ?_⟩
        have := abs_sub_abs_le_abs_sub (rc G.b x) (rc G.b (z i'))
        linarith
    obtain ⟨g1, g2, g3⟩ := hlong
    have hAl : 2 * A * 2 ^ G.m + 4 * G.l J ≤ A' * ((y₂.1 : ℝ) - y₁.1) := by
      have : A' * G.l J ≤ A' * ((y₂.1 : ℝ) - y₁.1) := mul_le_mul_of_nonneg_left (by linarith) hA'0
      have hL0 : (0 : ℝ) ≤ 2 ^ G.m := by positivity
      linarith
    refine ⟨by linarith, by linarith, ?_⟩
    have := abs_sub (rc G.b x) (((⌊G.b * y₁.1⌋ : ℤ) : ℝ) - G.b * y₁.1)
    linarith

end GP

end AhlbergHoffman.R413

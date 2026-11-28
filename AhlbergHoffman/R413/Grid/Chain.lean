/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Lemma7

/-!
# Multiscale chains

An abstract form of the greedy decomposition. Suppose that at every level `J ≤ j ≤ jm`
consecutive vertices `zc ξ`, `zc (ξ + l_j)` of a choice function on columns are joined, for every
aligned column `ξ`, at cost `m₀ l_j + e_j` inside a fixed band. If `l_{jm} = 1` and the
meshes divide each other with ratios at most `16`, then any `zc a`, `zc b` with `b - a < 16 l_j`
and `a` or `b` aligned at level `j` are joined at cost `m₀ (b - a) + Σ_{i = j}^{jm} 15 e_i`
(`exists_chain`): use at most `15` intervals of mesh `l_j` from the aligned end, then recurse on
the remainder at level `j + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

namespace MChain

variable {ω : Config} {b m₀ r₀ Λ ρ : ℝ} {l : ℕ → ℕ} {e : ℕ → ℝ} {J jm : ℕ} {ξmin ξmax : ℤ}

/-- The hypotheses of the multiscale chain. -/
structure Hyp (ω : Config) (b m₀ r₀ Λ ρ : ℝ) (zc : ℤ → ℤ × ℤ) (l : ℕ → ℕ) (e : ℕ → ℝ)
    (J jm : ℕ) (ξmin ξmax : ℤ) : Prop where
  hm : 0 ≤ m₀
  he : ∀ j, 0 ≤ e j
  hΛ : 0 ≤ Λ
  zc_fst : ∀ ξ, ξmin ≤ ξ → ξ ≤ ξmax → (zc ξ).1 = ξ
  zc_rc : ∀ ξ, ξmin ≤ ξ → ξ ≤ ξmax → |rc b (zc ξ) - r₀| ≤ ρ
  l_pos : ∀ j, 0 < l j
  l_jm : l jm = 1
  l_dvd : ∀ j, j < jm → (l (j + 1) : ℤ) ∣ l j
  l_le : ∀ j, j < jm → l j ≤ 16 * l (j + 1)
  cell : ∀ j, J ≤ j → j ≤ jm → ∀ ξ : ℤ, (l j : ℤ) ∣ ξ → ξmin ≤ ξ → ξ + l j ≤ ξmax →
    ∃ w : grid.Walk (zc ξ) (zc (ξ + l j)), (walkCost ω w : ℝ) ≤ m₀ * l j + e j ∧
      ∀ x ∈ w.support, (ξ : ℝ) - Λ ≤ x.1 ∧ (x.1 : ℝ) ≤ ξ + l j + Λ ∧ |rc b x - r₀| ≤ ρ

variable {zc : ℤ → ℤ × ℤ}

/-- The confinement of a chain from column `a` to column `b`. -/
def Conf (b r₀ Λ ρ : ℝ) (a c : ℤ) (x : ℤ × ℤ) : Prop :=
  (a : ℝ) - Λ ≤ x.1 ∧ (x.1 : ℝ) ≤ c + Λ ∧ |rc b x - r₀| ≤ ρ

theorem nil_walk (H : Hyp ω b m₀ r₀ Λ ρ zc l e J jm ξmin ξmax) {a : ℤ} (ha1 : ξmin ≤ a)
    (ha2 : a ≤ ξmax) {E : ℝ} (hE : 0 ≤ E) :
    ∃ w : grid.Walk (zc a) (zc a), (walkCost ω w : ℝ) ≤ m₀ * ((a - a : ℤ) : ℝ) + E ∧
      ∀ x ∈ w.support, Conf b r₀ Λ ρ a a x := by
  refine ⟨Walk.nil, by simp [walkCost, hE], fun x hx => ?_⟩
  rw [Walk.support_nil, List.mem_singleton] at hx
  subst hx
  have h1 := H.zc_fst a ha1 ha2
  have h2 := H.zc_rc a ha1 ha2
  have hΛ := H.hΛ
  refine ⟨?_, ?_, h2⟩ <;> rw [h1] <;> linarith

/-- **One level**: `q` consecutive intervals of mesh `l_j` from an aligned column. -/
theorem chain_level (H : Hyp ω b m₀ r₀ Λ ρ zc l e J jm ξmin ξmax) {j : ℕ} (hJ : J ≤ j)
    (hjm : j ≤ jm) : ∀ q : ℕ, ∀ ξ : ℤ, (l j : ℤ) ∣ ξ → ξmin ≤ ξ → ξ + q * l j ≤ ξmax →
      ∃ w : grid.Walk (zc ξ) (zc (ξ + q * l j)),
        (walkCost ω w : ℝ) ≤ m₀ * (q * l j : ℝ) + q * e j ∧
          ∀ x ∈ w.support, Conf b r₀ Λ ρ ξ (ξ + q * l j) x := by
  intro q
  induction q with
  | zero =>
    intro ξ _ hξ1 hξ2
    have h0 : ξ + ((0 : ℕ) : ℤ) * l j = ξ := by simp
    rw [h0] at hξ2 ⊢
    obtain ⟨w, hw1, hw2⟩ := nil_walk H hξ1 hξ2 le_rfl
    refine ⟨w, by simpa using hw1, hw2⟩
  | succ q ih =>
    intro ξ hdvd hξ1 hξ2
    have hl0 : (0 : ℤ) ≤ l j := by positivity
    have hq0 : (0 : ℤ) ≤ q * l j := by positivity
    obtain ⟨w₁, hw₁c, hw₁s⟩ := ih ξ hdvd hξ1 (by push_cast at hξ2; nlinarith)
    have hdvd' : (l j : ℤ) ∣ ξ + q * l j := dvd_add hdvd (dvd_mul_left _ _)
    obtain ⟨w₂, hw₂c, hw₂s⟩ := H.cell j hJ hjm (ξ + q * l j) hdvd' (by linarith)
      (by push_cast at hξ2; linarith)
    have hce : ξ + q * l j + l j = ξ + ((q + 1 : ℕ) : ℤ) * l j := by push_cast; ring
    refine ⟨(w₁.append w₂).copy rfl (by rw [hce]), ?_, fun x hx => ?_⟩
    · rw [AhlbergHoffman.Glue.walkCost_copy, AhlbergHoffman.Glue.walkCost_append, NNReal.coe_add]
      push_cast
      linarith
    · rw [Walk.support_copy, Walk.mem_support_append_iff] at hx
      have hl0' : (0 : ℝ) ≤ l j := by positivity
      rcases hx with hx | hx
      · obtain ⟨a1, a2, a3⟩ := hw₁s x hx
        refine ⟨a1, ?_, a3⟩
        push_cast at a2 ⊢
        linarith
      · obtain ⟨a1, a2, a3⟩ := hw₂s x hx
        have hq0' : (0 : ℝ) ≤ q * l j := by positivity
        refine ⟨?_, ?_, a3⟩
        · push_cast at a1 ⊢; linarith
        · push_cast at a2 ⊢; linarith

/-- The total excess from level `j` to `jm`. -/
noncomputable def Etot (e : ℕ → ℝ) (j jm : ℕ) : ℝ := ∑ i ∈ Finset.Icc j jm, 15 * e i

theorem Etot_succ (e : ℕ → ℝ) {j jm : ℕ} (h : j < jm) :
    Etot e j jm = 15 * e j + Etot e (j + 1) jm := by
  unfold Etot
  rw [Finset.Icc_add_one_left_eq_Ioc, ← Finset.sum_Ioc_add_eq_sum_Icc (by omega : j ≤ jm),
    add_comm]

theorem Etot_nonneg (he : ∀ j, 0 ≤ e j) (j jm : ℕ) : 0 ≤ Etot e j jm :=
  Finset.sum_nonneg fun i _ => by have := he i; positivity

theorem Etot_ge (he : ∀ j, 0 ≤ e j) {j jm : ℕ} (h : j ≤ jm) : 15 * e j ≤ Etot e j jm := by
  unfold Etot
  exact Finset.single_le_sum (f := fun i => 15 * e i) (fun i _ => by have := he i; positivity)
    (Finset.mem_Icc.2 ⟨le_rfl, h⟩)

/-- **The multiscale chain** (greedy decomposition). -/
theorem exists_chain (H : Hyp ω b m₀ r₀ Λ ρ zc l e J jm ξmin ξmax) :
    ∀ n : ℕ, ∀ j, j + n = jm → J ≤ j → ∀ a c : ℤ, ξmin ≤ a → c ≤ ξmax → a ≤ c →
      c - a < 16 * l j → ((l j : ℤ) ∣ a ∨ (l j : ℤ) ∣ c) →
        ∃ w : grid.Walk (zc a) (zc c), (walkCost ω w : ℝ) ≤ m₀ * ((c - a : ℤ) : ℝ) + Etot e j jm ∧
          ∀ x ∈ w.support, Conf b r₀ Λ ρ a c x := by
  intro n
  induction n with
  | zero =>
    intro j hj hJ a c ha hc hac hlt _
    simp only [add_zero] at hj
    subst hj
    -- mesh one: `c - a` unit intervals
    have hl1 := H.l_jm
    obtain ⟨q, hq⟩ : ∃ q : ℕ, c - a = q := ⟨(c - a).toNat, by omega⟩
    have hq16 : q < 16 := by rw [hl1] at hlt; push_cast at hlt; omega
    obtain ⟨w, hw1, hw2⟩ := chain_level H hJ le_rfl q a (by rw [hl1]; simp) ha
      (by rw [hl1]; push_cast; omega)
    have hce : a + q * (l j : ℤ) = c := by rw [hl1]; push_cast; omega
    refine ⟨w.copy rfl (by rw [hce]), ?_, fun x hx => ?_⟩
    · rw [AhlbergHoffman.Glue.walkCost_copy]
      have h15 := Etot_ge H.he (le_refl j) (jm := j)
      have hej := H.he j
      have hq15 : (q : ℝ) * e j ≤ 15 * e j := by
        have : (q : ℝ) ≤ 15 := by exact_mod_cast (show q ≤ 15 by omega)
        nlinarith
      have hcq : ((c - a : ℤ) : ℝ) = q := by exact_mod_cast hq
      have hl1' : ((l j : ℕ) : ℝ) = 1 := by exact_mod_cast hl1
      rw [hl1'] at hw1
      rw [hcq]
      linarith
    · rw [Walk.support_copy] at hx
      have := hw2 x hx
      rwa [hce] at this
  | succ n ih =>
    intro j hj hJ a c ha hc hac hlt hal
    have hjm : j < jm := by omega
    have hlj0 : (0 : ℤ) < l j := by exact_mod_cast H.l_pos j
    obtain ⟨qn, r, hqr, hr0, hrL⟩ : ∃ qn : ℕ, ∃ r : ℤ, c - a = r + qn * (l j : ℤ) ∧ 0 ≤ r ∧
        r < l j := by
      refine ⟨((c - a) / (l j : ℤ)).toNat, (c - a) % (l j : ℤ), ?_,
        Int.emod_nonneg _ hlj0.ne', Int.emod_lt_of_pos _ hlj0⟩
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by linarith) hlj0.le)]
      linarith [Int.emod_add_ediv_mul (c - a) (l j : ℤ)]
    have hqL0 : (0 : ℤ) ≤ qn * (l j : ℤ) := by positivity
    have hqn15 : qn ≤ 15 := by
      by_contra h; push Not at h
      have h16 : (16 : ℤ) ≤ qn := by exact_mod_cast h
      have : (16 : ℤ) * l j ≤ qn * l j := by nlinarith
      linarith
    have hle16 : (l j : ℤ) ≤ 16 * l (j + 1) := by exact_mod_cast H.l_le j hjm
    have hEt := Etot_succ e hjm (jm := jm)
    have hej := H.he j
    have hqn15' : (qn : ℝ) ≤ 15 := by exact_mod_cast hqn15
    have hq15 : (qn : ℝ) * e j ≤ 15 * e j := by nlinarith
    have hm := H.hm
    rcases hal with hda | hdc
    · -- aligned start: `qn` intervals of mesh `l_j`, then recurse on `[a', c]`
      set a' := a + qn * (l j : ℤ) with ha'
      have ha'c : a' ≤ c := by linarith
      obtain ⟨w₁, hw₁c, hw₁s⟩ := chain_level H hJ hjm.le qn a hda ha (by linarith)
      have hdvd' : (l (j + 1) : ℤ) ∣ a' :=
        dvd_add ((H.l_dvd j hjm).trans hda) ((H.l_dvd j hjm).trans (dvd_mul_left _ _))
      obtain ⟨w₂, hw₂c, hw₂s⟩ := ih (j + 1) (by omega) (by omega) a' c (by linarith) hc ha'c
        (by linarith) (Or.inl hdvd')
      refine ⟨w₁.append w₂, ?_, fun x hx => ?_⟩
      · rw [AhlbergHoffman.Glue.walkCost_append, NNReal.coe_add, hEt]
        have e1 : ((c - a' : ℤ) : ℝ) + (qn * l j : ℝ) = ((c - a : ℤ) : ℝ) := by
          rw [ha']; push_cast; ring
        nlinarith
      · rw [Walk.mem_support_append_iff] at hx
        rcases hx with hx | hx
        · obtain ⟨a1, a2, a3⟩ := hw₁s x hx
          refine ⟨a1, ?_, a3⟩
          have : ((a + qn * l j : ℤ) : ℝ) ≤ c := by exact_mod_cast ha'c
          push_cast at this a2; linarith
        · obtain ⟨a1, a2, a3⟩ := hw₂s x hx
          refine ⟨?_, a2, a3⟩
          have : (a : ℝ) ≤ a' := by exact_mod_cast (show a ≤ a' by linarith)
          linarith
    · -- aligned end: recurse on `[a, c']`, then `qn` intervals of mesh `l_j`
      set c' := c - qn * (l j : ℤ) with hc'
      have hac' : a ≤ c' := by linarith
      have hdvd' : (l (j + 1) : ℤ) ∣ c' :=
        dvd_sub ((H.l_dvd j hjm).trans hdc) ((H.l_dvd j hjm).trans (dvd_mul_left _ _))
      have hdvdc' : (l j : ℤ) ∣ c' := dvd_sub hdc (dvd_mul_left _ _)
      obtain ⟨w₁, hw₁c, hw₁s⟩ := ih (j + 1) (by omega) (by omega) a c' ha (by linarith) hac'
        (by linarith) (Or.inr hdvd')
      obtain ⟨w₂, hw₂c, hw₂s⟩ := chain_level H hJ hjm.le qn c' hdvdc' (by linarith)
        (by linarith)
      have hce : c' + qn * (l j : ℤ) = c := by rw [hc']; ring
      refine ⟨(w₁.append w₂).copy rfl (by rw [hce]), ?_, fun x hx => ?_⟩
      · rw [AhlbergHoffman.Glue.walkCost_copy, AhlbergHoffman.Glue.walkCost_append,
          NNReal.coe_add, hEt]
        have e1 : ((c' - a : ℤ) : ℝ) + (qn * l j : ℝ) = ((c - a : ℤ) : ℝ) := by
          rw [hc']; push_cast; ring
        nlinarith
      · rw [Walk.support_copy, Walk.mem_support_append_iff] at hx
        rcases hx with hx | hx
        · obtain ⟨a1, a2, a3⟩ := hw₁s x hx
          refine ⟨a1, ?_, a3⟩
          have : (c' : ℝ) ≤ c := by exact_mod_cast (show c' ≤ c by linarith)
          linarith
        · obtain ⟨a1, a2, a3⟩ := hw₂s x hx
          refine ⟨?_, ?_, a3⟩
          · have : (a : ℝ) ≤ c' := by exact_mod_cast hac'
            linarith
          · have : ((c' + qn * l j : ℤ) : ℝ) = c := by exact_mod_cast hce
            push_cast at this a2; linarith

end MChain

end AhlbergHoffman.R413

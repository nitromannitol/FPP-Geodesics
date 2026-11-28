/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Strip
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.ToPlane

/-!
# Meeting of two upward paths that start in the wrong order: the planar part

Source: Part I, Section 8.

In the quarter-turn coordinates `(s, t) = (z₂, -z₁)` the two upward paths become paths going to
`s = +∞`. Each is prepended by a horizontal segment of length `K = max Ha Hb` ending at its start
(a vertical segment below the starting row of the original paths), and cut at the first hit of a
far line `s = M`. The prepended paths lie in the strip `s₀ - K ≤ s ≤ M`, start in the order `t`
reversed, and end in the order `t`; the strip-crossing lemma `Planar.exists_mem_support_of_strip`
gives a common vertex, and the prepended segments cannot carry it because below the starting row
the original paths stay in separated windows.

* `MeetingAux.exists_common_vertex`: the statement of `exists_common_vertex_of_separated_paths`, proved here.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.Ordinary.MeetingAux

/-- The quarter-turn coordinates `(s, t) = (z₂, -z₁)` of a lattice point. -/
def rot (z : ℤ × ℤ) : ℤ × ℤ := (z.2, -z.1)

@[simp] theorem rot_fst (z : ℤ × ℤ) : (rot z).1 = z.2 := rfl

@[simp] theorem rot_snd (z : ℤ × ℤ) : (rot z).2 = -z.1 := rfl

theorem rot_injective : Function.Injective rot := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [rot_fst, rot_snd] at h1 h2
  exact Prod.ext (by omega) h1

/-- The quarter turn preserves adjacency. -/
theorem rot_adj {x y : ℤ × ℤ} (h : AhlbergHoffman.grid.Adj x y) :
    Planar.squareLattice.Adj (rot x) (rot y) := by
  have h' : Planar.squareLattice.Adj x y := Planar.squareLattice_eq_fromRel ▸ h
  rw [Planar.squareLattice_adj_iff] at h' ⊢
  simp only [rot_fst, rot_snd]
  omega

/-- A lattice point within Euclidean distance `H` of `0` has both coordinates of modulus `≤ H`. -/
theorem abs_le_of_norm_le {z : ℤ × ℤ} {H : ℕ} (h : ‖AhlbergHoffman.toPlane z‖ ≤ H) :
    |z.1| ≤ H ∧ |z.2| ≤ H := by
  have h0 := (PiLp.norm_apply_le (AhlbergHoffman.toPlane z) 0).trans h
  have h1 := (PiLp.norm_apply_le (AhlbergHoffman.toPlane z) 1).trans h
  simp only [AhlbergHoffman.toPlane, PiLp.toLp_apply, Real.norm_eq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  constructor
  · exact_mod_cast h0
  · exact_mod_cast h1

/-! ### Prepending a horizontal segment -/

/-- The prepended sequence: a horizontal segment of length `R` ending at `f 0`, then `f`. -/
def prep (R : ℕ) (f : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  if n < R then ((f 0).1 - R + n, (f 0).2) else f (n - R)

theorem prep_of_lt (R : ℕ) (f : ℕ → ℤ × ℤ) {i : ℕ} (hi : i < R) :
    prep R f i = ((f 0).1 - R + i, (f 0).2) := ite_eq_left hi

theorem prep_of_ge (R : ℕ) (f : ℕ → ℤ × ℤ) {i : ℕ} (hi : R ≤ i) : prep R f i = f (i - R) :=
  ite_eq_right (by omega)

theorem prep_adj (R : ℕ) {f : ℕ → ℤ × ℤ} (hf : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)))
    (n : ℕ) : Planar.squareLattice.Adj (prep R f n) (prep R f (n + 1)) := by
  by_cases h1 : n + 1 < R
  · rw [prep_of_lt R f (by omega), prep_of_lt R f h1, Planar.squareLattice_adj_iff]
    refine Or.inl ⟨?_, rfl⟩
    dsimp only
    push_cast
    ring
  · by_cases h2 : n < R
    · rw [prep_of_lt R f h2, prep_of_ge R f (by omega), show n + 1 - R = 0 by omega,
        Planar.squareLattice_adj_iff]
      refine Or.inl ⟨?_, rfl⟩
      dsimp only
      omega
    · rw [prep_of_ge R f (by omega), prep_of_ge R f (by omega),
        show n + 1 - R = n - R + 1 by omega]
      exact hf _

theorem prep_zero (R : ℕ) (f : ℕ → ℤ × ℤ) :
    (prep R f 0).1 = (f 0).1 - R ∧ (prep R f 0).2 = (f 0).2 := by
  by_cases h : 0 < R
  · rw [prep_of_lt R f h]; simp
  · rw [prep_of_ge R f (by omega)]; simp [show R = 0 by omega]

/-! ### The meeting -/

/-- **Meeting of two upward paths that start in the wrong order** (the statement of
`exists_common_vertex_of_separated_paths`). -/
theorem exists_common_vertex (p q : ℕ → ℤ × ℤ) (hp : ∀ n, AhlbergHoffman.grid.Adj (p n) (p (n + 1)))
    (hq : ∀ n, AhlbergHoffman.grid.Adj (q n) (q (n + 1))) (a b : ℤ × ℤ) (hab : a.2 = b.2)
    (hq0 : q 0 = a) (hp0 : p 0 = b) (Ha Hb : ℕ) (hsep : a.1 + Ha + Hb < b.1)
    (hqc : ∀ n, (q n).2 ≤ a.2 → ‖AhlbergHoffman.toPlane (q n - a)‖ ≤ Ha)
    (hpc : ∀ n, (p n).2 ≤ b.2 → ‖AhlbergHoffman.toPlane (p n - b)‖ ≤ Hb)
    (hqup : Tendsto (fun n => (q n).2) atTop atTop) (hpup : Tendsto (fun n => (p n).2) atTop atTop)
    (c₀ c₁ : ℝ) (hc : c₀ < c₁) (hpcone : ∀ᶠ n in atTop, ((p n).1 : ℝ) ≤ c₀ * (p n).2)
    (hqcone : ∀ᶠ n in atTop, c₁ * (q n).2 ≤ ((q n).1 : ℝ)) :
    ∃ i j : ℕ, p i = q j := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max Ha Hb := ⟨_, rfl⟩
  have hKa : Ha ≤ K := hK ▸ le_max_left _ _
  have hKb : Hb ≤ K := hK ▸ le_max_right _ _
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ × ℤ, ∀ n, f n = rot (p n) := ⟨fun n => rot (p n), fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ × ℤ, ∀ n, g n = rot (q n) := ⟨fun n => rot (q n), fun _ => rfl⟩
  have hf1 : ∀ n, (f n).1 = (p n).2 := fun n => by rw [hf, rot_fst]
  have hf2 : ∀ n, (f n).2 = -(p n).1 := fun n => by rw [hf, rot_snd]
  have hg1 : ∀ n, (g n).1 = (q n).2 := fun n => by rw [hg, rot_fst]
  have hg2 : ∀ n, (g n).2 = -(q n).1 := fun n => by rw [hg, rot_snd]
  have hfa : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)) := fun n => by
    rw [hf, hf]; exact rot_adj (hp n)
  have hga : ∀ n, Planar.squareLattice.Adj (g n) (g (n + 1)) := fun n => by
    rw [hg, hg]; exact rot_adj (hq n)
  have hfs : Tendsto (fun n => (f n).1) atTop atTop := by simpa only [hf1] using hpup
  have hgs : Tendsto (fun n => (g n).1) atTop atTop := by simpa only [hg1] using hqup
  have hab1 : a.1 < b.1 := by omega
  have hf01 : (f 0).1 = b.2 := by rw [hf1, hp0]
  have hf02 : (f 0).2 = -b.1 := by rw [hf2, hp0]
  have hg01 : (g 0).1 = b.2 := by rw [hg1, hq0, hab]
  have hg02 : (g 0).2 = -a.1 := by rw [hg2, hq0]
  -- below the starting row the paths stay in their windows
  have hpl : ∀ n, b.2 - K ≤ (p n).2 := by
    intro n
    by_cases h : (p n).2 ≤ b.2
    · have := (abs_le_of_norm_le (hpc n h)).2
      rw [Prod.snd_sub, abs_le] at this
      omega
    · omega
  have hql : ∀ n, b.2 - K ≤ (q n).2 := by
    intro n
    by_cases h : (q n).2 ≤ a.2
    · have := (abs_le_of_norm_le (hqc n h)).2
      rw [Prod.snd_sub, abs_le] at this
      omega
    · omega
  -- a far line, hit after the cones have set in
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hpcone.and hqcone)
  obtain ⟨M₁, hM₁⟩ := Planar.exists_bound_range (fun n => (p n).2) N₀
  obtain ⟨M₂, hM₂⟩ := Planar.exists_bound_range (fun n => (q n).2) N₀
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = max (max M₁ M₂) (max b.2 1) := ⟨_, rfl⟩
  have hMa : M₁ ≤ M := by omega
  have hMb : M₂ ≤ M := by omega
  have hMc : b.2 ≤ M := by omega
  have hMd : 1 ≤ M := by omega
  obtain ⟨μ, -, hμ2, hμ3⟩ := Planar.firstHit_spec hfa hfs (M := M) (by rw [hf01]; exact hMc)
  obtain ⟨ν, -, hν2, hν3⟩ := Planar.firstHit_spec hga hgs (M := M) (by rw [hg01]; exact hMc)
  have hμN : N₀ ≤ μ := by
    by_contra h
    have := hM₁ μ (by omega)
    rw [hf1] at hμ2
    omega
  have hνN : N₀ ≤ ν := by
    by_contra h
    have := hM₂ ν (by omega)
    rw [hg1] at hν2
    omega
  have hpμ : ((p μ).1 : ℝ) ≤ c₀ * (p μ).2 := (hN₀ μ hμN).1
  have hqν : c₁ * (q ν).2 ≤ ((q ν).1 : ℝ) := (hN₀ ν hνN).2
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hMd
  have hpμ2 : (p μ).2 = M := by rw [← hf1]; exact hμ2
  have hqν2 : (q ν).2 = M := by rw [← hg1]; exact hν2
  have hend : (p μ).1 < (q ν).1 := by
    rw [hpμ2] at hpμ
    rw [hqν2] at hqν
    have : ((p μ).1 : ℝ) < (q ν).1 := by nlinarith
    exact_mod_cast this
  -- the two prepended walks cross the strip `b.2 - K ≤ s ≤ M`
  have hPa := prep_adj K hfa
  have hQa := prep_adj K hga
  have hP0 := prep_zero K f
  have hQ0 := prep_zero K g
  have hPend : prep K f (0 + (K + μ)) = f μ := by
    rw [prep_of_ge K _ (by omega)]; congr 1; omega
  have hQend : prep K g (0 + (K + ν)) = g ν := by
    rw [prep_of_ge K _ (by omega)]; congr 1; omega
  have hPs : ∀ v ∈ (Planar.seqWalk _ hPa 0 (K + μ)).support, b.2 - K ≤ v.1 ∧ v.1 ≤ M := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (Planar.mem_support_seqWalk_iff _ hPa 0 (K + μ)).1 hv
    rw [zero_add]
    by_cases h : i < K
    · rw [prep_of_lt K _ h]; dsimp only; rw [hf01]; constructor <;> omega
    · rw [prep_of_ge K _ (by omega), hf1]
      refine ⟨hpl _, ?_⟩
      rcases (show i - K < μ ∨ i - K = μ by omega) with h' | h'
      · have := hμ3 _ h'
        rw [hf1] at this
        omega
      · rw [h', hpμ2]
  have hQs : ∀ v ∈ (Planar.seqWalk _ hQa 0 (K + ν)).support, b.2 - K ≤ v.1 ∧ v.1 ≤ M := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (Planar.mem_support_seqWalk_iff _ hQa 0 (K + ν)).1 hv
    rw [zero_add]
    by_cases h : i < K
    · rw [prep_of_lt K _ h]; dsimp only; rw [hg01]; constructor <;> omega
    · rw [prep_of_ge K _ (by omega), hg1]
      refine ⟨hql _, ?_⟩
      rcases (show i - K < ν ∨ i - K = ν by omega) with h' | h'
      · have := hν3 _ h'
        rw [hg1] at this
        omega
      · rw [h', hqν2]
  obtain ⟨v, hvP, hvQ⟩ := Planar.exists_mem_support_of_strip (Planar.seqWalk _ hPa 0 (K + μ))
    (Planar.seqWalk _ hQa 0 (K + ν)) hPs hQs (by rw [hP0.1, hf01]) (by rw [hQ0.1, hg01])
    (by rw [hPend, hμ2]) (by rw [hQend, hν2])
    (by rw [hP0.2, hQ0.2, hf02, hg02]; omega) (by rw [hPend, hQend, hf2, hg2]; omega)
  obtain ⟨i, hi, hiv⟩ := (Planar.mem_support_seqWalk_iff _ hPa 0 (K + μ)).1 hvP
  obtain ⟨j, hj, hjv⟩ := (Planar.mem_support_seqWalk_iff _ hQa 0 (K + ν)).1 hvQ
  rw [← hjv, zero_add, zero_add] at hiv
  by_cases hiK : i < K <;> by_cases hjK : j < K
  · -- both on prepended segments: different `t`
    rw [prep_of_lt K _ hiK, prep_of_lt K _ hjK] at hiv
    have := congrArg Prod.snd hiv
    dsimp only at this
    omega
  · -- the segment point of `p` lies on `q` below the row, in the window of `a`
    rw [prep_of_lt K _ hiK, prep_of_ge K _ (by omega)] at hiv
    have e1 := congrArg Prod.fst hiv
    have e2 := congrArg Prod.snd hiv
    dsimp only at e1 e2
    rw [hg1, hf01] at *
    rw [hf02, hg2] at e2
    have h := hqc (j - K) (by omega)
    have := (abs_le_of_norm_le h).1
    rw [Prod.fst_sub, abs_le] at this
    omega
  · rw [prep_of_ge K _ (by omega), prep_of_lt K _ hjK] at hiv
    have e1 := congrArg Prod.fst hiv
    have e2 := congrArg Prod.snd hiv
    dsimp only at e1 e2
    rw [hf1, hg01] at *
    rw [hf2, hg02] at e2
    have h := hpc (i - K) (by omega)
    have := (abs_le_of_norm_le h).1
    rw [Prod.fst_sub, abs_le] at this
    omega
  · rw [prep_of_ge K _ (by omega), prep_of_ge K _ (by omega), hf, hg] at hiv
    exact ⟨i - K, j - K, rot_injective hiv⟩

end AhlbergHoffman.Ordinary.MeetingAux

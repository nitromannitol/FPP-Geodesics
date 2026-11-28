/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.Infra.Planar.TreeAngle

/-! # Last visits and the two circular-order conventions -/

@[expose] public section

open Filter
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC

theorem cyc_or_swap {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Cyc a b c ∨ Cyc a c b := by
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne hbc with h' | h' <;>
    rcases lt_or_gt_of_ne hac with h'' | h'' <;>
    simp_all only [Cyc, and_self, or_true, and_true, lt_asymm, and_false, or_false]

theorem cyc_not_swap {α : Type*} [LinearOrder α] {a b c : α}
    (h : Cyc a b c) : ¬ Cyc a c b := by
  rintro h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> order

theorem sbtw_coe_angle_iff_cyc {a b c : ℝ}
    (ha : -Real.pi < a ∧ a ≤ Real.pi) (hb : -Real.pi < b ∧ b ≤ Real.pi)
    (hc : -Real.pi < c ∧ c ≤ Real.pi) :
    sbtw (a : Real.Angle) b c ↔ Cyc a b c := by
  have forward : ∀ {x y z : ℝ}, (-Real.pi < x ∧ x ≤ Real.pi) →
      (-Real.pi < y ∧ y ≤ Real.pi) → (-Real.pi < z ∧ z ≤ Real.pi) →
      Cyc x y z → sbtw (x : Real.Angle) y z := by
    intro x y z hx hy hz h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact sbtw_coe_angle h1 h2 (by linarith only [hx.1, hz.2])
    · exact (sbtw_coe_angle h1 h2 (by linarith only [hy.1, hx.2])).cyclic_right
    · exact (sbtw_coe_angle h1 h2 (by linarith only [hz.1, hy.2])).cyclic_left
  refine ⟨fun h => ?_, forward ha hb hc⟩
  have hab : a ≠ b := fun e => sbtw_irrefl_left (e ▸ h)
  have hbc : b ≠ c := fun e => sbtw_irrefl_right (e ▸ h)
  have hac : a ≠ c := fun e => sbtw_irrefl_left_right (e ▸ h)
  rcases cyc_or_swap hab hbc hac with h' | h'
  · exact h'
  · exact False.elim (sbtw_asymm h (forward ha hc hb h').cyclic_left)

theorem argCCW_iff_sbtw_latticeAngle {a b c : ℤ × ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ArgCCW ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ ⟨(b.1 : ℝ), (b.2 : ℝ)⟩
      ⟨(c.1 : ℝ), (c.2 : ℝ)⟩ ↔ sbtw (latticeAngle a) (latticeAngle b) (latticeAngle c) := by
  rw [ArgCCW, and_iff_right (complex_mk_ne_zero ha),
    and_iff_right (complex_mk_ne_zero hb), and_iff_right (complex_mk_ne_zero hc)]
  exact (sbtw_coe_angle_iff_cyc ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩).symm

theorem inClosedBox_iff_max_abs_le {r : ℤ} {z : ℤ × ℤ} :
    InClosedBox r z ↔ max |z.1| |z.2| ≤ r := by
  simp only [InClosedBox, max_le_iff, abs_le]
  tauto

theorem exists_isLastVisit {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay squareLattice g)
    {n : ℕ} (h0 : InClosedBox n (g 0)) : ∃ k, IsLastVisit g n k := by
  classical
  have hbox : {z : ℤ × ℤ | InClosedBox n z}.Finite :=
    ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩)
  have hfin : {k | InClosedBox n (g k)}.Finite := hbox.preimage hg.injective.injOn
  have hne : hfin.toFinset.Nonempty := ⟨0, (hfin.mem_toFinset).2 h0⟩
  let k := hfin.toFinset.max' hne
  have hk : InClosedBox n (g k) := (hfin.mem_toFinset).1 (Finset.max'_mem _ hne)
  refine ⟨k, inClosedBox_iff_max_abs_le.1 hk, ?_⟩
  intro j hj
  by_contra h
  have hjmem : j ∈ hfin.toFinset :=
    (hfin.mem_toFinset).2 (inClosedBox_iff_max_abs_le.2 (not_lt.1 h))
  have := Finset.le_max' hfin.toFinset j hjmem
  omega

theorem IsLastVisit.boundary {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, squareLattice.Adj (g k) (g (k + 1))) {n k : ℕ}
    (hk : IsLastVisit g n k) : InClosedBox n (g k) ∧ ¬ InBox n (g k) := by
  refine ⟨inClosedBox_iff_max_abs_le.2 hk.1, ?_⟩
  intro hin
  have hout := hk.2 (k + 1) (by omega)
  have hadj := (squareLattice_adj_iff.1 (hg k))
  have habs : max |(g (k + 1)).1| |(g (k + 1)).2| ≤ (n : ℤ) := by
    rw [← inClosedBox_iff_max_abs_le]
    unfold InBox at hin
    unfold InClosedBox
    omega
  omega

theorem treeLike_symm {g h : ℕ → ℤ × ℤ} (hgh : TreeLike g h) : TreeLike h g := by
  intro i j he
  obtain ⟨hij, hpref⟩ := hgh j i he.symm
  refine ⟨hij.symm, fun k hk => (hpref k (by omega)).symm⟩

theorem treeSBtw_or_swap {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : a ≠ g) (hgb : g ≠ b) (hab : a ≠ b) : TreeSBtw a g b ∨ TreeSBtw a b g := by
  exact cyc_or_swap (fun h => hag (eq_of_rayCode_eq ha.adj hg.adj hga.symm h))
    (fun h => hgb (eq_of_rayCode_eq hg.adj hb.adj (hga.trans hba.symm) h))
    (fun h => hab (eq_of_rayCode_eq ha.adj hb.adj hba.symm h))

theorem ordered_exit_of_treeSBtw {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) (htree : TreeSBtw a g b)
    {r : ℤ} (hr : 0 < r) {M ta tg tb : ℕ}
    (hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M)
    (hta : M < ta) (htg : M < tg) (htb : M < tb)
    (hain : ∀ i < ta, InBox r (a i)) (hgin : ∀ i < tg, InBox r (g i))
    (hbin : ∀ i < tb, InBox r (b i))
    (hac : InClosedBox r (a ta)) (hgc : InClosedBox r (g tg)) (hbc : InClosedBox r (b tb))
    (han : ¬ InBox r (a ta)) (hgn : ¬ InBox r (g tg)) (hbn : ¬ InBox r (b tb)) :
    ∃ (s : ℤ) (La Lg : ℕ), 0 < Lg ∧ Lg < La ∧ (La : ℤ) < 8 * r ∧
      b tb = sqPt r s ∧ a ta = sqPt r (s + La) ∧ g tg = sqPt r (s + Lg) := by
  obtain ⟨s, -, -, hbs⟩ := exists_sqPt_eq hr 0 hbc hbn
  rw [zero_add] at hbs
  obtain ⟨La, hLa0, hLa8, has⟩ := exists_sqPt_eq hr s hac han
  obtain ⟨Lg, hLg0, hLg8, hgs⟩ := exists_sqPt_eq hr s hgc hgn
  obtain ⟨La, rfl⟩ := Int.eq_ofNat_of_zero_le hLa0
  obtain ⟨Lg, rfl⟩ := Int.eq_ofNat_of_zero_le hLg0
  have hLa : 0 < La := by
    by_contra h
    have he : a ta = b tb := by rw [← has, ← hbs, show La = 0 by omega]; simp only [Nat.cast_zero, add_zero]
    exact hab.ne_of_lt_left hba.symm hne (by omega) he
  have hLg : 0 < Lg := by
    by_contra h
    have he : g tg = b tb := by rw [← hgs, ← hbs, show Lg = 0 by omega]; simp only [Nat.cast_zero, add_zero]
    exact hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by omega) he
  have hneq : La ≠ Lg := by
    intro he
    have he' : a ta = g tg := by rw [← has, ← hgs, he]
    exact hag.ne_of_lt_left hga.symm hag' (by omega) he'
  have horder : Lg < La := by
    by_contra h
    have hlt : La < Lg := lt_of_le_of_ne (not_lt.1 h) hneq
    have hM' : splitIndex g b < M ∧ splitIndex g a < M ∧ splitIndex a b < M := by
      rw [splitIndex_comm hga.symm hag']
      exact ⟨hM.2.2, hM.2.1, hM.1⟩
    have hbad := treeSBtw_of_exit hg ha hb hga.symm (hba.trans hga.symm)
      (treeLike_symm hag) hab hgb hgb' hag'.symm hne hr hM' htg htb hta hgin hbin hain
      hLa hlt hLg8 hbs.symm hgs.symm has.symm
    exact cyc_not_swap htree ((cyc_rotate (rayCode g) (rayCode a) (rayCode b)).1 hbad)
  exact ⟨s, La, Lg, hLg, horder, hLa8, hbs.symm, has.symm, hgs.symm⟩

theorem exists_enclosing_square (a g b : ℕ → ℤ × ℤ) (M : ℕ) (rmin : ℤ) (hmin : 0 ≤ rmin) :
    ∃ r : ℤ, rmin < r ∧ 0 < r ∧
      (∀ i ≤ M, InBox r (a i)) ∧ (∀ i ≤ M, InBox r (g i)) ∧ (∀ i ≤ M, InBox r (b i)) := by
  obtain ⟨B₁, hB₁⟩ := exists_bound_range (fun i => |(a i).1| + |(a i).2|) M
  obtain ⟨B₂, hB₂⟩ := exists_bound_range (fun i => |(g i).1| + |(g i).2|) M
  obtain ⟨B₃, hB₃⟩ := exists_bound_range (fun i => |(b i).1| + |(b i).2|) M
  let r := max (max B₁ B₂) (max B₃ (rmin + 1))
  have hr₁ : B₁ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr₂ : B₂ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr₃ : B₃ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrmin : rmin + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have inbox : ∀ (f : ℕ → ℤ × ℤ) (B : ℤ), (∀ i ≤ M, |(f i).1| + |(f i).2| < B) → B ≤ r →
      ∀ i ≤ M, InBox r (f i) := by
    intro f B hB hBr i hi
    have h := hB i hi
    have := abs_nonneg (f i).1
    have := abs_nonneg (f i).2
    have := le_abs_self (f i).1
    have := neg_abs_le (f i).1
    have := le_abs_self (f i).2
    have := neg_abs_le (f i).2
    unfold InBox
    omega
  exact ⟨r, by omega, by omega, inbox a B₁ hB₁ hr₁, inbox g B₂ hB₂ hr₂, inbox b B₃ hB₃ hr₃⟩

end AhlbergHoffman.A2.PartC

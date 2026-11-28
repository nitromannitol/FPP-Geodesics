/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Select.Extendable
public import AhlbergHoffman.Infra.Planar.TreeOrder

/-! # Finite choices for extending a cylinder prefix -/

@[expose] public section

open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Transfer

/-- The direction whose turn code is `d` after the current incoming edge. -/
def codeDirection (s : ℕ → ℤ × ℤ) (n : ℕ) (d : Fin 4) : Fin 4 :=
  if n = 0 then d else d + dirIndex (s (n - 1) - s n) + 1

/-- Replace the next vertex by the step with code digit `d`. -/
def codeChild (s : ℕ → ℤ × ℤ) (n : ℕ) (d : Fin 4) : ℕ → ℤ × ℤ :=
  Function.update s (n + 1) (s n + unitVec (codeDirection s n d))

private theorem fin4_cancel (x y : Fin 4) : (x - y - 1) + y + 1 = x := by
  fin_cases x <;> fin_cases y <;> decide

private theorem fin4_cancel_back (x y : Fin 4) : (x + y + 1) - y - 1 = x := by
  fin_cases x <;> fin_cases y <;> decide

theorem codeChild_eq_of_le {s : ℕ → ℤ × ℤ} {n i : ℕ} {d : Fin 4} (hi : i ≤ n) :
    codeChild s n d i = s i := by
  rw [codeChild, Function.update_of_ne (by omega)]

theorem codeDirection_eq_step_of_turnDigit {s g : ℕ → ℤ × ℤ} {n : ℕ} {d : Fin 4}
    (hs : ∀ i ≤ n, s i = g i) (hd : d = turnDigit g n)
    (hg : ∀ i, squareLattice.Adj (g i) (g (i + 1))) :
    codeDirection s n d = dirIndex (g (n + 1) - g n) := by
  cases n with
  | zero =>
    simp [codeDirection, turnDigit, hd]
  | succ n =>
    have hback : dirIndex (s (n + 1 - 1) - s (n + 1)) =
        dirIndex (g n - g (n + 1)) := by
      simpa using congrArg (fun z => dirIndex z)
        (congrArg₂ (fun x y => x - y) (hs n (by omega)) (hs (n + 1) le_rfl))
    have hout := (hg (n + 1))
    have hform : d = dirIndex (g (n + 2) - g (n + 1)) -
        dirIndex (g n - g (n + 1)) - 1 := by
      simpa [turnDigit] using hd
    change d + dirIndex (s ((n + 1) - 1) - s (n + 1)) + 1 = _
    rw [hback, hform]
    exact fin4_cancel _ _

theorem codeChild_eq_of_turnDigit {s g : ℕ → ℤ × ℤ} {n : ℕ} {d : Fin 4}
    (hs : ∀ i ≤ n, s i = g i) (hd : d = turnDigit g n)
    (hg : ∀ i, squareLattice.Adj (g i) (g (i + 1))) :
    ∀ i ≤ n + 1, codeChild s n d i = g i := by
  intro i hi
  by_cases h : i = n + 1
  · subst i
    simp only [codeChild, Function.update_self]
    rw [hs n (by omega), codeDirection_eq_step_of_turnDigit hs hd hg,
      Planar.unitVec_dirIndex_sub (hg n)]
    apply Prod.ext
    · change (g n).1 + ((g (n + 1)).1 - (g n).1) = (g (n + 1)).1
      omega
    · change (g n).2 + ((g (n + 1)).2 - (g n).2) = (g (n + 1)).2
      omega
  · rw [codeChild_eq_of_le (d := d) (by omega), hs i (by omega)]

theorem turnDigit_codeChild (s : ℕ → ℤ × ℤ) (n : ℕ) (d : Fin 4) :
    turnDigit (codeChild s n d) n = d := by
  cases n with
  | zero =>
    simp [turnDigit, codeChild, codeDirection, Function.update_self,
      Planar.dirIndex_unitVec]
  | succ n =>
    have hprev : codeChild s (n + 1) d n = s n := codeChild_eq_of_le (by omega)
    have hcur : codeChild s (n + 1) d (n + 1) = s (n + 1) :=
      codeChild_eq_of_le (by omega)
    have hnext : codeChild s (n + 1) d (n + 2) =
        s (n + 1) + unitVec (codeDirection s (n + 1) d) := by
      simp [codeChild, Function.update_self]
    unfold turnDigit
    rw [ite_eq_right (by omega)]
    simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega]
    rw [hprev, hcur, hnext]
    rw [show (s (n + 1) + unitVec (codeDirection s (n + 1) d) - s (n + 1)) =
        unitVec (codeDirection s (n + 1) d) by
          exact add_sub_cancel_left _ _]
    rw [Planar.dirIndex_unitVec]
    have hns : n + 1 ≠ 0 := by omega
    simp only [codeDirection, ite_eq_right hns,
      show n + 1 - 1 = n by omega]
    exact fin4_cancel_back _ _

theorem measurable_codeDirection {s : Config → ℕ → ℤ × ℤ} {d : Config → Fin 4}
    (hs : Measurable s) (hd : Measurable d) (n : ℕ) :
    Measurable (fun ω => codeDirection (s ω) n (d ω)) := by
  by_cases hn : n = 0
  · simp [codeDirection, hn]
    exact hd
  · simp only [codeDirection, hn, ↓reduceIte]
    have hback : Measurable (fun ω => dirIndex (s ω (n - 1) - s ω n)) := by
      exact (Measurable.of_discrete (f := dirIndex)).comp (by fun_prop)
    have hpair : Measurable (fun ω => (d ω, dirIndex (s ω (n - 1) - s ω n))) :=
      hd.prodMk hback
    exact (Measurable.of_discrete
      (f := fun x : Fin 4 × Fin 4 => x.1 + x.2 + 1)).comp hpair

theorem measurable_codeChild {s : Config → ℕ → ℤ × ℤ} {d : Config → Fin 4}
    (hs : Measurable s) (hd : Measurable d) (n : ℕ) :
    Measurable (fun ω => codeChild (s ω) n (d ω)) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i = n + 1
  · subst i
    simp only [codeChild, Function.update_self]
    have hbase : Measurable (fun ω => s ω n) := measurable_pi_apply n |>.comp hs
    have hdir := measurable_codeDirection hs hd n
    have hvec : Measurable (fun ω => unitVec (codeDirection (s ω) n (d ω))) :=
      (Measurable.of_discrete (f := unitVec)).comp hdir
    fun_prop
  · rw [show (fun ω => codeChild (s ω) n (d ω) i) = fun ω => s ω i by
      funext ω
      simp [codeChild, Function.update_of_ne hi]]
    exact (measurable_pi_apply i).comp hs

/-- A finite prioritized choice, with a fallback when no candidate is admissible. -/
noncomputable def chooseCode (reverse : Bool) (P : Fin 4 → Prop) : Fin 4 := by
  classical
  exact if reverse then
    if P 3 then 3 else if P 2 then 2 else if P 1 then 1 else 0
  else if P 0 then 0 else if P 1 then 1 else if P 2 then 2 else 3

theorem measurable_chooseCode (reverse : Bool) (P : Fin 4 → Config → Prop)
    (hP : ∀ d, MeasurableSet {ω | P d ω}) :
    Measurable (fun ω => chooseCode reverse (fun d => P d ω)) := by
  classical
  cases reverse
  · simp only [chooseCode, Bool.false_eq_true, ↓reduceIte]
    exact Measurable.ite (hP 0) measurable_const <|
      Measurable.ite (hP 1) measurable_const <|
        Measurable.ite (hP 2) measurable_const measurable_const
  · simp only [chooseCode, ↓reduceIte]
    exact Measurable.ite (hP 3) measurable_const <|
      Measurable.ite (hP 2) measurable_const <|
        Measurable.ite (hP 1) measurable_const measurable_const

theorem chooseCode_mem (reverse : Bool) (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∃ d, P d) : P (chooseCode reverse P) := by
  classical
  cases reverse
  · simp only [chooseCode, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : P 0
    · simp [h0]
    · by_cases h1 : P 1
      · simp [h0, h1]
      · by_cases h2 : P 2
        · simp [h0, h1, h2]
        · rcases hP with ⟨d, hd⟩
          fin_cases d <;> simp_all
  · simp only [chooseCode, ↓reduceIte]
    by_cases h3 : P 3
    · simp [h3]
    · by_cases h2 : P 2
      · simp [h3, h2]
      · by_cases h1 : P 1
        · simp [h3, h2, h1]
        · rcases hP with ⟨d, hd⟩
          fin_cases d <;> simp_all

theorem chooseCode_min (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∃ d, P d) {d : Fin 4} (hd : P d) : chooseCode false P ≤ d := by
  classical
  simp only [chooseCode, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : P 0
  · simp [h0]
  · by_cases h1 : P 1
    · fin_cases d <;> simp_all
    · by_cases h2 : P 2
      · fin_cases d <;> simp_all
      · rcases hP with ⟨e, he⟩
        fin_cases d <;> fin_cases e <;> simp_all

theorem chooseCode_max (P : Fin 4 → Prop) [DecidablePred P]
    (hP : ∃ d, P d) {d : Fin 4} (hd : P d) : d ≤ chooseCode true P := by
  classical
  simp only [chooseCode, ↓reduceIte]
  by_cases h3 : P 3
  · fin_cases d <;> simp_all
  · by_cases h2 : P 2
    · fin_cases d <;> simp_all
    · by_cases h1 : P 1
      · fin_cases d <;> simp_all
      · rcases hP with ⟨e, he⟩
        fin_cases d <;> fin_cases e <;> simp_all

end AhlbergHoffman.A2.PartB.Transfer

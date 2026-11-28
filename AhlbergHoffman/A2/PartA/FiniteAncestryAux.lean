/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Statements.GeodesicLength
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Back.Main

/-!
# Finite ancestry: chain order and box counting

The deterministic ingredients of the box-counting argument in the finite-ancestry lemma.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

/-- The event in A2 (vi) that every geodesic between vertices of the radius-`n` box has at most
`L * n` edges. -/
def BoxLengthEvent (L : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n → max |y.1| |y.2| ≤ n →
    ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * n}

theorem measurableSet_boxLengthEvent (L : ℝ) (n : ℕ) : MeasurableSet (BoxLengthEvent L n) := by
  classical
  rw [BoxLengthEvent, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro x
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro y
  by_cases hx : max |x.1| |x.2| ≤ (n : ℤ)
  · by_cases hy : max |y.1| |y.2| ≤ (n : ℤ)
    · simp only [hx, hy, true_implies]
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro p
      have hgeo : MeasurableSet {ω : Config | IsGeodesic ω p} :=
        measurableSet_eq_fun (AhlbergHoffman.Shape.measurable_walkCost p)
          (AhlbergHoffman.Shape.measurable_passageTime x y)
      have hnotgeo : MeasurableSet {ω : Config | ¬ IsGeodesic ω p} := by
        convert hgeo.compl using 1
        ext ω
        simp
      by_cases hp : p.IsPath
      · by_cases hlen : (p.length : ℝ) ≤ L * n
        · simp [hp, hlen]
        · simpa [hp, hlen] using hnotgeo
      · simp [hp]
    · simp [hy]
  · simp [hx]

theorem exists_chain_endpoints {α : Type*} [DecidableEq α] (s : Finset α)
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (htotal : ∀ x ∈ s, ∀ y ∈ s, r x y ∨ r y x) (hne : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, ∀ x ∈ s, r a x ∧ r x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s has ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨lo, hlo, hi, hhi, hends⟩ := ih
          (by
            intro x hx y hy
            exact htotal x (by simp [hx]) y (by simp [hy])) hs
        have halo : r a lo ∨ r lo a := htotal a (by simp) lo (by simp [hlo])
        by_cases h_a_lo : r a lo
        · refine ⟨a, by simp, hi, by simp [hhi], ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hx
          · subst x
            exact ⟨hrefl a, htrans h_a_lo (hends lo hlo).2⟩
          · exact ⟨htrans h_a_lo (hends x hx).1, (hends x hx).2⟩
        · have h_lo_a : r lo a := halo.resolve_left h_a_lo
          have h_a_hi : r a hi ∨ r hi a := htotal a (by simp) hi (by simp [hhi])
          by_cases h_hi_a : r hi a
          · refine ⟨lo, by simp [hlo], a, by simp, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hx
            · subst x
              exact ⟨h_lo_a, hrefl a⟩
            · exact ⟨(hends x hx).1, htrans (hends x hx).2 h_hi_a⟩
          · have h_a_hi' : r a hi := h_a_hi.resolve_right h_hi_a
            refine ⟨lo, by simp [hlo], hi, by simp [hhi], ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hx
            · subst x
              exact ⟨h_lo_a, h_a_hi'⟩
            · exact hends x hx
      · have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
          intro x hx
          exact hs ⟨x, hx⟩)
        subst s
        refine ⟨a, by simp, a, by simp, ?_⟩
        intro x hx
        have : x = a := by simpa using hx
        subst x
        exact ⟨hrefl a, hrefl a⟩

theorem arrowPath_reaches_of_coalesce_of_unique_infinite_predecessor
    {d : ℤ × ℤ → ℤ × ℤ} {u v : ℤ × ℤ}
    (hpred : ∀ y, y ∈ AhlbergHoffman.R418.Back.infAnc (fun x => x + d x) →
      ∃! x, x ∈ AhlbergHoffman.R418.Back.infAnc (fun x => x + d x) ∧ x + d x = y)
    (hu : u ∈ AhlbergHoffman.R418.Back.infAnc (fun x => x + d x))
    (hv : v ∈ AhlbergHoffman.R418.Back.infAnc (fun x => x + d x))
    (hc : Coalesce (arrowPath d u) (arrowPath d v)) :
    (∃ k, arrowPath d u k = v) ∨ (∃ k, arrowPath d v k = u) := by
  obtain ⟨i, j, hij⟩ := hc
  have hmain : ∀ i, ∀ j, (∀ k, arrowPath d u (i + k) = arrowPath d v (j + k)) →
      (∃ k, arrowPath d u k = v) ∨ (∃ k, arrowPath d v k = u) := by
    intro i
    induction i with
    | zero =>
        intro j h
        right
        refine ⟨j, ?_⟩
        simpa [arrowPath] using (h 0).symm
    | succ i ih =>
        intro j h
        cases j with
        | zero =>
            left
            refine ⟨i + 1, ?_⟩
            simpa [arrowPath] using h 0
        | succ j =>
            let y := arrowPath d u (i + 1)
            have hyI : y ∈ AhlbergHoffman.R418.Back.infAnc (fun x => x + d x) := by
              dsimp [y]
              exact AhlbergHoffman.R418.Back.iterate_mem_infAnc hu (i + 1)
            have hleftI : arrowPath d u i ∈ AhlbergHoffman.R418.Back.infAnc
                (fun x => x + d x) := by
              exact AhlbergHoffman.R418.Back.iterate_mem_infAnc hu i
            have hrightI : arrowPath d v j ∈ AhlbergHoffman.R418.Back.infAnc
                (fun x => x + d x) := by
              exact AhlbergHoffman.R418.Back.iterate_mem_infAnc hv j
            have hleft : arrowPath d u i + d (arrowPath d u i) = y := by
              simp [y, arrowPath, Function.iterate_succ_apply']
            have hright : arrowPath d v j + d (arrowPath d v j) = y := by
              have h0 := h 0
              simpa [y, arrowPath, Function.iterate_succ_apply'] using h0.symm
            obtain ⟨z, hzI, hzu⟩ := hpred y hyI
            have heq : arrowPath d u i = arrowPath d v j := by
              exact (hzu (arrowPath d u i) ⟨hleftI, hleft⟩).trans
                (hzu (arrowPath d v j) ⟨hrightI, hright⟩).symm
            have h' : ∀ k, arrowPath d u (i + k) = arrowPath d v (j + k) := by
              intro k
              cases k with
              | zero => simpa using heq
              | succ k =>
                  have hk := h k
                  simpa only [Nat.add_assoc, Nat.add_comm 1 k, Nat.add_left_comm] using hk
            exact ih j h'
  exact hmain i j hij

theorem card_chain_box_le {d : ℤ × ℤ → ℤ × ℤ} {ω : Config} (hω : IsMetricConfig ω)
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (s : Finset (ℤ × ℤ))
    (hsbox : ∀ x ∈ s, max |x.1| |x.2| ≤ (n : ℤ))
    (hcomp : ∀ x ∈ s, ∀ y ∈ s,
      (∃ k, arrowPath d x k = y) ∨ (∃ k, arrowPath d y k = x))
    (hgeo : ∀ x ∈ s, arrowPath d x ∈ rays ω x)
    (hlen : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ (n : ℤ) →
      max |y.1| |y.2| ≤ (n : ℤ) → ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        (p.length : ℝ) ≤ L * n) :
    (s.card : ℝ) ≤ L * n + 1 := by
  classical
  by_cases hs : s.Nonempty
  · let r : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun x y => ∃ k, arrowPath d x k = y
    have hr : ∀ x, r x x := by
      intro x
      exact ⟨0, by simp [arrowPath]⟩
    have ht : ∀ ⦃x y z⦄, r x y → r y z → r x z := by
      intro x y z hxy hyz
      obtain ⟨i, rfl⟩ := hxy
      obtain ⟨j, hj⟩ := hyz
      refine ⟨i + j, ?_⟩
      rw [← arrowPath_add, hj]
    have htot : ∀ x ∈ s, ∀ y ∈ s, r x y ∨ r y x := by
      intro x hx y hy
      simpa only [r] using hcomp x hx y hy
    obtain ⟨a, ha, b, hb, hab⟩ := exists_chain_endpoints s r hr ht htot hs
    obtain ⟨k, hk⟩ := (hab b hb).1
    have hpathinj : Function.Injective (arrowPath d a) := by
      obtain ⟨-, hray⟩ := hgeo a ha
      exact (Glue.isRay_planar hω.1 hray).injective
    let ix : {x // x ∈ s} → ℕ := fun x => Classical.choose (hab x.1 x.2).1
    have hix : ∀ x, arrowPath d a (ix x) = x.1 := by
      intro x
      exact Classical.choose_spec (hab x.1 x.2).1
    have hiBound : ∀ x, ix x ≤ k := by
      intro x
      obtain ⟨m, hm⟩ := (hab x.1 x.2).2
      have hsum : arrowPath d a (ix x + m) = b := by
        rw [← arrowPath_add d a (ix x) m, hix x, hm]
      have hidx : ix x + m = k := hpathinj (hsum.trans hk.symm)
      calc
        ix x ≤ ix x + m := Nat.le_add_right _ _
        _ = k := hidx
    let idx : {x // x ∈ s} → {j // j ∈ Finset.range (k + 1)} := fun x =>
      ⟨ix x, Finset.mem_range.mpr (Nat.lt_succ_of_le (hiBound x))⟩
    have hinj : Function.Injective idx := by
      intro x y hxy
      apply Subtype.ext
      have hxidx : arrowPath d a (idx x).val = x.1 := hix x
      have hyidx : arrowPath d a (idx y).val = y.1 := hix y
      rw [← hxidx, ← hyidx, congrArg Subtype.val hxy]
    have hcard : s.card ≤ (Finset.range (k + 1)).card :=
      Finset.card_le_card_of_injective (f := idx) hinj
    have hklin : (k : ℝ) ≤ L * n := by
      obtain ⟨p, hpgeo, hplen, -⟩ := R418.Trap.exists_walk_of_ray (hgeo a ha) k
      have hsimple : p.IsPath := Glue.isPath_of_isGeodesic hω.1 hpgeo
      have htarget : max |(arrowPath d a k).1| |(arrowPath d a k).2| ≤ (n : ℤ) := by
        rw [hk]
        exact hsbox b hb
      have hbound := hlen a (arrowPath d a k) (hsbox a ha) htarget p hsimple hpgeo
      simpa [hplen] using hbound
    have hcard' : (s.card : ℝ) ≤ (k : ℝ) + 1 := by
      have hcard'' : s.card ≤ k + 1 := by simpa using hcard
      exact_mod_cast hcard''
    nlinarith
  · have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      exact hs ⟨x, hx⟩)
    simp [hs0]
    positivity

theorem box_card_lower_bound (n : ℕ) : (n + 1) ^ 2 ≤ (finite_box n).toFinset.card := by
  classical
  let f : Fin (n + 1) × Fin (n + 1) → ℤ × ℤ := fun ij => (ij.1.val, ij.2.val)
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
      (finite_box n).toFinset := by
    intro ij _
    apply (finite_box n).mem_toFinset.mpr
    have h1 : (ij.1.val : ℤ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp ij.1.isLt)
    have h2 : (ij.2.val : ℤ) ≤ n := by exact_mod_cast (Nat.lt_succ_iff.mp ij.2.isLt)
    have h1' : |(ij.1.val : ℤ)| ≤ (n : ℤ) := by
      simpa [abs_of_nonneg (Int.natCast_nonneg _)] using h1
    have h2' : |(ij.2.val : ℤ)| ≤ (n : ℤ) := by
      simpa [abs_of_nonneg (Int.natCast_nonneg _)] using h2
    exact max_le h1' h2'
  have hinj : Set.InjOn f (↑(Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) :
      Set (Fin (n + 1) × Fin (n + 1))) := by
    intro i _ j _ hij
    have hfst : (i.1.val : ℤ) = j.1.val := by
      simpa [f] using congrArg Prod.fst hij
    have hsnd : (i.2.val : ℤ) = j.2.val := by
      simpa [f] using congrArg Prod.snd hij
    apply Prod.ext
    · apply Fin.ext
      exact_mod_cast hfst
    · apply Fin.ext
      exact_mod_cast hsnd
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [pow_two] using hc

end AhlbergHoffman.A2.PartA

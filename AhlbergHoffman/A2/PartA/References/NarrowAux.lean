/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.CutAux
public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.NonAlternationAuxLines
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.A2.Core.Stationary
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.A2.PartA.References.NarrowAuxBasic
import all AhlbergHoffman.A2.PartA.References.NarrowAuxBasic

/-!
# Endpoint slopes, reference construction: narrow first-hit gaps

The first-hit estimate for a stationary compatible arrow field, with axial and diagonal normal
coordinates.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
private theorem firstHit_transverse_order_cut
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hcutstep : ∀ m j,
      transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (hcutcoord : ∀ m j,
      transverseCoord n (c m j) = transverseCoord n (c m 0) + j)
    (hn2 : n.2 = 1 ∨ n.2 = -1)
    {f g : ℕ → Z2} (hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)))
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hrootF : 0 ≤ normalCoord n (f 0) ∧ normalCoord n (f 0) ≤ cutThickness n)
    (hrootG : 0 ≤ normalCoord n (g 0) ∧ normalCoord n (g 0) ≤ cutThickness n)
    (hposF : ∀ k, 0 < k → cutThickness n < normalCoord n (f k))
    (hposG : ∀ k, 0 < k → cutThickness n < normalCoord n (g k))
    (htendF : Tendsto (fun k => normalCoord n (f k)) atTop atTop)
    (htendG : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hcoal : ∀ i j, f i = g j → ∀ r, f (i + r) = g (j + r))
    (hstart : transverseCoord n (f 0) < transverseCoord n (g 0))
    {m : ℤ} (hm : cutThickness n < m) :
    transverseCoord n (f (sInf {k : ℕ | normalCoord n (f k) = m})) ≤
      transverseCoord n (g (sInf {k : ℕ | normalCoord n (g k) = m})) := by
  have hstepF : ∀ k, |normalCoord n (f (k + 1)) - normalCoord n (f k)| ≤ 1 :=
    fun k => normalCoord_step_bound n hn (hf k)
  have hstepG : ∀ k, |normalCoord n (g (k + 1)) - normalCoord n (g k)| ≤ 1 :=
    fun k => normalCoord_step_bound n hn (hg k)
  have hd : 0 ≤ cutThickness n ∧ cutThickness n ≤ 1 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cutThickness]
  obtain ⟨kf, hkfeq, hkflevel, hkfbefore⟩ :=
    hit_normal_spec hstepF htendF (by omega : normalCoord n (f 0) ≤ m)
  obtain ⟨kg, hkgeq, hkglevel, hkgbefore⟩ :=
    hit_normal_spec hstepG htendG (by omega : normalCoord n (g 0) ≤ m)
  have hkfid : sInf {k : ℕ | normalCoord n (f k) = m} = kf := hfi hkfeq
  have hkgid : sInf {k : ℕ | normalCoord n (g k) = m} = kg := hgi hkgeq
  rw [hkfid, hkgid]
  have hrootF_eq : normalCoord n (f 0) = cutThickness n := by
    by_contra hne
    have hlt : normalCoord n (f 0) < cutThickness n := by omega
    have hst := hstepF 0
    rw [abs_le] at hst
    have hstep' : normalCoord n (f 1) ≤ normalCoord n (f 0) + 1 := by
      have hh' : normalCoord n (f 1) - normalCoord n (f 0) ≤ 1 := by
        simpa only [zero_add] using hst.2
      linarith
    have : normalCoord n (f 1) ≤ cutThickness n := by omega
    exact (not_lt_of_ge this) (hposF 1 (by omega))
  have hrootG_eq : normalCoord n (g 0) = cutThickness n := by
    by_contra hne
    have hlt : normalCoord n (g 0) < cutThickness n := by omega
    have hst := hstepG 0
    rw [abs_le] at hst
    have hstep' : normalCoord n (g 1) ≤ normalCoord n (g 0) + 1 := by
      have hh := hst.2
      have hh' : normalCoord n (g 1) - normalCoord n (g 0) ≤ 1 := by simpa only [zero_add] using hh
      linarith
    have : normalCoord n (g 1) ≤ cutThickness n := by omega
    exact (not_lt_of_ge this) (hposG 1 (by omega))
  have hbeforeF : ∀ j < kf, normalCoord n (f j) < m := by simpa [hkfid] using hkfbefore
  have hbeforeG : ∀ j < kg, normalCoord n (g j) < m := by simpa [hkgid] using hkgbefore
  have hkfpos : 0 < kf := by
    by_contra h
    have : normalCoord n (f kf) = normalCoord n (f 0) := by rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)]
    rw [hkflevel, hrootF_eq] at this
    omega
  have hkgpos : 0 < kg := by
    by_contra h
    have : normalCoord n (g kg) = normalCoord n (g 0) := by rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h)]
    rw [hkglevel, hrootG_eq] at this
    omega
  have hrootFBand : 0 ≤ normalCoord n (f 0) ∧ normalCoord n (f 0) ≤ cutThickness n := hrootF
  have hrootGBand : 0 ≤ normalCoord n (g 0) ∧ normalCoord n (g 0) ≤ cutThickness n := hrootG
  have hioBand : f 0 ∈ Set.range (c 0) := by
    rw [hrange 0]
    change 0 ≤ normalCoord n (f 0) ∧ normalCoord n (f 0) ≤ 0 + cutThickness n
    simpa using hrootFBand
  have hivBand : g 0 ∈ Set.range (c 0) := by
    rw [hrange 0]
    change 0 ≤ normalCoord n (g 0) ∧ normalCoord n (g 0) ≤ 0 + cutThickness n
    simpa using hrootGBand
  obtain ⟨io, hio⟩ := hioBand
  obtain ⟨iv, hiv⟩ := hivBand
  have hioiv : io < iv := by
    have h := hstart
    rw [← hio, ← hiv, hcutcoord 0 io, hcutcoord 0 iv] at h
    omega
  have hPband : f kf ∈ Set.range (c m) := by
    rw [hrange m]
    change m ≤ normalCoord n (f kf) ∧ normalCoord n (f kf) ≤ m + cutThickness n
    rw [hkflevel]
    exact ⟨le_rfl, by omega⟩
  have hQband : g kg ∈ Set.range (c m) := by
    rw [hrange m]
    change m ≤ normalCoord n (g kg) ∧ normalCoord n (g kg) ≤ m + cutThickness n
    rw [hkglevel]
    exact ⟨le_rfl, by omega⟩
  obtain ⟨ip, hip⟩ := hPband
  obtain ⟨iq, hiq⟩ := hQband
  by_contra hnot
  have hrev : transverseCoord n (g kg) < transverseCoord n (f kf) := by omega
  have hiqip : iq < ip := by
    have hcoord := hrev
    rw [← hip, ← hiq, hcutcoord m ip, hcutcoord m iq] at hcoord
    omega
  by_cases hmeet : ∃ i ≤ kf, ∃ j ≤ kg, f i = g j
  · obtain ⟨i, hik, j, hjl, heq⟩ := hmeet
    have heqhit : f kf = g kg := equal_first_hits_of_prefix_meeting
      hkflevel hkglevel hbeforeF hbeforeG hik hjl (hcoal i j heq)
    rw [heqhit] at hrev
    exact (lt_irrefl _ hrev)
  · have hdisjPrefix : ∀ i ≤ kf, ∀ j ≤ kg, f i ≠ g j := by
      intro i hi j hj hEq
      exact hmeet ⟨i, hi, j, hj, hEq⟩
    let a : ℕ → Z2 := fun k => c 0 (io - k)
    let b : ℕ → Z2 := fun k => c m (ip + k)
    let fwalk := Planar.seqWalk f hf 0 kf
    have hstartp : f 0 = a 0 := by simp [a, hio]
    have hendp : f (0 + kf) = b 0 := by simpa [b] using hip.symm
    let p : Planar.squareLattice.Walk (a 0) (b 0) := fwalk.copy hstartp hendp
    have hlen : p.length = kf := by simp [p, fwalk, Planar.length_seqWalk]
    have hfpath : fwalk.IsPath :=
      Planar.isPath_seqWalk f hf 0 kf (by
        intro r hr s hs he
        exact hfi (by simpa using he))
    have hpath : p.IsPath := by
      exact (SimpleGraph.Walk.isPath_copy fwalk hstartp hendp).2 hfpath
    have hgetVert : ∀ k ≤ kf, p.getVert k = f k := by
      intro k hk
      change (fwalk.copy hstartp hendp).getVert k = f k
      rw [SimpleGraph.Walk.getVert_copy]
      change (Planar.seqWalk f hf 0 kf).getVert k = f k
      rw [getVert_seqWalk f hf 0 kf k hk]
      simp
    have ha : Planar.IsRay Planar.squareLattice a := by
      refine ⟨?_, ?_⟩
      · intro k
        have h := (hline 0).adj (io - ((k + 1 : ℕ) : ℤ))
        have hidx : io - ((k + 1 : ℕ) : ℤ) + 1 = io - (k : ℤ) := by simp; omega
        rw [hidx] at h
        simpa [a] using h.symm
      · intro i j hij
        have heq : c 0 (io - (i : ℤ)) = c 0 (io - (j : ℤ)) := by simpa [a] using hij
        have h := (hline 0).injective heq
        have hcast : (i : ℤ) = j := by omega
        exact Nat.cast_injective hcast
    have hb : Planar.IsRay Planar.squareLattice b := by
      refine ⟨?_, ?_⟩
      · intro k
        have h := (hline m).adj (ip + (k : ℤ))
        simpa [b, Nat.cast_add, add_assoc] using h
      · intro i j hij
        have heq : c m (ip + (i : ℤ)) = c m (ip + (j : ℤ)) := by simpa [b] using hij
        have h := (hline m).injective heq
        have hcast : (i : ℤ) = j := by omega
        exact Nat.cast_injective hcast
    have hab : ∀ r s, a r ≠ b s := by
      intro r s heq
      have hlo : normalCoord n (a r) ≤ cutThickness n := by
        simpa [a] using (cut_mem_band n c hrange 0 (io - r)).2
      have hhi : m ≤ normalCoord n (b s) := by
        simpa [b] using (cut_mem_band n c hrange m (ip + s)).1
      rw [heq] at hlo
      omega
    have hA : ∀ k, k ≤ p.length → p.getVert k ∈ Set.range a → k = 0 := by
      intro k hk hmem
      obtain ⟨r, hr⟩ := hmem
      have hk' : k ≤ kf := by simpa [hlen] using hk
      have hget := hgetVert k hk'
      rw [hget] at hr
      have hfj' : f k = c 0 (io - r) := by simpa [a] using hr.symm
      by_cases hk0 : k = 0
      · subst k
        have hEq : c 0 io = c 0 (io - r) := hio.trans hfj'
        have hci := (hline 0).injective hEq
        have hr0 : r = 0 := by have := congrArg (fun z : ℤ => z) hci; omega
        subst r
        rfl
      · have hband := (cut_mem_band n c hrange 0 (io - r)).2
        have hpos := hposF k (by omega)
        rw [hfj'] at hpos
        omega
    have hB : ∀ k, k ≤ p.length → p.getVert k ∈ Set.range b → k = p.length := by
      intro k hk hmem
      obtain ⟨r, hr⟩ := hmem
      have hk' : k ≤ kf := by simpa [hlen] using hk
      have hget := hgetVert k hk'
      rw [hget] at hr
      have hfj' : f k = c m (ip + r) := by simpa [b] using hr.symm
      by_cases hkend : k = kf
      · subst k
        have hEq : c m ip = c m (ip + r) := hip.trans hfj'
        have hci := (hline m).injective hEq
        have hr0 : r = 0 := by omega
        subst r
        simp [hlen]
      · have hpre := hbeforeF k (by omega)
        have hband := (cut_mem_band n c hrange m (ip + r)).1
        rw [hfj'] at hpre
        omega
    have hbar : Planar.IsLine Planar.squareLattice (lineThroughPath (i := 0) (j := 0) p) :=
      isLine_lineThroughPath ha hb hab hpath hA hB
    have hcolumns : Planar.ColumnFinite (lineThroughPath (i := 0) (j := 0) p) :=
      columnFinite_lineThroughPath (columnFinite_cut_ray n hn c hline hrange hn2 0 io)
        (columnFinite_cut_ray_forward n hn c hline hrange hn2 m ip)
    let ℓ : ℤ → Z2 := lineThroughPath (i := 0) (j := 0) p
    have havoidLower : ∀ j, io < j → c 0 j ∉ Set.range ℓ := by
      intro j hij hjℓ
      obtain ⟨z, hz⟩ := hjℓ
      by_cases hzneg : z < 0
      · change lineThroughPath p z = c 0 j at hz
        have hzEq : z = -(z.natAbs : ℤ) := by omega
        rw [hzEq, lineThroughPath_neg] at hz
        have heq : c 0 j = c 0 (io - z.natAbs) := by simpa [a] using hz.symm
        have hci := (hline 0).injective heq
        omega
      · by_cases hzmid : z ≤ p.length
        · have hz' : ℓ z = p.getVert z.toNat := by
            change lineThroughPath p z = p.getVert z.toNat
            rw [lineThroughPath, ite_eq_right (by omega), ite_eq_left hzmid]
          rw [hz'] at hz
          have hget := hgetVert z.toNat (by simpa [hlen] using hzmid)
          have heq : f z.toNat = c 0 j := hget.symm.trans hz
          by_cases hz0 : z.toNat = 0
          · have hzEq : z = 0 := by omega
            subst z
            have hEq : c 0 j = c 0 io := heq.symm.trans hio.symm
            have hci := (hline 0).injective hEq
            omega
          · have hfqpos := hposF z.toNat (by omega)
            have hcband := (cut_mem_band n c hrange 0 j).2
            rw [heq] at hfqpos
            omega
        · have hz' : ℓ z = b ((z - p.length).toNat) := by
            change lineThroughPath p z = b ((z - p.length).toNat)
            have hzcast : z = (p.length : ℤ) + (z - p.length).toNat := by omega
            rw [hzcast, lineThroughPath_pos]
            simp
          rw [hz'] at hz
          have hcband := (cut_mem_band n c hrange 0 j).2
          have hbband := (cut_mem_band n c hrange m
            (ip + (z - p.length).toNat)).1
          have : c 0 j = c m (ip + (z - p.length).toNat) := by simpa [b] using hz.symm
          rw [this] at hcband
          omega
    have havoidUpper : ∀ j, j < ip → c m j ∉ Set.range ℓ := by
      intro j hij hjℓ
      obtain ⟨z, hz⟩ := hjℓ
      by_cases hzneg : z < 0
      · change lineThroughPath p z = c m j at hz
        have hzEq : z = -(z.natAbs : ℤ) := by omega
        rw [hzEq, lineThroughPath_neg] at hz
        have hcband := (cut_mem_band n c hrange m j).1
        have haband := (cut_mem_band n c hrange 0 (io - z.natAbs)).2
        have : c m j = c 0 (io - z.natAbs) := by simpa [a] using hz.symm
        rw [this] at hcband
        omega
      · by_cases hzmid : z ≤ p.length
        · have hz' : ℓ z = p.getVert z.toNat := by
            simp only [ℓ, lineThroughPath, ite_eq_right (by omega), ite_eq_left hzmid]
          rw [hz'] at hz
          have hget := hgetVert z.toNat (by simpa [hlen] using hzmid)
          have heq : f z.toNat = c m j := hget.symm.trans hz
          by_cases hzEnd : z.toNat = kf
          · have hzEq : z = p.length := by omega
            subst z
            have heq' : f kf = c m j := by simpa [hlen] using heq
            have hEq : c m ip = c m j := hip.trans heq'
            have hci := (hline m).injective hEq
            omega
          · have hpre := hbeforeF z.toNat (by omega)
            have hcband := (cut_mem_band n c hrange m j).1
            rw [heq] at hpre
            omega
        · have hz' : ℓ z = b ((z - p.length).toNat) := by
            change lineThroughPath p z = b ((z - p.length).toNat)
            have hzcast : z = (p.length : ℤ) + (z - p.length).toNat := by omega
            rw [hzcast, lineThroughPath_pos]
            simp
          rw [hz'] at hz
          have heq : c m j = c m (ip + (z - p.length).toNat) := by simpa [b] using hz.symm
          have hci := (hline m).injective heq
          omega
    have hleftNeighbor : Planar.IsLeftOf ℓ (c 0 (io + 1)) := by
      have hu0 := (hline 0).adj (io - 1)
      have huLine : Planar.squareLattice.Adj (c 0 (io - 1)) (c 0 io) := by
        convert hu0 using 1
        congr 1
        omega
      have hu : Planar.squareLattice.Adj (0, 0) (c 0 io - c 0 (io - 1)) := adj_sub huLine
      have hv : Planar.squareLattice.Adj (0, 0) (c 0 (io + 1) - c 0 io) :=
        adj_sub ((hline 0).adj io)
      have hp : Planar.squareLattice.Adj (0, 0) (f 1 - f 0) := adj_sub (hf 0)
      have htu : transverseCoord n (c 0 io - c 0 (io - 1)) = 1 := by
        have h := hcutstep 0 (io - 1)
        rw [show io - 1 + 1 = io by omega] at h
        rw [transverseCoord_sub]
        exact h
      have htv : transverseCoord n (c 0 (io + 1) - c 0 io) = 1 := by
        have h := hcutstep 0 io
        rw [transverseCoord_sub]
        exact h
      have hnu : normalCoord n (c 0 io - c 0 (io - 1)) = cutThickness n := by
        have hc : normalCoord n (c 0 io) = cutThickness n := by rw [hio]; exact hrootF_eq
        have h := cut_normal_step_of_end_upper n hn c hline hrange hcutstep 0 (io - 1)
          (by simpa [show io - 1 + 1 = io by omega] using hc)
        rw [show io - 1 + 1 = io by omega] at h
        rw [normalCoord_sub]
        exact h
      have hnv : normalCoord n (c 0 (io + 1) - c 0 io) = -cutThickness n := by
        have hc : normalCoord n (c 0 io) = cutThickness n := by rw [hio]; exact hrootF_eq
        have h := cut_normal_step_of_start_upper n hn c hline hrange hcutstep 0 io
          (by simpa using hc)
        rw [normalCoord_sub]
        exact h
      have hnp : normalCoord n (f 1 - f 0) = 1 := by
        have hs := hstepF 0
        simp only [zero_add] at hs
        rw [abs_le] at hs
        have hstep : normalCoord n (f 1) - normalCoord n (f 0) = 1 := by
          have hpos := hposF 1 (by omega)
          have hpos' : normalCoord n (f 0) < normalCoord n (f 1) := by
            rw [hrootF_eq]
            exact hpos
          omega
        rw [normalCoord_sub]
        exact hstep
      have ht := local_left_turn n hn (c 0 io - c 0 (io - 1))
        (c 0 (io + 1) - c 0 io) (f 1 - f 0) hu hv hp htu htv hnu hnv hnp
      have hℓ0 : ℓ 0 = c 0 io := by
        change lineThroughPath (i := 0) (j := 0) p 0 = c 0 io
        rw [lineThroughPath, ite_eq_right (by norm_num), ite_eq_left (by simp)]
        exact hgetVert 0 (by omega) |>.trans hio.symm
      have hℓ1 : ℓ 1 = f 1 := by
        change lineThroughPath (i := 0) (j := 0) p 1 = f 1
        rw [lineThroughPath, ite_eq_right (by norm_num), ite_eq_left (by have := hkfpos; omega)]
        exact hgetVert 1 (by omega)
      have hℓm1 : ℓ (-1) = c 0 (io - 1) := by
        change lineThroughPath (i := 0) (j := 0) p (-1) = c 0 (io - 1)
        rw [show (-1 : ℤ) = -(1 : ℕ) by norm_num, lineThroughPath_neg]
        simp [a]
      have hadj : Planar.squareLattice.Adj (ℓ 0) (c 0 (io + 1)) := by
        simpa [hℓ0] using (hline 0).adj io
      apply (Planar.isLeftOf_iff hbar hcolumns hadj (havoidLower (io + 1) (by omega))).2
      change Planar.CcwSBtw (ℓ 1 - ℓ 0) (c 0 (io + 1) - ℓ 0) (ℓ (-1) - ℓ 0)
      rw [hℓ1, hℓ0, hℓm1]
      rw [← hio] at ht
      have hneg : -(c 0 io - c 0 (io - 1)) = c 0 (io - 1) - c 0 io := by ext <;> ring
      rw [hneg] at ht
      exact ht
    have hleftStart : Planar.IsLeftOf ℓ (g 0) := by
      have hstepLine : ∀ j, Planar.squareLattice.Adj (c 0 j) (c 0 (j + 1)) := (hline 0).adj
      let N : ℕ := (iv - io - 1).toNat
      have hN : io + 1 + (N : ℤ) = iv := by dsimp [N]; omega
      rw [← hiv, ← hN]
      exact isLeftOf_cut_forward hstepLine havoidLower hleftNeighbor N
    have havoidG : ∀ j ≤ kg, g j ∉ Set.range ℓ := by
      intro j hj hjℓ
      by_cases hj0 : j = 0
      · subst j
        have hj' : g 0 = c 0 iv := by rw [← hiv]
        have hlinePoint := havoidLower iv hioiv
        apply hlinePoint
        rw [hj'] at hjℓ
        exact hjℓ
      · by_cases hjend : j = kg
        · subst j
          have hqband := (cut_mem_band n c hrange m iq).1
          have hqeq : g kg = c m iq := by rw [← hiq]
          have hnotline := havoidUpper iq hiqip
          exact hnotline (by rw [hqeq] at hjℓ; exact hjℓ)
        · have hjpos := hposG j (by omega)
          have hjpre := hbeforeG j (by omega)
          -- The prefix cannot meet the middle path because the two roots are compatible.
          obtain ⟨z, hz⟩ := hjℓ
          by_cases hzneg : z < 0
          · change lineThroughPath p z = g j at hz
            have hzEq : z = -(z.natAbs : ℤ) := by omega
            rw [hzEq, lineThroughPath_neg] at hz
            have hcband := (cut_mem_band n c hrange 0 (io - z.natAbs)).2
            have : g j = c 0 (io - z.natAbs) := by simpa [a] using hz.symm
            rw [← this] at hcband
            omega
          · by_cases hzmid : z ≤ p.length
            · have hz' : ℓ z = p.getVert z.toNat := by
                change lineThroughPath p z = p.getVert z.toNat
                rw [lineThroughPath, ite_eq_right (by omega), ite_eq_left hzmid]
              rw [hz'] at hz
              have hget := hgetVert z.toNat (by simpa [hlen] using hzmid)
              have heq : f z.toNat = g j := hget.symm.trans hz
              exact hdisjPrefix z.toNat (by simpa [hlen] using hzmid) j hj heq
            · have hz' : ℓ z = b ((z - p.length).toNat) := by
                change lineThroughPath p z = b ((z - p.length).toNat)
                have hzcast : z = (p.length : ℤ) + (z - p.length).toNat := by omega
                rw [hzcast, lineThroughPath_pos]
                simp
              rw [hz'] at hz
              have hcband := (cut_mem_band n c hrange m (ip + (z - p.length).toNat)).1
              have : g j = c m (ip + (z - p.length).toNat) := by simpa [b] using hz.symm
              rw [this] at hjpre
              omega
    let gwalk : Planar.squareLattice.Walk (g 0) (g kg) :=
      (Planar.seqWalk g hg 0 kg).copy rfl (by simp)
    have hqpath : ∀ z ∈ gwalk.support, z ∉ Set.range ℓ := by
      intro z hz
      have hz' : z ∈ (Planar.seqWalk g hg 0 kg).support := by
        simpa [gwalk, SimpleGraph.Walk.support_copy] using hz
      obtain ⟨j, hj, rfl⟩ := (Planar.mem_support_seqWalk_iff g hg 0 kg).1 hz'
      simpa only [zero_add] using havoidG j hj
    have hleftQ : Planar.IsLeftOf ℓ (g kg) := hleftStart.of_walk gwalk hqpath
    have hrightNeighbor : Planar.IsRightOf ℓ (c m (ip - 1)) := by
      have hu : Planar.squareLattice.Adj (0, 0) (c m ip - c m (ip - 1)) :=
        adj_sub (by
          have h := (hline m).adj (ip - 1)
          convert h using 1
          congr 1
          omega)
      have hv : Planar.squareLattice.Adj (0, 0) (c m (ip + 1) - c m ip) :=
        adj_sub ((hline m).adj ip)
      have hp : Planar.squareLattice.Adj (0, 0) (f kf - f (kf - 1)) :=
        adj_sub (by
          have h := hf (kf - 1)
          have hidx : kf - 1 + 1 = kf := Nat.sub_add_cancel (by omega)
          rw [hidx] at h
          exact h)
      have htu : transverseCoord n (c m ip - c m (ip - 1)) = 1 := by
        have h := hcutstep m (ip - 1)
        rw [show ip - 1 + 1 = ip by omega] at h
        rw [transverseCoord_sub]
        exact h
      have htv : transverseCoord n (c m (ip + 1) - c m ip) = 1 := by
        rw [transverseCoord_sub]
        exact hcutstep m ip
      have hnu : normalCoord n (c m ip - c m (ip - 1)) = -cutThickness n := by
        have hc : normalCoord n (c m ip) = m := by rw [hip]; exact hkflevel
        have h := cut_normal_step_of_end_lower n hn c hline hrange hcutstep m (ip - 1)
          (by simpa [show ip - 1 + 1 = ip by omega] using hc)
        rw [show ip - 1 + 1 = ip by omega] at h
        rw [normalCoord_sub]
        exact h
      have hnv : normalCoord n (c m (ip + 1) - c m ip) = cutThickness n := by
        have hc : normalCoord n (c m ip) = m := by rw [hip]; exact hkflevel
        have h := cut_normal_step_of_start_lower n hn c hline hrange hcutstep m ip hc
        rw [normalCoord_sub]
        exact h
      have hnp : normalCoord n (f kf - f (kf - 1)) = 1 := by
        have hs := hstepF (kf - 1)
        have hidx : kf - 1 + 1 = kf := Nat.sub_add_cancel (by omega)
        rw [hidx] at hs
        rw [abs_le] at hs
        have hbefore := hbeforeF (kf - 1) (by omega)
        have hstep : normalCoord n (f kf) - normalCoord n (f (kf - 1)) = 1 := by
          rw [hkflevel]
          linarith
        rw [normalCoord_sub]
        exact hstep
      have ht := local_right_turn n hn (c m ip - c m (ip - 1))
        (c m (ip + 1) - c m ip) (f kf - f (kf - 1)) hu hv hp htu htv hnu hnv hnp
      have hℓk : ℓ p.length = c m ip := by
        have hpos := lineThroughPath_pos p 0
        simpa [ℓ, b] using hpos.trans (by simp [b])
      have hℓkm1 : ℓ (p.length - 1) = f (kf - 1) := by
        change lineThroughPath (i := 0) (j := 0) p ((p.length : ℤ) - 1) = f (kf - 1)
        have harg : ((p.length - 1 : ℕ) : ℤ) = (p.length : ℤ) - 1 := by omega
        rw [← harg, lineThroughPath, ite_eq_right (by norm_num),
          ite_eq_left (by exact_mod_cast (Nat.sub_le p.length 1))]
        simp only [Int.toNat_natCast, hlen]
        exact hgetVert (kf - 1) (by omega)
      have hℓkp1 : ℓ (p.length + 1) = c m (ip + 1) := by
        change lineThroughPath (i := 0) (j := 0) p ((p.length : ℤ) + 1) = c m (ip + 1)
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num]
        rw [lineThroughPath_pos]
      have hadj : Planar.squareLattice.Adj (ℓ p.length) (c m (ip - 1)) := by
        simpa [hℓk, ← hip] using (hline m).adj (ip - 1) |>.symm
      apply (Planar.isRightOf_iff hbar hcolumns hadj (havoidUpper (ip - 1) (by omega))).2
      change Planar.CcwSBtw (ℓ (p.length - 1) - ℓ p.length)
        (c m (ip - 1) - ℓ p.length) (ℓ (p.length + 1) - ℓ p.length)
      rw [hℓkm1, hℓk, hℓkp1]
      have hnegF : -(f kf - f (kf - 1)) = f (kf - 1) - f kf := by ext <;> ring
      have hnegC : -(c m ip - c m (ip - 1)) = c m (ip - 1) - c m ip := by ext <;> ring
      rw [hnegF, hnegC] at ht
      rw [← hip] at ht
      exact ht
    have hrightQ : Planar.IsRightOf ℓ (g kg) := by
      let Ntop : ℕ := (ip - iq - 1).toNat
      have hNtopEq : ip - 1 - (Ntop : ℤ) = iq := by dsimp [Ntop]; omega
      have hrightQ' : Planar.IsRightOf ℓ (c m iq) := by
        rw [← hNtopEq]
        exact isRightOf_cut_backward (hline m).adj havoidUpper hrightNeighbor Ntop
      have hrightQ'' : Planar.IsRightOf ℓ (g kg) := by simpa [hiq] using hrightQ'
      exact hrightQ''
    exact (Planar.not_isLeftOf_and_isRightOf hbar hcolumns (g kg)) ⟨hleftQ, hrightQ⟩

private theorem firstHit_transverse_order_cut_all
    (n : Z2) (hn : n ∈ eightNormals) (c : ℤ → ℤ → Z2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hrange : ∀ m, Set.range (c m) =
      {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n})
    (hcutstep : ∀ m j,
      transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (hcutcoord : ∀ m j,
      transverseCoord n (c m j) = transverseCoord n (c m 0) + j)
    {f g : ℕ → Z2} (hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)))
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hrootF : 0 ≤ normalCoord n (f 0) ∧ normalCoord n (f 0) ≤ cutThickness n)
    (hrootG : 0 ≤ normalCoord n (g 0) ∧ normalCoord n (g 0) ≤ cutThickness n)
    (hposF : ∀ k, 0 < k → cutThickness n < normalCoord n (f k))
    (hposG : ∀ k, 0 < k → cutThickness n < normalCoord n (g k))
    (htendF : Tendsto (fun k => normalCoord n (f k)) atTop atTop)
    (htendG : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hcoal : ∀ i j, f i = g j → ∀ r, f (i + r) = g (j + r))
    (hstart : transverseCoord n (f 0) < transverseCoord n (g 0))
    {m : ℤ} (hm : cutThickness n < m) :
    transverseCoord n (f (sInf {k : ℕ | normalCoord n (f k) = m})) ≤
      transverseCoord n (g (sInf {k : ℕ | normalCoord n (g k) = m})) := by
  by_cases hn2 : n.2 = 1 ∨ n.2 = -1
  · exact firstHit_transverse_order_cut n hn c hline hrange hcutstep hcutcoord hn2
      hf hg hfi hgi hrootF hrootG hposF hposG htendF htendG hcoal hstart hm
  · have hn0 : n.2 = 0 := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with h | h | h | h | h | h | h | h
      all_goals
        have h2 := congrArg Prod.snd h
        omega
    have hn1 : n.1 = 1 ∨ n.1 = -1 := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with h | h | h | h | h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        omega
    let n' : Z2 := (-n.2, n.1)
    let c' : ℤ → ℤ → Z2 := fun a b => Planar.rot90 (c a b)
    let f' : ℕ → Z2 := fun k => Planar.rot90 (f k)
    let g' : ℕ → Z2 := fun k => Planar.rot90 (g k)
    have hn' : n' ∈ eightNormals := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
      rcases hn with h | h | h | h | h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [n', Prod.mk.injEq] at *
        omega
    have hn'2 : n'.2 = 1 ∨ n'.2 = -1 := by
      simp only [n']
      exact hn1
    have hnormal (z : Z2) : normalCoord n' (Planar.rot90 z) = normalCoord n z := by
      rcases z with ⟨x, y⟩
      simp [n', normalCoord, Planar.rot90]
      ring
    have htrans (z : Z2) : transverseCoord n' (Planar.rot90 z) = transverseCoord n z := by
      rcases z with ⟨x, y⟩
      simp [n', transverseCoord, Planar.rot90]
      ring
    have hthickness : cutThickness n' = cutThickness n := by
      simp [cutThickness, n', hn0]
    have hline' : ∀ a, Planar.IsLine Planar.squareLattice (c' a) := by
      intro a
      refine ⟨fun j => ?_, ?_⟩
      · simpa [c'] using Planar.rot90_adj_iff.mpr ((hline a).adj j)
      · intro i j hij
        have hc : Planar.rot90 (c a i) = Planar.rot90 (c a j) := by
          simpa [c'] using hij
        exact (hline a).injective (Planar.rot90.injective hc)
    have hrange' : ∀ a, Set.range (c' a) =
        {z | a ≤ normalCoord n' z ∧ normalCoord n' z ≤ a + cutThickness n'} := by
      intro a
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        change a ≤ normalCoord n' (Planar.rot90 (c a j)) ∧
          normalCoord n' (Planar.rot90 (c a j)) ≤ a + cutThickness n'
        rw [hnormal, hthickness]
        have hcRange : c a j ∈ Set.range (c a) := ⟨j, rfl⟩
        rw [hrange a] at hcRange
        exact hcRange
      · intro hz
        let y := Planar.rot90.symm z
        have hy : Planar.rot90 y = z := Equiv.apply_symm_apply Planar.rot90 z
        have hz' : a ≤ normalCoord n y ∧ normalCoord n y ≤ a + cutThickness n := by
          change a ≤ normalCoord n' z ∧ normalCoord n' z ≤ a + cutThickness n' at hz
          rw [← hy, hnormal y, hthickness] at hz
          exact hz
        have hyRange : y ∈ Set.range (c a) := by
          rw [hrange a]
          exact hz'
        obtain ⟨j, hj⟩ := hyRange
        refine ⟨j, ?_⟩
        change Planar.rot90 (c a j) = z
        rw [hj]
        exact hy
    have hcutstep' : ∀ a j,
        transverseCoord n' (c' a (j + 1)) - transverseCoord n' (c' a j) = 1 := by
      intro a j
      simpa only [c', htrans] using hcutstep a j
    have hcutcoord' : ∀ a j,
        transverseCoord n' (c' a j) = transverseCoord n' (c' a 0) + j := by
      intro a j
      simpa only [c', htrans] using hcutcoord a j
    have hf' : ∀ k, Planar.squareLattice.Adj (f' k) (f' (k + 1)) := by
      intro k
      exact Planar.rot90_adj_iff.mpr (hf k)
    have hg' : ∀ k, Planar.squareLattice.Adj (g' k) (g' (k + 1)) := by
      intro k
      exact Planar.rot90_adj_iff.mpr (hg k)
    have hfi' : Function.Injective f' := by
      intro i j hij
      apply hfi
      exact Planar.rot90.injective (by simpa [f'] using hij)
    have hgi' : Function.Injective g' := by
      intro i j hij
      apply hgi
      exact Planar.rot90.injective (by simpa [g'] using hij)
    have hrootF' : 0 ≤ normalCoord n' (f' 0) ∧
        normalCoord n' (f' 0) ≤ cutThickness n' := by
      change 0 ≤ normalCoord n' (Planar.rot90 (f 0)) ∧
        normalCoord n' (Planar.rot90 (f 0)) ≤ cutThickness n'
      rw [hnormal, hthickness]
      exact hrootF
    have hrootG' : 0 ≤ normalCoord n' (g' 0) ∧
        normalCoord n' (g' 0) ≤ cutThickness n' := by
      change 0 ≤ normalCoord n' (Planar.rot90 (g 0)) ∧
        normalCoord n' (Planar.rot90 (g 0)) ≤ cutThickness n'
      rw [hnormal, hthickness]
      exact hrootG
    have hposF' : ∀ k, 0 < k → cutThickness n' < normalCoord n' (f' k) := by
      intro k hk
      change cutThickness n' < normalCoord n' (Planar.rot90 (f k))
      rw [hnormal, hthickness]
      exact hposF k hk
    have hposG' : ∀ k, 0 < k → cutThickness n' < normalCoord n' (g' k) := by
      intro k hk
      change cutThickness n' < normalCoord n' (Planar.rot90 (g k))
      rw [hnormal, hthickness]
      exact hposG k hk
    have hnormFfun : (fun k => normalCoord n' (f' k)) =
        (fun k => normalCoord n (f k)) := by
      funext k
      change normalCoord n' (Planar.rot90 (f k)) = normalCoord n (f k)
      exact hnormal _
    have hnormGfun : (fun k => normalCoord n' (g' k)) =
        (fun k => normalCoord n (g k)) := by
      funext k
      change normalCoord n' (Planar.rot90 (g k)) = normalCoord n (g k)
      exact hnormal _
    have htendF' : Tendsto (fun k => normalCoord n' (f' k)) atTop atTop := by
      rw [hnormFfun]
      exact htendF
    have htendG' : Tendsto (fun k => normalCoord n' (g' k)) atTop atTop := by
      rw [hnormGfun]
      exact htendG
    have hcoal' : ∀ i j, f' i = g' j → ∀ r, f' (i + r) = g' (j + r) := by
      intro i j hij r
      apply congrArg Planar.rot90
      exact hcoal i j (Planar.rot90.injective (by simpa [f', g'] using hij)) r
    have hstart' : transverseCoord n' (f' 0) < transverseCoord n' (g' 0) := by
      change transverseCoord n' (Planar.rot90 (f 0)) <
        transverseCoord n' (Planar.rot90 (g 0))
      rw [htrans, htrans]
      exact hstart
    have hordered := firstHit_transverse_order_cut n' hn' c' hline' hrange'
      hcutstep' hcutcoord' hn'2 hf' hg' hfi' hgi' hrootF' hrootG' hposF' hposG'
      htendF' htendG' hcoal' hstart' (by simpa [hthickness] using hm)
    have hsetF : {k : ℕ | normalCoord n' (f' k) = m} =
        {k : ℕ | normalCoord n (f k) = m} := by
      ext k
      change normalCoord n' (Planar.rot90 (f k)) = m ↔
        normalCoord n (f k) = m
      rw [hnormal]
    have hsetG : {k : ℕ | normalCoord n' (g' k) = m} =
        {k : ℕ | normalCoord n (g k) = m} := by
      ext k
      change normalCoord n' (Planar.rot90 (g k)) = m ↔
        normalCoord n (g k) = m
      rw [hnormal]
    rw [hsetF, hsetG] at hordered
    simpa only [f', g', htrans] using hordered

private theorem normalCoord_nsmul (n z : Z2) (k : ℕ) :
    normalCoord n (k • z) = (k : ℤ) * normalCoord n z := by
  induction k with
  | zero => simp [normalCoord]
  | succ k ih =>
    rw [add_smul, one_smul, normalCoord_add, ih]
    push_cast
    ring

private theorem transverseCoord_nsmul (n z : Z2) (k : ℕ) :
    transverseCoord n (k • z) = k • transverseCoord n z := by
  induction k with
  | zero => simp [transverseCoord]
  | succ k ih =>
    change transverseCoord n (Nat.succ k • z) = Nat.succ k • transverseCoord n z
    rw [succ_nsmul, transverseCoord_add, ih]
    rw [← succ_nsmul]

private theorem normalCoord_upper_by_index
    (n : Z2) (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) :
    ∀ k, normalCoord n (g k) ≤ normalCoord n (g 0) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := normalCoord_step_bound n hn (hg k)
    rw [abs_le] at hs
    have hu : normalCoord n (g (k + 1)) ≤ normalCoord n (g k) + 1 := by omega
    omega

private theorem firstHit_index_eventually_ge
    (n : Z2) (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (htend : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hroot : normalCoord n (g 0) ≤ cutThickness n) :
    ∀ K : ℕ, ∀ᶠ m : ℕ in atTop,
      K ≤ sInf {k : ℕ | normalCoord n (g k) = (m : ℤ)} := by
  intro K
  have hthick : cutThickness n ≤ 1 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with h | h | h | h | h | h | h | h <;> simp [cutThickness, h]
  filter_upwards [eventually_ge_atTop (K + 2)] with m hm
  have hne : {k : ℕ | normalCoord n (g k) = (m : ℤ)}.Nonempty := exists_hit_normal
    (fun k => normalCoord_step_bound n hn (hg k)) htend (m := (m : ℤ)) (by omega)
  have hlevel : normalCoord n (g (sInf {k : ℕ | normalCoord n (g k) = (m : ℤ)})) = (m : ℤ) :=
    Nat.sInf_mem hne
  by_contra hK
  have hupper := normalCoord_upper_by_index n hn hg
    (sInf {k : ℕ | normalCoord n (g k) = (m : ℤ)})
  rw [hlevel] at hupper
  omega

private theorem firstHit_normal_level
    (n : Z2) (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (htend : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    {m : ℤ} (hroot : normalCoord n (g 0) ≤ m) :
    normalCoord n (g (sInf {k : ℕ | normalCoord n (g k) = m})) = m := by
  exact Nat.sInf_mem (exists_hit_normal
    (fun k => normalCoord_step_bound n hn (hg k)) htend hroot)

private theorem eventually_transverse_firstHit_bound
    (n : Z2) (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (htend : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hroot : normalCoord n (g 0) ≤ cutThickness n) {C : ℝ}
    (hbound : ∀ᶠ k : ℕ in atTop,
      |((transverseCoord n (g k) : ℤ) : ℝ)| ≤ C * (normalCoord n (g k) : ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      |((transverseCoord n (g (sInf {k : ℕ | normalCoord n (g k) = (m : ℤ)})) : ℤ) : ℝ)|
        ≤ C * m := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hbound
  filter_upwards [firstHit_index_eventually_ge n hn hg htend hroot K,
    eventually_ge_atTop (2 : ℕ)] with m hmK hm
  have hrootm : normalCoord n (g 0) ≤ (m : ℤ) := by
    have hthick : cutThickness n ≤ 1 := by
      simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with h | h | h | h | h | h | h | h <;> simp [cutThickness, h]
    omega
  have hlevel := firstHit_normal_level n hn hg htend hrootm
  have h := hK _ hmK
  have hcast : ((m : ℕ) : ℝ) = (m : ℝ) := by norm_num
  simpa [hlevel, hcast] using h

/-- First-hit gaps of two disjoint forward rays are sublinear along a subsequence almost surely. -/
theorem ae_narrow_first_hits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm)
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (o v : Z2)
    (hroot : ∀ x ∈ ({o, v} : Set Z2),
      0 ≤ normalCoord n x ∧ normalCoord n x ≤ cutThickness n)
    (horder : transverseCoord n o < transverseCoord n v) :
    let hit : (ℕ → Z2) → ℕ → Z2 :=
      fun g m => g (sInf {k : ℕ | normalCoord n (g k) = (m : ℤ)})
    ∀ᵐ w ∂Q, (Disjoint (Set.range (arrowPath (d w) o))
        (Set.range (arrowPath (d w) v)) ∧
      ∀ x ∈ ({o, v} : Set Z2), ∀ k : ℕ, 0 < k →
        cutThickness n < normalCoord n (arrowPath (d w) x k)) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop,
        ((abs ((hit (arrowPath (d w) v) m).1 - (hit (arrowPath (d w) o) m).1) +
          abs ((hit (arrowPath (d w) v) m).2 - (hit (arrowPath (d w) o) m).2) : ℤ) : ℝ)
          ≤ ε * m := by
  classical
  dsimp only
  let Good : Set Ω := {w | Disjoint (Set.range (arrowPath (d w) o))
      (Set.range (arrowPath (d w) v)) ∧
    ∀ x ∈ ({o, v} : Set Z2), ∀ k : ℕ, 0 < k →
      cutThickness n < normalCoord n (arrowPath (d w) x k)}
  let gap : Ω → ℕ → ℝ := fun w m =>
    ((abs ((arrowPath (d w) v
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) v k) = (m : ℤ)})).1 -
        (arrowPath (d w) o
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) o k) = (m : ℤ)})).1) +
      abs ((arrowPath (d w) v
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) v k) = (m : ℤ)})).2 -
        (arrowPath (d w) o
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) o k) = (m : ℤ)})).2) : ℤ) : ℝ)
  let gapAt : Ω → Z2 → Z2 → ℕ → ℝ := fun w x y m =>
    ((abs ((arrowPath (d w) y
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) y k) = (m : ℤ)})).1 -
        (arrowPath (d w) x
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) x k) = (m : ℤ)})).1) +
      abs ((arrowPath (d w) y
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) y k) = (m : ℤ)})).2 -
        (arrowPath (d w) x
          (sInf {k : ℕ | normalCoord n (arrowPath (d w) x k) = (m : ℤ)})).2) : ℤ) : ℝ)
  have hGoodMeas : MeasurableSet Good := by
    have hdisj : {w | Disjoint (Set.range (arrowPath (d w) o))
        (Set.range (arrowPath (d w) v))} =
        ⋂ i : ℕ, ⋂ j : ℕ,
          {w | arrowPath (d w) o i ≠ arrowPath (d w) v j} := by
      ext w
      simp [Set.disjoint_left, eq_comm]
    have hdisjMeas : MeasurableSet
        {w | Disjoint (Set.range (arrowPath (d w) o))
          (Set.range (arrowPath (d w) v))} := by
      rw [hdisj]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (measurableSet_eq_fun (measurable_arrowPath hd o i)
          (measurable_arrowPath hd v j)).compl
    have hfuture : {w | ∀ x ∈ ({o, v} : Set Z2), ∀ k : ℕ, 0 < k →
        cutThickness n < normalCoord n (arrowPath (d w) x k)} =
        ⋂ x : Z2, ⋂ hx : x ∈ ({o, v} : Set Z2), ⋂ k : ℕ,
          {w | 0 < k → cutThickness n < normalCoord n (arrowPath (d w) x k)} := by
      ext w
      simp
    have hfutureMeas : MeasurableSet
        {w | ∀ x ∈ ({o, v} : Set Z2), ∀ k : ℕ, 0 < k →
          cutThickness n < normalCoord n (arrowPath (d w) x k)} := by
      rw [hfuture]
      refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx =>
        MeasurableSet.iInter fun k => ?_
      by_cases hk : 0 < k
      · have hpath : Measurable fun w => arrowPath (d w) x k :=
            measurable_arrowPath hd x k
        have hlinear : Measurable fun z : Z2 => normalCoord n z := by fun_prop
        have hcoord : Measurable fun w => normalCoord n (arrowPath (d w) x k) :=
          hlinear.comp hpath
        simpa [hk] using measurableSet_lt measurable_const hcoord
      · have heq : {w | 0 < k → cutThickness n <
            normalCoord n (arrowPath (d w) x k)} = Set.univ := by
          ext w
          simp [hk]
        rw [heq]
        exact MeasurableSet.univ
    exact (hdisjMeas.inter hfutureMeas)
  have hhitO : ∀ m : ℕ, Measurable fun w =>
      arrowPath (d w) o (sInf {k : ℕ | normalCoord n (arrowPath (d w) o k) = (m : ℤ)}) := by
    intro m
    exact measurable_firstHit_normal n (m : ℤ)
      (fun k => measurable_arrowPath hd o k)
  have hhitV : ∀ m : ℕ, Measurable fun w =>
      arrowPath (d w) v (sInf {k : ℕ | normalCoord n (arrowPath (d w) v k) = (m : ℤ)}) := by
    intro m
    exact measurable_firstHit_normal n (m : ℤ)
      (fun k => measurable_arrowPath hd v k)
  have hgapMeas : ∀ m : ℕ, Measurable (fun w => gap w m) := by
    intro m
    dsimp [gap]
    have hO := hhitO m
    have hV := hhitV m
    fun_prop
  suffices hq : ∀ q : ℕ, ∀ᵐ w ∂Q, w ∈ Good →
      ∃ᶠ m : ℕ in atTop, gap w m ≤ 1 / ((q : ℝ) + 1) * m by
    filter_upwards [ae_all_iff.2 hq] with w hw hgood ε hε
    obtain ⟨q, hqε⟩ := exists_nat_one_div_lt hε
    exact (hw q hgood).mono fun m hm => hm.trans (by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right hqε.le hm0)
  intro q
  let ε : ℝ := 1 / ((q : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  by_contra hbad
  rw [ae_iff] at hbad
  let Bad : ℕ → Set Ω := fun N₀ => Good ∩
    ⋂ m : ℕ, {w | N₀ ≤ m → ε * m < gap w m}
  have hBadMeas : ∀ N₀ : ℕ, MeasurableSet (Bad N₀) := by
    intro N₀
    refine hGoodMeas.inter (MeasurableSet.iInter fun m => ?_)
    by_cases hm : N₀ ≤ m
    · have heq : {w | N₀ ≤ m → ε * m < gap w m} =
          {w | ε * m < gap w m} := by
        ext w
        simp [hm]
      rw [heq]
      exact measurableSet_lt measurable_const (hgapMeas m)
    · have heq : {w | N₀ ≤ m → ε * m < gap w m} = Set.univ := by
        ext w
        simp [hm]
      rw [heq]
      exact MeasurableSet.univ
  have hBadPos : ∃ N₀ : ℕ, Q (Bad N₀) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hbad (measure_mono_null (fun w hw => ?_) (measure_iUnion_null hall))
    simp only [mem_ofPred_eq, not_imp, Filter.not_frequently, not_le] at hw
    obtain ⟨hgood, hevent⟩ := hw
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
    exact mem_iUnion.2 ⟨N₀, hgood, mem_iInter.2 fun m hm => hN₀ m hm⟩
  obtain ⟨N₀, hN₀⟩ := hBadPos
  let : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  let tangent : Z2 := (-n.2, n.1)
  let rootGap : ℤ := transverseCoord n v - transverseCoord n o
  let stride : ℤ := rootGap + 1
  let shift : Z2 := stride • tangent
  have hrootGap : 0 < rootGap := by dsimp [rootGap]; omega
  have hstride : rootGap < stride := by dsimp [stride]; omega
  have hnormShift : normalCoord n shift = 0 := by
    simp [shift, tangent, normalCoord, Prod.smul_mk]
    ring
  have htransShift : transverseCoord n shift =
      stride * (n.1 * n.1 + n.2 * n.2) := by
    simp [shift, tangent, transverseCoord, Prod.smul_mk]
    ring
  have hnormsq : 1 ≤ n.1 * n.1 + n.2 * n.2 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htransShiftLower : rootGap < transverseCoord n shift := by
    rw [htransShift]
    exact lt_of_lt_of_le hstride (by
      simpa using mul_le_mul_of_nonneg_left hnormsq (hrootGap.trans hstride).le)
  have hnormalTrend := normal_tendsto_of_good_ray hP μ hE r hr hgeo hdir n hcone
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  have hrec := (MeasurePreserving.conservative (hE.measurePreserving_act shift)).ae_mem_imp_frequently_image_mem
    (hBadMeas N₀).nullMeasurableSet
  have hfull : ∀ᵐ w ∂Q,
      (∀ z x, d (τ z w) x = d w (x + z)) ∧
      (∀ x, arrowPath (d w) x ∈ rays (π w) x) ∧
      (∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) ∧
      (∀ x, Tendsto (fun k => normalCoord n (arrowPath (d w) x k)) atTop atTop) ∧
      IsMetricConfig (π w) := by
    exact hcov.and (hgeo.and (hdir.and (hnormalTrend.and hmetric)))
  have hsample := (frequently_ae_mem_iff.2 hN₀).and_eventually (hrec.and hfull)
  obtain ⟨w, hwBad, hwrec, hwfull⟩ := hsample.exists
  have hwcov := hwfull.1
  have hwgeo := hwfull.2.1
  have hwdir := hwfull.2.2.1
  have hwnormal := hwfull.2.2.2.1
  have hwmetric := hwfull.2.2.2.2
  have hret := hwrec hwBad
  have hnext : ∀ k : ℕ, ∃ j, k ≤ j ∧ (τ shift)^[j] w ∈ Bad N₀ := by
    intro k
    exact (frequently_atTop.1 hret) k
  choose next hnextLe hnextBad using hnext
  let ks : ℕ → ℕ := fun i => Nat.rec (next 0) (fun _ k => next (k + 1)) i
  have hks0 : ks 0 = next 0 := rfl
  have hks : ∀ i, ks (i + 1) = next (ks i + 1) := fun _ => rfl
  have hksBad : ∀ i, (τ shift)^[ks i] w ∈ Bad N₀ := by
    intro i
    induction i with
    | zero => rw [hks0]; exact hnextBad 0
    | succ i ih => rw [hks]; exact hnextBad _
  have hksStep : ∀ i, ks i + 1 ≤ ks (i + 1) := by
    intro i
    rw [hks]
    exact hnextLe _
  let z : ℕ → Z2 := fun i => ks i • shift
  have hstate : ∀ i, (τ shift)^[ks i] w = τ (z i) w := by
    intro i
    rw [hE.iterate_act]
  have hnormalZ : ∀ i, normalCoord n (z i) = 0 := by
    intro i
    change normalCoord n (ks i • shift) = 0
    rw [normalCoord_nsmul n shift (ks i), hnormShift]
    simp
  have htransZ : ∀ i, transverseCoord n (z i) = ks i • transverseCoord n shift := by
    intro i
    change transverseCoord n (ks i • shift) = ks i • transverseCoord n shift
    exact transverseCoord_nsmul n shift (ks i)
  have htransZcast (i : ℕ) :
      transverseCoord n (z i) = Int.ofNat (ks i) * transverseCoord n shift := by
    rw [htransZ]
    norm_num [nsmul_eq_mul]
  have hPathShift (i : ℕ) (x : Z2) (k : ℕ) :
      arrowPath (d (τ (z i) w)) x k = arrowPath (d w) (x + z i) k - z i := by
    exact arrowPath_covariant (fun y => hwcov (z i) y) x k
  have hHitShift (i : ℕ) (x : Z2) (m : ℕ) :
      arrowPath (d (τ (z i) w)) x
        (sInf {k : ℕ | normalCoord n (arrowPath (d (τ (z i) w)) x k) = (m : ℤ)}) =
      arrowPath (d w) (x + z i)
        (sInf {k : ℕ | normalCoord n (arrowPath (d w) (x + z i) k) = (m : ℤ)}) - z i := by
    have hsets : {k : ℕ | normalCoord n (arrowPath (d (τ (z i) w)) x k) = (m : ℤ)} =
        {k : ℕ | normalCoord n (arrowPath (d w) (x + z i) k) = (m : ℤ)} := by
      ext k
      change normalCoord n (arrowPath (d (τ (z i) w)) x k) = (m : ℤ) ↔
        normalCoord n (arrowPath (d w) (x + z i) k) = (m : ℤ)
      rw [hPathShift i x k, normalCoord_sub, hnormalZ, sub_zero]
    rw [hsets]
    exact hPathShift i x _
  have hgapShift (i m : ℕ) :
      gap (τ (z i) w) m = gapAt w (o + z i) (v + z i) m := by
    dsimp [gap, gapAt]
    rw [hHitShift i v m, hHitShift i o m]
    have hfst (a b : Z2) (c : Z2) : (a - c).1 - (b - c).1 = a.1 - b.1 := by
      simp only [Prod.fst_sub]
      ring
    have hsnd (a b : Z2) (c : Z2) : (a - c).2 - (b - c).2 = a.2 - b.2 := by
      simp only [Prod.snd_sub]
      ring
    rw [hfst, hsnd]
  have hBadAt (i m : ℕ) (hm : N₀ ≤ m) :
      ε * m < gapAt w (o + z i) (v + z i) m := by
    have hmem := hksBad i
    rw [hstate i] at hmem
    have hbad : ε * m < gap (τ (z i) w) m := by
      have hparts := hmem.2
      exact mem_iInter.1 hparts m hm
    rw [hgapShift i m] at hbad
    exact hbad
  let f : ℕ → ℕ → Z2 := fun i k => arrowPath (d w) (o + z i) k
  let g : ℕ → ℕ → Z2 := fun i k => arrowPath (d w) (v + z i) k
  have hrootF (i : ℕ) :
      0 ≤ normalCoord n (f i 0) ∧ normalCoord n (f i 0) ≤ cutThickness n := by
    have ho := hroot o (by simp)
    simpa [f, arrowPath_zero, normalCoord_add, hnormalZ] using ho
  have hrootG (i : ℕ) :
      0 ≤ normalCoord n (g i 0) ∧ normalCoord n (g i 0) ≤ cutThickness n := by
    have hv := hroot v (by simp)
    simpa [g, arrowPath_zero, normalCoord_add, hnormalZ] using hv
  have hposF (i k : ℕ) (hk : 0 < k) :
      cutThickness n < normalCoord n (f i k) := by
    have hgoodState := (hksBad i).1
    rw [hstate i] at hgoodState
    have hfuture := hgoodState.2 o (by simp) k hk
    rw [hPathShift i o k] at hfuture
    rw [normalCoord_sub, hnormalZ, sub_zero] at hfuture
    exact hfuture
  have hposG (i k : ℕ) (hk : 0 < k) :
      cutThickness n < normalCoord n (g i k) := by
    have hgoodState := (hksBad i).1
    rw [hstate i] at hgoodState
    have hfuture := hgoodState.2 v (by simp) k hk
    rw [hPathShift i v k] at hfuture
    rw [normalCoord_sub, hnormalZ, sub_zero] at hfuture
    exact hfuture
  obtain ⟨c, ell, hellLo, hellHi, hc00, hline, hrange, hperiod, hdist⟩ :=
    exists_periodic_minimal_cut n hn
  have hcutstep := cut_transverse_step n hn c ell ⟨hellLo, hellHi⟩ hperiod hdist hline
  have hcutcoord := cut_transverse_coord n c hcutstep
  have hRay (x : Z2) : Planar.IsRay Planar.squareLattice (arrowPath (d w) x) :=
    Glue.isRay_planar hwmetric.1 (hwgeo x).2
  have hAdj (x : Z2) (k : ℕ) :
      Planar.squareLattice.Adj (arrowPath (d w) x k) (arrowPath (d w) x (k + 1)) :=
    (hRay x).adj k
  have hInjective (x : Z2) : Function.Injective (arrowPath (d w) x) :=
    (hRay x).injective
  have hDirected (x : Z2) : R418.IsDirectedIn (contactArc μ r) (arrowPath (d w) x) :=
    R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hwmetric.1 (hwgeo x).2) (hwdir x)
  obtain ⟨C, hC, hconePath⟩ := transverse_bound_of_directed hr n hn hcone
  have hOrderHit (x y : Z2)
      (hxroot : 0 ≤ normalCoord n x ∧ normalCoord n x ≤ cutThickness n)
      (hyroot : 0 ≤ normalCoord n y ∧ normalCoord n y ≤ cutThickness n)
      (hxpos : ∀ k, 0 < k → cutThickness n < normalCoord n (arrowPath (d w) x k))
      (hypos : ∀ k, 0 < k → cutThickness n < normalCoord n (arrowPath (d w) y k))
      (hxy : transverseCoord n x < transverseCoord n y)
      {m : ℤ} (hm : cutThickness n < m) :
      transverseCoord n (arrowPath (d w) x
        (sInf {k : ℕ | normalCoord n (arrowPath (d w) x k) = m})) ≤
      transverseCoord n (arrowPath (d w) y
        (sInf {k : ℕ | normalCoord n (arrowPath (d w) y k) = m})) := by
    exact firstHit_transverse_order_cut_all n hn c hline hrange hcutstep hcutcoord
      (hAdj x) (hAdj y) (hInjective x) (hInjective y) hxroot hyroot hxpos hypos
      (hwnormal x) (hwnormal y)
      (fun i j hij r => arrowPath_coalesces_of_meeting (d w) x y hij r) hxy hm
  have hPathCone (x : Z2) : ∀ᶠ k : ℕ in atTop,
      |((transverseCoord n (arrowPath (d w) x k) : ℤ) : ℝ)| ≤
        C * (normalCoord n (arrowPath (d w) x k) : ℝ) := hconePath _ (hDirected x)
  have hFirstConeF (i : ℕ) : ∀ᶠ m : ℕ in atTop,
      |((transverseCoord n (f i (sInf {k : ℕ | normalCoord n (f i k) = (m : ℤ)})) : ℤ) : ℝ)|
        ≤ C * m := by
    apply eventually_transverse_firstHit_bound n hn (hAdj (o + z i)) (hwnormal (o + z i))
      ?_ (hPathCone (o + z i))
    simpa [f, arrowPath_zero, normalCoord_add, hnormalZ] using
      (hroot o (by simp)).2
  have hFirstConeG (i : ℕ) : ∀ᶠ m : ℕ in atTop,
      |((transverseCoord n (g i (sInf {k : ℕ | normalCoord n (g i k) = (m : ℤ)})) : ℤ) : ℝ)|
        ≤ C * m := by
    apply eventually_transverse_firstHit_bound n hn (hAdj (v + z i)) (hwnormal (v + z i))
      ?_ (hPathCone (v + z i))
    simpa [g, arrowPath_zero, normalCoord_add, hnormalZ] using
      (hroot v (by simp)).2
  have hWithin (i : ℕ) {m : ℤ} (hm : cutThickness n < m) :
      transverseCoord n (f i (sInf {k : ℕ | normalCoord n (f i k) = m})) ≤
        transverseCoord n (g i (sInf {k : ℕ | normalCoord n (g i k) = m})) := by
    apply hOrderHit (o + z i) (v + z i)
      (by simpa [f, arrowPath_zero, normalCoord_add, hnormalZ] using hroot o (by simp))
      (by simpa [g, arrowPath_zero, normalCoord_add, hnormalZ] using hroot v (by simp))
      (fun k hk => by
        have hz := hposF i k hk
        simpa [f] using hz)
      (fun k hk => by
        have hz := hposG i k hk
        simpa [g] using hz)
      (by
        rw [transverseCoord_add, transverseCoord_add]
        linarith)
      hm
  have hCross (i : ℕ) {m : ℤ} (hm : cutThickness n < m) :
      transverseCoord n (g i (sInf {k : ℕ | normalCoord n (g i k) = m})) ≤
        transverseCoord n (f (i + 1) (sInf {k : ℕ | normalCoord n (f (i + 1) k) = m})) := by
    apply hOrderHit (v + z i) (o + z (i + 1))
      (by simpa [g, arrowPath_zero, normalCoord_add, hnormalZ] using hroot v (by simp))
      (by simpa [f, arrowPath_zero, normalCoord_add, hnormalZ] using hroot o (by simp))
      (fun k hk => by simpa [g] using hposG i k hk)
      (fun k hk => by simpa [f] using hposF (i + 1) k hk)
      (by
        rw [transverseCoord_add, transverseCoord_add, htransZcast i,
          htransZcast (i + 1)]
        have hcount : Int.ofNat (ks i) + 1 ≤ Int.ofNat (ks (i + 1)) := by
          calc
            Int.ofNat (ks i) + 1 = Int.ofNat (ks i + 1) := by simp
            _ ≤ Int.ofNat (ks (i + 1)) := Int.ofNat_le.mpr (hksStep i)
        have hTpos : 0 < transverseCoord n shift := lt_trans hrootGap htransShiftLower
        have hmul := mul_le_mul_of_nonneg_right hcount (le_of_lt hTpos)
        linarith only [htransShiftLower, hmul])
      hm
  let FH : ℕ → ℕ → Z2 := fun i m =>
    f i (sInf {k : ℕ | normalCoord n (f i k) = (m : ℤ)})
  let GH : ℕ → ℕ → Z2 := fun i m =>
    g i (sInf {k : ℕ | normalCoord n (g i k) = (m : ℤ)})
  let A : ℕ → ℕ → ℝ := fun i m => (transverseCoord n (FH i m) : ℝ)
  let B : ℕ → ℕ → ℝ := fun i m => (transverseCoord n (GH i m) : ℝ)
  have hlevelF (i m : ℕ) (hm : cutThickness n < (m : ℤ)) :
      normalCoord n (FH i m) = (m : ℤ) := by
    dsimp [FH]
    apply firstHit_normal_level n hn (hAdj (o + z i)) (hwnormal (o + z i))
    have hrooti := hrootF i
    simpa [f, arrowPath_zero] using le_trans hrooti.2 hm.le
  have hlevelG (i m : ℕ) (hm : cutThickness n < (m : ℤ)) :
      normalCoord n (GH i m) = (m : ℤ) := by
    dsimp [GH]
    apply firstHit_normal_level n hn (hAdj (v + z i)) (hwnormal (v + z i))
    have hrooti := hrootG i
    simpa [g, arrowPath_zero] using le_trans hrooti.2 hm.le
  have hbadGap (i m : ℕ) (hmN₀ : N₀ ≤ m)
      (hm : cutThickness n < (m : ℤ)) :
      ε * (m : ℝ) < B i m - A i m := by
    have hbad := hBadAt i m hmN₀
    dsimp [gapAt] at hbad
    have hL1 := l1_eq_abs_transverse_of_normal_eq n (FH i m) (GH i m) hn
      (by rw [hlevelF i m hm, hlevelG i m hm])
    dsimp [FH, GH, f, g] at hL1
    rw [hL1] at hbad
    have horderHit := hWithin i hm
    have hnonneg : 0 ≤ transverseCoord n (GH i m) - transverseCoord n (FH i m) := by
      exact sub_nonneg.mpr horderHit
    rw [Int.cast_abs, Int.cast_sub] at hbad
    have hnonnegR : (0 : ℝ) ≤ (transverseCoord n (GH i m) : ℝ) -
        (transverseCoord n (FH i m) : ℝ) := by exact_mod_cast hnonneg
    rw [abs_of_nonneg hnonnegR] at hbad
    simpa [A, B, FH, GH] using hbad
  have hpairOrder (i m : ℕ) (hm : cutThickness n < (m : ℤ)) :
      A i m ≤ B i m := by
    dsimp [A, B, FH, GH]
    exact_mod_cast hWithin i hm
  have hcrossOrder (i m : ℕ) (hm : cutThickness n < (m : ℤ)) :
      B i m ≤ A (i + 1) m := by
    dsimp [A, B, FH, GH]
    exact_mod_cast hCross i hm
  have hchain : ∀ j m : ℕ, N₀ ≤ m → cutThickness n < (m : ℤ) →
      ((j : ℝ) + 1) * (ε * m) < B j m - A 0 m := by
    intro j
    induction j with
    | zero =>
      intro m hN hm
      simpa using hbadGap 0 m hN hm
    | succ j ih =>
      intro m hN hm
      have hprev := ih m hN hm
      have hgap := hbadGap (j + 1) m hN hm
      have hcross := hcrossOrder j m hm
      push_cast at hprev ⊢
      dsimp [B, A] at hprev hgap hcross ⊢
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hFirstConeF 0)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (hFirstConeG K)
  have hKmul : 2 * C < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hK
  have hthick : cutThickness n ≤ 1 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [cutThickness]
  let m : ℕ := N₀ + M₁ + M₂ + K + 3
  have hmN₀ : N₀ ≤ m := by dsimp [m]; omega
  have hmM₁ : M₁ ≤ m := by dsimp [m]; omega
  have hmM₂ : M₂ ≤ m := by dsimp [m]; omega
  have hmCut : cutThickness n < (m : ℤ) := by dsimp [m]; omega
  have hboundF := hM₁ m hmM₁
  have hboundG := hM₂ m (by omega)
  have hchainK := hchain K m hmN₀ hmCut
  have hmPos : (0 : ℝ) < m := by dsimp [m]; positivity
  have hupper : B K m - A 0 m ≤ 2 * C * m := by
    have hF := hboundF
    have hG := hboundG
    have hF' : -C * m ≤ A 0 m := by
      dsimp [A, FH]
      linarith only [(abs_le.mp hF).1]
    have hG' : B K m ≤ C * m := by
      dsimp [B, GH]
      exact (abs_le.mp hG).2
    linarith
  have hKplus : (K : ℝ) * ε * m < ((K : ℝ) + 1) * (ε * m) := by
    linarith only [mul_pos hε hmPos]
  have hscale : 2 * C * m < ((K : ℝ) + 1) * (ε * m) := by
    have hmul := mul_lt_mul_of_pos_right hKmul hmPos
    linarith only [hmul, hKplus]
  have := hchainK
  linarith [hchainK, hupper, hscale]

end AhlbergHoffman.A2.PartA

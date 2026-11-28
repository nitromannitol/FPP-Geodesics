/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.CompactnessAux
import AhlbergHoffman.R413.Travel.Lemma4

/-!
# Limits of finite geodesics through a marked vertex

A sequence of finite geodesics with a marked vertex whose distances to both endpoints tend to
infinity has a subsequence converging on every finite interval to a bigeodesic. A fixed forward
prefix shared by the finite geodesics is retained by the limit.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

/-- The two-sided path read from a finite walk at a marked index. Values beyond either endpoint
are clamped by `Walk.getVert`. -/
def centeredFiniteWalk {u v : ℤ × ℤ} (p : grid.Walk u v) (j : ℕ) (k : ℤ) : ℤ × ℤ :=
  if 0 ≤ k then p.getVert (j + k.toNat) else p.getVert (j - k.natAbs)

theorem centeredFiniteWalk_eq_getVert {u v : ℤ × ℤ} (p : grid.Walk u v) (j : ℕ) {k : ℤ}
    (hk : 0 ≤ (j : ℤ) + k) :
    centeredFiniteWalk p j k = p.getVert ((j : ℤ) + k).toNat := by
  by_cases hkn : 0 ≤ k
  · have hnat : ((j : ℤ) + k).toNat = j + k.toNat := by
      have hcast : (((j : ℤ) + k).toNat : ℤ) = ((j + k.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hk, Nat.cast_add, Int.toNat_of_nonneg hkn]
      exact_mod_cast hcast
    simp [centeredFiniteWalk, hkn, hnat]
  · have hkn' : k ≤ 0 := le_of_not_ge hkn
    have hcast : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hkn'
    have hsub : k.natAbs ≤ j := by omega
    have hnat : ((j : ℤ) + k).toNat = j - k.natAbs := by
      have hcast' : (((j : ℤ) + k).toNat : ℤ) = ((j - k.natAbs : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hk, Nat.cast_sub hsub, hcast]
        ring
      exact_mod_cast hcast'
    simp [centeredFiniteWalk, hkn, hnat]

@[simp]
theorem centeredFiniteWalk_nat {u v : ℤ × ℤ} (p : grid.Walk u v) (j i : ℕ) :
    centeredFiniteWalk p j (i : ℤ) = p.getVert (j + i) := by
  simp [centeredFiniteWalk]

/-- A geodesic subwalk between two indexed vertices of a finite geodesic. -/
def finiteGeodesicSegment {u v : ℤ × ℤ} (p : grid.Walk u v) (a b : ℕ)
    (hab : a ≤ b) : grid.Walk (p.getVert a) (p.getVert b) :=
  ((p.drop a).take (b - a)).copy rfl (by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hab])

theorem finiteGeodesicSegment_getVert {u v : ℤ × ℤ} (p : grid.Walk u v) {a b i : ℕ}
    (hab : a ≤ b) (hi : i ≤ b - a) :
    (finiteGeodesicSegment p a b hab).getVert i = p.getVert (a + i) := by
  simp [finiteGeodesicSegment, SimpleGraph.Walk.getVert_copy,
    SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert, min_eq_right hi]

theorem isGeodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} {p : grid.Walk u v}
    (hu : u = u') (hv : v = v') (hp : IsGeodesic ω p) :
    IsGeodesic ω (p.copy hu hv) := by
  cases hu
  cases hv
  exact hp

theorem finiteGeodesicSegment_length {u v : ℤ × ℤ} {p : grid.Walk u v}
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (finiteGeodesicSegment p a b hab).length = b - a := by
  simp [finiteGeodesicSegment, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
  omega

theorem isGeodesic_finiteGeodesicSegment {ω : Config} {u v : ℤ × ℤ}
    {p : grid.Walk u v} (hp : IsGeodesic ω p) {a b : ℕ} (hab : a ≤ b)
    : IsGeodesic ω (finiteGeodesicSegment p a b hab) := by
  have htake := R418.Trap.isGeodesic_take (R418.Trap.isGeodesic_drop hp a) (b - a)
  have hend : (p.drop a).getVert (b - a) = p.getVert b := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hab]
  exact isGeodesic_copy rfl hend htake

theorem centeredFiniteWalk_mem_biPathBox {x u v : ℤ × ℤ} (p : grid.Walk u v)
    {j : ℕ} (hj : j ≤ p.length) (hroot : p.getVert j = x) :
    centeredFiniteWalk p j ∈ biPathBox x := by
  intro k _
  cases k with
  | ofNat n =>
      let q := (p.drop j).copy hroot rfl
      have hq := R418.Trap.getVert_mem_pathBox q n (mem_univ n)
      simpa [biPathBox, R418.Trap.pathBox, centeredFiniteWalk, q,
        SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert] using hq
  | negSucc n =>
      let q := (p.take j).reverse.copy hroot rfl
      have hq := R418.Trap.getVert_mem_pathBox q (n + 1) (mem_univ (n + 1))
      simpa [biPathBox, R418.Trap.pathBox, centeredFiniteWalk, q,
        SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.take_getVert, min_eq_left hj] using hq

/-- The coordinate sup-distance from the root to the endpoint of a walk is at most its length. -/
theorem supDist_le_walkLength {x y : ℤ × ℤ} (p : grid.Walk x y) :
    max |(y - x).1| |(y - x).2| ≤ (p.length : ℤ) := by
  have hbox := R418.Trap.getVert_mem_pathBox p p.length (mem_univ p.length)
  have hcoord : |y.1 - x.1| ≤ (p.length : ℤ) ∧ |y.2 - x.2| ≤ (p.length : ℤ) := by
    simpa [R418.Trap.pathBox, SimpleGraph.Walk.getVert_length] using hbox
  change max |y.1 - x.1| |y.2 - x.2| ≤ (p.length : ℤ)
  exact max_le hcoord.1 hcoord.2

/-- A limit of finite geodesics marked at indices escaping in both directions is a bigeodesic.
If all walks share a fixed forward prefix at their marked indices, the limit has that prefix. -/
theorem exists_bigeodesic_limit_of_finite_geodesics {ω : Config} {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} {m : ℕ} {u v : ℕ → ℤ × ℤ}
    (p : ∀ n, grid.Walk (u n) (v n)) (j : ℕ → ℕ)
    (hj : ∀ n, j n ≤ (p n).length)
    (hroot : ∀ n, (p n).getVert (j n) = x)
    (hgeo : ∀ n, IsGeodesic ω (p n))
    (hleft : ∀ K, ∀ᶠ n in atTop, K ≤ j n)
    (hright : ∀ K, ∀ᶠ n in atTop, K ≤ (p n).length - j n)
    (hprefix : ∀ n i, i ≤ m → (p n).getVert (j n + i) = g i) :
    ∃ L : ℤ → ℤ × ℤ, IsBigeodesic ω L ∧ L 0 = x ∧ ∀ i ≤ m, L i = g i := by
  let F : ℕ → ℤ → ℤ × ℤ := fun n => centeredFiniteWalk (p n) (j n)
  have hbox : ∀ n, F n ∈ biPathBox x := by
    intro n
    exact centeredFiniteWalk_mem_biPathBox (p n) (hj n) (hroot n)
  obtain ⟨L, -, φ, hφ, hconv⟩ := (isCompact_biPathBox x).tendsto_subseq hbox
  have hφle : ∀ n, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hlt : φ n < φ (n + 1) := hφ (by omega)
        omega
  have hcoord (k : ℤ) : ∀ᶠ n in atTop, F (φ n) k = L k := by
    have heval : Tendsto (fun f : ℤ → ℤ × ℤ => f k) (𝓝 L) (𝓝 (L k)) :=
      (continuous_apply k).tendsto L
    exact (heval.comp hconv).eventually
      ((isOpen_discrete ({L k} : Set (ℤ × ℤ))).mem_nhds rfl)
  have hleftφ (K : ℕ) : ∀ᶠ n in atTop, K ≤ j (φ n) := by
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hleft K))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN (φ n) (hn.trans (hφle n))
  have hrightφ (K : ℕ) : ∀ᶠ n in atTop, K ≤ (p (φ n)).length - j (φ n) := by
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hright K))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN (φ n) (hn.trans (hφle n))
  have hcoords (i : ℤ) (k : ℕ) :
      ∀ᶠ n in atTop, ∀ t ≤ k, F (φ n) (i + t) = L (i + t) := by
    induction k with
    | zero =>
        filter_upwards [hcoord i] with n hn t ht
        have : t = 0 := by omega
        subst t
        simpa using hn
    | succ k ih =>
        filter_upwards [ih, hcoord (i + ((k + 1 : ℕ) : ℤ))] with n hprev hlast t ht
        rcases lt_or_eq_of_le ht with hlt | rfl
        · exact hprev t (by omega)
        · simpa using hlast
  have hshift : ∀ i : ℤ, IsRay ω (fun k : ℕ => L (i + k)) := by
    intro i
    have hray : (fun k : ℕ => L (i + k)) ∈ rays ω (L i) := by
      apply R418.Trap.mem_rays_of_approx
      intro k
      obtain ⟨n, hn⟩ :=
        ((hleftφ i.natAbs).and ((hrightφ (i.natAbs + k)).and (hcoords i k))).exists
      rcases hn with ⟨hln, hrn, hcn⟩
      let pn := p (φ n)
      let jn := j (φ n)
      have hstart : 0 ≤ (jn : ℤ) + i := by
        have hln' : i.natAbs ≤ jn := by simpa [jn] using hln
        have hi : -((i.natAbs : ℕ) : ℤ) ≤ i := by
          rw [← Int.abs_eq_natAbs]
          exact neg_abs_le i
        omega
      have hend : (jn : ℤ) + i + (k : ℤ) ≤ (pn.length : ℤ) := by
        have hrn' : i.natAbs + k ≤ pn.length - jn := by simpa [pn, jn] using hrn
        have hjn : jn ≤ pn.length := by simpa [pn, jn] using hj (φ n)
        have hi : i ≤ (i.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs]
          exact le_abs_self i
        omega
      let a := ((jn : ℤ) + i).toNat
      have ha : (a : ℤ) = (jn : ℤ) + i := Int.toNat_of_nonneg hstart
      have hab : a ≤ a + k := Nat.le_add_right _ _
      have hb : a + k ≤ pn.length := by omega
      have hidx (t : ℕ) (ht : t ≤ k) :
          ((jn : ℤ) + (i + (t : ℤ))).toNat = a + t := by
        have hnonneg : 0 ≤ (jn : ℤ) + (i + (t : ℤ)) := by omega
        have hcast :
            (((jn : ℤ) + (i + (t : ℤ))).toNat : ℤ) = ((a + t : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hnonneg, Nat.cast_add, ha]
          ring
        exact_mod_cast hcast
      have hsegMatch (t : ℕ) (ht : t ≤ k) :
          (finiteGeodesicSegment pn a (a + k) hab).getVert t = L (i + t) := by
        have hcenter := centeredFiniteWalk_eq_getVert pn jn (k := i + (t : ℤ)) (by omega)
        have hcoordt := hcn t ht
        have hcf : F (φ n) (i + t) = pn.getVert (a + t) := by
          simpa [F] using hcenter.trans (congrArg pn.getVert (hidx t ht))
        calc
          (finiteGeodesicSegment pn a (a + k) hab).getVert t = pn.getVert (a + t) :=
            finiteGeodesicSegment_getVert pn hab (by omega)
          _ = F (φ n) (i + t) := hcf.symm
          _ = L (i + t) := hcoordt
      have hwalkStart : pn.getVert a = L i := by
        have hmatch := hsegMatch 0 (Nat.zero_le _)
        rw [finiteGeodesicSegment_getVert pn hab (Nat.zero_le _)] at hmatch
        simpa using hmatch
      have hwalkEnd : pn.getVert (a + k) = L (i + k) := by
        have hmatch := hsegMatch k le_rfl
        rw [finiteGeodesicSegment_getVert (i := k) pn hab (by omega)] at hmatch
        exact hmatch
      let s := finiteGeodesicSegment pn a (a + k) hab
      let q := s.copy hwalkStart hwalkEnd
      refine ⟨L (i + k), q, ?_, ?_, ?_⟩
      · exact isGeodesic_copy hwalkStart hwalkEnd
          (isGeodesic_finiteGeodesicSegment (hgeo (φ n)) hab)
      · simp [q, s, finiteGeodesicSegment_length hab hb]
      · intro t ht
        simpa [q, s, SimpleGraph.Walk.getVert_copy] using hsegMatch t ht
    exact hray.2
  refine ⟨L, ?_, ?_, ?_⟩
  · change ∀ i : ℤ, IsRay ω (fun k : ℕ => L (i + k))
    exact hshift
  · obtain ⟨n, hn⟩ := hcoord 0 |>.exists
    calc
      L 0 = F (φ n) 0 := hn.symm
      _ = (p (φ n)).getVert (j (φ n)) := by simp [F, centeredFiniteWalk]
      _ = x := hroot (φ n)
  · intro i hi
    obtain ⟨n, hn⟩ := hcoord (i : ℤ) |>.exists
    calc
      L (i : ℤ) = F (φ n) (i : ℤ) := hn.symm
      _ = (p (φ n)).getVert (j (φ n) + i) := by simp [F]
      _ = g i := hprefix (φ n) i hi

end AhlbergHoffman.A2.PartC

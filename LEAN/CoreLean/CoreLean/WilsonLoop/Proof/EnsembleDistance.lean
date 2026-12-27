module

public import CoreLean.WilsonLoop.Proof.RefineLift

/-!
# The distance between two loops read on a finer lattice

Two loops of an ensemble at level `q` have no site in common.  Read on the lattice of a step of
the construction, on which one bond of `𝕋_q` consists of `a` bonds, they are at
`ℓ^∞`-distance at least `a` on the torus ([WL] `lem:stopping-index`, last assertion, from
[WL] `lem:separation`(ii)).  This file proves it for `CoreLean.WilsonLoop.Loop.refine`, with
`a = r`: any two points of the unfoldings of `C.refine r` and `C'.refine r`, that is, of the lifts
translated by periods of the torus, are at distance at least `r`.

The proof applies the claim on axis-parallel intervals
(`CoreLean.WilsonLoop.exists_lattice_point_or_le_dist`) to the bonds of the two loops, read on
the finer lattice: each is an interval with end points in `r ℤ⁴`, and a common point of `r ℤ⁴`
would be a common site of the two loops.

## Main results

* `CoreLean.WilsonLoop.Loop.le_dist_refine`: the distance between two loops without a common
  site, read on the finer lattice.
* `CoreLean.WilsonLoop.Ensemble.le_dist_refine`: the same for two loops of an ensemble.
* `CoreLean.WilsonLoop.Ensemble.disjoint_getElem`: two loops of an ensemble at distinct indices
  have no site in common.
* `CoreLean.WilsonLoop.Ensemble.refine`: an ensemble read on a finer lattice.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The position `t - r ⌊t⌋ / r` of a point on its bond lies in `[0, r]`. -/
theorem sub_mul_floor_div_mem {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - r * (⌊t⌋₊ / r : ℕ) ∧ t - r * (⌊t⌋₊ / r : ℕ) ≤ r := by
  have h1 : (r : ℝ) * (⌊t⌋₊ / r : ℕ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.mul_div_le _ _
  have h2 : (⌊t⌋₊ : ℝ) < r * (⌊t⌋₊ / r : ℕ) + r := by
    have := Nat.lt_mul_div_succ ⌊t⌋₊ hr
    have h' : ⌊t⌋₊ < r * (⌊t⌋₊ / r) + r := by rwa [Nat.mul_succ] at this
    exact_mod_cast h'
  have h3 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have h4 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h5 : (⌊t⌋₊ : ℝ) + 1 ≤ r * (⌊t⌋₊ / r : ℕ) + r := by
    have := Nat.lt_mul_div_succ ⌊t⌋₊ hr
    have h' : ⌊t⌋₊ + 1 ≤ r * (⌊t⌋₊ / r) + r := by rw [Nat.mul_succ] at this; omega
    exact_mod_cast h'
  constructor <;> linarith

namespace Loop

variable [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r)

/-- A bond of a loop, read on the finer lattice and translated by a period, is an axis-parallel
interval with end points in `r ℤ⁴`, whose points in `r ℤ⁴` are `r` times translated sites of the
lift of the loop. -/
theorem exists_axisInterval_refine {t : ℝ} (ht : 0 ≤ t) (k : Fin 4 → ℤ) :
    ∃ (X : Fin 4 → ℤ) (μ : Fin 4) (s s' : ℤ), s ≤ s' ∧
      (C.refine r hr).point t + periodShift (r * n) k ∈
        axisInterval (fun _ ↦ (0 : ℝ)) r X μ s s' ∧
      ∀ p : Fin 4 → ℤ, (fun ν ↦ (0 : ℝ) + (r : ℝ) * p ν) ∈
          axisInterval (fun _ ↦ (0 : ℝ)) r X μ s s' →
        ∃ m, ∀ ν, p ν = C.liftSite m ν + n * k ν := by
  set i := ⌊t⌋₊ / r with hi
  set o := C.orientAt i with ho
  obtain ⟨hτ0, hτr⟩ := sub_mul_floor_div_mem hr ht
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hpt : ∀ ν, ((C.refine r hr).point t + periodShift (r * n) k) ν =
      r * ((C.liftSite i ν + n * k ν : ℤ) : ℝ) + (t - r * (i : ℕ)) * orientVec o ν := by
    intro ν
    simp only [Pi.add_apply, periodShift, C.point_refine r hr ht ν]
    push_cast
    ring
  have hsucc : ∀ ν, C.liftSite (i + 1) ν = C.liftSite i ν + orientVec o ν := fun ν ↦
    congrFun (C.liftSite_succ i) ν
  -- the lattice points: coordinates other than that of the bond
  have hother : ∀ (p : Fin 4 → ℤ) (ν : Fin 4),
      (0 : ℝ) + (r : ℝ) * p ν = 0 + r * ((C.liftSite i ν + n * k ν : ℤ) : ℝ) →
        p ν = C.liftSite i ν + n * k ν := by
    intro p ν h
    have h' : (r : ℝ) * p ν = r * ((C.liftSite i ν + n * k ν : ℤ) : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hrR.ne' h'
  rcases orientVec_apply_self o with hσ | hσ
  · -- a bond of positive orientation
    refine ⟨fun ν ↦ C.liftSite i ν + n * k ν, o.1, C.liftSite i o.1 + n * k o.1,
      C.liftSite i o.1 + n * k o.1 + 1, by omega, ⟨fun ν hν ↦ ?_, ?_, ?_⟩, ?_⟩
    · rw [hpt ν, orientVec_apply_ne o hν]
      simp
    · rw [hpt o.1, hσ]
      push_cast
      nlinarith
    · rw [hpt o.1, hσ]
      push_cast
      nlinarith
    · rintro p ⟨hp1, hp2, hp3⟩
      have hp2' : C.liftSite i o.1 + n * k o.1 ≤ p o.1 := by
        have h' : (r : ℝ) * ((C.liftSite i o.1 + n * k o.1 : ℤ) : ℝ) ≤ r * p o.1 := by
          simpa using hp2
        exact_mod_cast le_of_mul_le_mul_left h' hrR
      have hp3' : p o.1 ≤ C.liftSite i o.1 + n * k o.1 + 1 := by
        have h' : (r : ℝ) * p o.1 ≤ r * ((C.liftSite i o.1 + n * k o.1 + 1 : ℤ) : ℝ) := by
          simpa using hp3
        exact_mod_cast le_of_mul_le_mul_left h' hrR
      rcases hp2'.eq_or_lt with heq | hlt
      · refine ⟨i, fun ν ↦ ?_⟩
        by_cases hν : ν = o.1
        · rw [hν, ← heq]
        · exact hother p ν (hp1 ν hν)
      · refine ⟨i + 1, fun ν ↦ ?_⟩
        by_cases hν : ν = o.1
        · rw [hν, hsucc, hσ]
          omega
        · rw [hsucc, orientVec_apply_ne o hν, add_zero]
          exact hother p ν (hp1 ν hν)
  · -- a bond of negative orientation
    refine ⟨fun ν ↦ C.liftSite i ν + n * k ν, o.1, C.liftSite i o.1 + n * k o.1 - 1,
      C.liftSite i o.1 + n * k o.1, by omega, ⟨fun ν hν ↦ ?_, ?_, ?_⟩, ?_⟩
    · rw [hpt ν, orientVec_apply_ne o hν]
      simp
    · rw [hpt o.1, hσ]
      push_cast
      nlinarith
    · rw [hpt o.1, hσ]
      push_cast
      nlinarith
    · rintro p ⟨hp1, hp2, hp3⟩
      have hp2' : C.liftSite i o.1 + n * k o.1 - 1 ≤ p o.1 := by
        have h' : (r : ℝ) * ((C.liftSite i o.1 + n * k o.1 - 1 : ℤ) : ℝ) ≤ r * p o.1 := by
          simpa using hp2
        exact_mod_cast le_of_mul_le_mul_left h' hrR
      have hp3' : p o.1 ≤ C.liftSite i o.1 + n * k o.1 := by
        have h' : (r : ℝ) * p o.1 ≤ r * ((C.liftSite i o.1 + n * k o.1 : ℤ) : ℝ) := by
          simpa using hp3
        exact_mod_cast le_of_mul_le_mul_left h' hrR
      rcases hp3'.eq_or_lt with heq | hlt
      · refine ⟨i, fun ν ↦ ?_⟩
        by_cases hν : ν = o.1
        · rw [hν, heq]
        · exact hother p ν (hp1 ν hν)
      · refine ⟨i + 1, fun ν ↦ ?_⟩
        by_cases hν : ν = o.1
        · rw [hν, hsucc, hσ]
          omega
        · rw [hsucc, orientVec_apply_ne o hν, add_zero]
          exact hother p ν (hp1 ν hν)

variable {C}

/-- **[WL] `lem:stopping-index`, last assertion** (from [WL] `lem:separation`(ii)): two loops
without a common site, read on the lattice with `r` times as many sites per side, are at
`ℓ^∞`-distance at least `r` on the torus: every point of the lift of the first, translated by a
period, is at distance at least `r` from every such point of the second. -/
theorem le_dist_refine {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites) {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (k k' : Fin 4 → ℤ) :
    (r : ℝ) ≤ dist ((C.refine r hr).point t + periodShift (r * n) k)
      ((C'.refine r hr).point t' + periodShift (r * n) k') := by
  obtain ⟨X, μ, s, s', hs, hmem, hlat⟩ := C.exists_axisInterval_refine r hr ht k
  obtain ⟨X', μ', u, u', hu, hmem', hlat'⟩ := C'.exists_axisInterval_refine r hr ht' k'
  rcases exists_lattice_point_or_le_dist _ r hs hu hmem hmem' with ⟨p, hp, hp'⟩ | hd
  · obtain ⟨m, hm⟩ := hlat p hp
    obtain ⟨m', hm'⟩ := hlat' p hp'
    have hx := C.cast_liftSite_add_mem_sites m k
    have hx' := C'.cast_liftSite_add_mem_sites m' k'
    simp only [← hm, ← hm'] at hx hx'
    exact (hdisj _ hx hx').elim
  · exact hd

/-- Two loops without a common site have no common site when they are read on a finer
lattice. -/
theorem sites_refine_disjoint {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites) :
    ∀ x ∈ (C.refine r hr).sites, x ∉ (C'.refine r hr).sites := by
  have : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  intro x hx hx'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b', hb', hbb'⟩ := List.mem_map.1 hx'
  obtain ⟨I, hI, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨I', hI', rfl⟩ := List.getElem_of_mem hb'
  -- the two lifted sites over the common site differ by a period of the torus
  have hk : ∀ μ, ∃ k : ℤ, (C.refine r hr).liftSite I μ =
      (C'.refine r hr).liftSite I' μ + ((r * n : ℕ) : ℤ) * k := by
    intro μ
    have h1 := (C.refine r hr).liftSite_cast I μ
    have h2 := (C'.refine r hr).liftSite_cast I' μ
    simp only [Nat.mod_eq_of_lt hI] at h1
    simp only [Nat.mod_eq_of_lt hI'] at h2
    have h3 : (((C.refine r hr).liftSite I μ - (C'.refine r hr).liftSite I' μ : ℤ) :
        ZMod (r * n)) = 0 := by
      rw [Int.cast_sub, h1, h2, hbb', sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
    exact ⟨k, by linarith⟩
  choose k hk using hk
  have h := Loop.le_dist_refine r hr hdisj (t := I) (t' := I') (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) 0 k
  have h0 : (C.refine r hr).point I + periodShift (r * n) 0 =
      (C'.refine r hr).point I' + periodShift (r * n) k := by
    funext μ
    simp only [Pi.add_apply, periodShift, point_natCast, Pi.zero_apply, Int.cast_zero, mul_zero,
      add_zero]
    exact_mod_cast hk μ
  rw [h0, dist_self] at h
  exact absurd h (not_le.2 (by exact_mod_cast hr))

end Loop

/-- An ensemble read on the lattice with `r ≥ 1` times as many sites per side: each of its loops
is read on that lattice, with its representation ([WL], before `def:loop-ensemble`). -/
def Ensemble.refine {N : ℕ} {G : GaugeGroup N} [NeZero n] (E : Ensemble n G) (r : ℕ)
    (hr : 0 < r) : Ensemble (r * n) G where
  loops := E.loops.map fun p ↦ (p.1.refine r hr, p.2)
  ne_nil := by simpa using E.ne_nil
  disjoint := List.pairwise_map.2 (E.disjoint.imp fun h ↦ Loop.sites_refine_disjoint r hr h)

/-- The loops of an ensemble read on a finer lattice. -/
theorem Ensemble.mem_loops_refine {N : ℕ} {G : GaugeGroup N} [NeZero n] {E : Ensemble n G}
    {r : ℕ} {hr : 0 < r} {q : Loop (r * n) × Irrep G} :
    q ∈ (E.refine r hr).loops ↔ ∃ p ∈ E.loops, (p.1.refine r hr, p.2) = q :=
  List.mem_map

/-- **Two loops of an ensemble at distinct places have no site in common** ([WL]
`def:loop-ensemble`(iii)): the pairwise disjointness of the loops of the list, read at two indices
in either order. -/
theorem Ensemble.disjoint_getElem {N : ℕ} {G : GaugeGroup N} (E : Ensemble n G)
    {i i' : Fin E.loops.length} (h : i ≠ i') :
    ∀ x ∈ E.loops[i].1.sites, x ∉ E.loops[i'].1.sites := by
  rcases lt_or_gt_of_ne h with h | h
  · exact List.pairwise_iff_get.1 E.disjoint i i' h
  · exact fun x hx hx' ↦ List.pairwise_iff_get.1 E.disjoint i' i h x hx' hx

/-- **[WL] `lem:stopping-index`, last assertion**: two distinct loops of an ensemble, read on the
lattice with `r` times as many sites per side, are at `ℓ^∞`-distance at least `r` on the
torus. -/
theorem Ensemble.le_dist_refine {N : ℕ} {G : GaugeGroup N} [NeZero n] (E : Ensemble n G)
    (r : ℕ) (hr : 0 < r) {p p' : Loop n × Irrep G} (hp : p ∈ E.loops) (hp' : p' ∈ E.loops)
    (hne : p ≠ p') {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (k k' : Fin 4 → ℤ) :
    (r : ℝ) ≤ dist ((p.1.refine r hr).point t + periodShift (r * n) k)
      ((p'.1.refine r hr).point t' + periodShift (r * n) k') := by
  have : Std.Symm fun a b : Loop n × Irrep G ↦ ∀ x ∈ a.1.sites, x ∉ b.1.sites :=
    ⟨fun a b h x hx hx' ↦ h x hx' hx⟩
  exact Loop.le_dist_refine r hr (E.disjoint.forall hp hp' hne) ht ht' k k'

end WilsonLoop

end CoreLean

import CoreLean.WilsonLoop.Proof.RefineLift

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

* `CoreLean.WilsonLoop.Loop.point_refine`: the points of a refined loop.
* `CoreLean.WilsonLoop.Loop.le_dist_refine`: the distance between two loops without a common
  site, read on the finer lattice.
* `CoreLean.WilsonLoop.Ensemble.le_dist_refine`: the same for two loops of an ensemble.
-/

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

/-- The points of a loop read on the finer lattice: the point at the arc length `t` lies on the
bond `i = ⌊t⌋ / r` of the loop, at `r x̃_i` displaced by `t - r i` times the orientation of the
bond. -/
theorem point_refine {t : ℝ} (ht : 0 ≤ t) (μ : Fin 4) :
    (C.refine r hr).point t μ = r * C.liftSite (⌊t⌋₊ / r) μ +
      (t - r * (⌊t⌋₊ / r : ℕ)) * orientVec (C.orientAt (⌊t⌋₊ / r)) μ := by
  have hm : ⌊t⌋₊ = r * (⌊t⌋₊ / r) + ⌊t⌋₊ % r := (Nat.div_add_mod _ _).symm
  have hl := congrFun (C.liftSite_refine_add r hr (⌊t⌋₊ / r) (⌊t⌋₊ % r)
    (Nat.mod_lt _ hr).le) μ
  rw [← hm, Pi.add_apply, C.liftSite_refine_mul r hr] at hl
  simp only [Pi.smul_apply, smul_eq_mul] at hl
  have hfr : (⌊t⌋₊ : ℝ) + Int.fract t = t := by
    have := Int.floor_add_fract t
    rwa [← natCast_floor_eq_intCast_floor ht] at this
  have hmR : (⌊t⌋₊ : ℝ) = r * (⌊t⌋₊ / r : ℕ) + (⌊t⌋₊ % r : ℕ) := by exact_mod_cast hm
  unfold point
  rw [hl, C.orientAt_refine r hr]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination (orientVec (C.orientAt (⌊t⌋₊ / r)) μ : ℝ) * (hfr - hmR)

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
  · exfalso
    obtain ⟨m, hm⟩ := hlat p hp
    obtain ⟨m', hm'⟩ := hlat' p hp'
    refine hdisj _ (List.mem_map.2 ⟨_, List.getElem_mem (Nat.mod_lt m C.perimeter_pos), rfl⟩) ?_
    have hsite : (C.bonds[m % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site =
        (C'.bonds[m' % C'.bonds.length]'(Nat.mod_lt _ C'.perimeter_pos)).site := by
      funext ν
      have h := congrArg (Int.cast : ℤ → ZMod n) ((hm ν).symm.trans (hm' ν))
      simpa [C.liftSite_cast, C'.liftSite_cast] using h
    rw [hsite]
    exact List.mem_map.2 ⟨_, List.getElem_mem (Nat.mod_lt m' C'.perimeter_pos), rfl⟩
  · exact hd

end Loop

/-- **[WL] `lem:stopping-index`, last assertion**: two distinct loops of an ensemble, read on the
lattice with `r` times as many sites per side, are at `ℓ^∞`-distance at least `r` on the
torus. -/
theorem Ensemble.le_dist_refine {N : ℕ} {G : GaugeGroup N} [NeZero n] (E : Ensemble n G)
    (r : ℕ) (hr : 0 < r) {p p' : Loop n × Irrep G} (hp : p ∈ E.loops) (hp' : p' ∈ E.loops)
    (hne : p ≠ p') {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (k k' : Fin 4 → ℤ) :
    (r : ℝ) ≤ dist ((p.1.refine r hr).point t + periodShift (r * n) k)
      ((p'.1.refine r hr).point t' + periodShift (r * n) k') := by
  haveI : Std.Symm fun a b : Loop n × Irrep G ↦ ∀ x ∈ a.1.sites, x ∉ b.1.sites :=
    ⟨fun a b h x hx hx' ↦ h x hx' hx⟩
  exact Loop.le_dist_refine r hr (E.disjoint.forall hp hp' hne) ht ht' k k'

end WilsonLoop

end CoreLean

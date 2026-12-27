module

public import Mathlib.Data.List.GetD
public import CoreLean.WilsonLoop.Proof.Corners
public import CoreLean.WilsonLoop.Proof.Segments

/-!
# The lift of a loop to `ℤ⁴`

A loop of `CoreLean.WilsonLoop.Loop` is a closed path on the torus `(ℤ / n ℤ)⁴`, and its
geometry is read on its lift `CoreLean.WilsonLoop.Loop.liftSite` to `ℤ⁴`
([WL] Section 2.5, "Loops on a Torus").  This file relates the lift to the loop.

## Main results

* `CoreLean.WilsonLoop.Loop.liftSite_cast`, `CoreLean.WilsonLoop.Loop.cast_liftSite_eq_siteAt`:
  the lifted site `x̃_i` lies over the initial site `x_i = CoreLean.WilsonLoop.Loop.siteAt` of
  the bond `i`, the index being read modulo the perimeter.
* `CoreLean.WilsonLoop.Loop.mod_eq_of_liftSite_add_eq`: two lifted sites which differ by a period
  of the torus have the same index modulo the perimeter, because the loop visits no site twice.
* `CoreLean.WilsonLoop.Loop.winding`: the winding vector `w(C)`, with
  `CoreLean.WilsonLoop.Loop.liftSite_add_perimeter_apply`: `x̃_{i + P} = x̃_i + n w(C)`.
* `CoreLean.WilsonLoop.Loop.dvd_perimeter_of_no_corner`,
  `CoreLean.WilsonLoop.Loop.perimeter_eq_of_no_corner`: a loop without corners is a straight
  line around the torus, and its perimeter is `n` ([WL] `prop:loops-on-torus`(ii)).
* `CoreLean.WilsonLoop.Loop.cast_mem_sites_of_no_corner`: such a loop visits every site of its
  line.
* `CoreLean.WilsonLoop.Loop.le_shortestSegment_of_dvd`: `s(C) ≥ a` for a loop whose corners lie
  in `x_* + a ℤ⁴`, `a` dividing `n`.
* `CoreLean.WilsonLoop.Loop.IsSegment.point_eq`: the points of a segment, parametrised by arc
  length.
* `CoreLean.WilsonLoop.Loop.IsSegment.sub_lt`: a segment has fewer than `n` bonds.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {n : ℕ}

/-- The final site of a bond is its initial site displaced by its orientation. -/
theorem Bond.plus_apply (b : Bond n) (μ : Fin 4) :
    b.plus μ = b.site μ + ((WilsonLoop.orientVec b.orient μ : ℤ) : ZMod n) := by
  unfold Bond.plus Bond.orient WilsonLoop.orientVec unit
  cases b.pos <;> by_cases h : μ = b.dir <;> simp [h, sub_eq_add_neg]

namespace WilsonLoop

namespace Loop

variable (C : Loop n)

/-- The orientation `v_i`, as the orientation of a bond of the list. -/
theorem orientAt_eq_getElem (i : ℕ) :
    C.orientAt i = (C.bonds[i % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).orient := by
  have h : i % C.perimeter < C.orients.length := by
    simpa [orients, perimeter] using Nat.mod_lt i C.perimeter_pos
  unfold orientAt
  rw [List.getD_eq_getElem _ _ h]
  simp [orients, perimeter]

/-- The base site is the initial site of the first bond. -/
theorem base_eq : C.base = (C.bonds[0]'C.perimeter_pos).site := by
  have key : ∀ (l : List (Bond n)) (h : 0 < l.length),
      (l.map Bond.site).headD 0 = (l[0]'h).site := by
    intro l h
    cases l with
    | nil => simp at h
    | cons b l => simp
  exact key C.bonds C.perimeter_pos

/-- The bonds with equal indices are equal. -/
theorem getElem_congr {i j : ℕ} (hi : i < C.bonds.length) (h : i = j) :
    C.bonds[i] = C.bonds[j]'(h ▸ hi) := by
  subst h
  rfl

/-- The lifted site `x̃_i` lies over the initial site of the bond `i`, the index being read
modulo the perimeter. -/
theorem liftSite_cast [NeZero n] (i : ℕ) (μ : Fin 4) :
    ((C.liftSite i μ : ℤ) : ZMod n) =
      (C.bonds[i % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site μ := by
  induction i with
  | zero =>
    have h0 : 0 % C.bonds.length = 0 := Nat.zero_mod _
    rw [C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) h0, ← C.base_eq]
    simp [liftSite]
  | succ i ih =>
    have hlt : i % C.bonds.length < C.bonds.length := Nat.mod_lt _ C.perimeter_pos
    have hidx : (i % C.bonds.length + 1) % C.bonds.length = (i + 1) % C.bonds.length :=
      Nat.mod_add_mod _ _ _
    rw [C.liftSite_succ, Pi.add_apply, Int.cast_add, ih, C.orientAt_eq_getElem,
      ← Bond.plus_apply, C.plus_getElem _ hlt,
      C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) hidx]

/-- **The site `x_i` of a loop at an index**: the initial site of its bond `i`, the index read
modulo the perimeter. -/
def siteAt (i : ℕ) : Site n :=
  (C.bonds[i % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site

/-- The site at an index depends only on the index modulo the perimeter. -/
@[simp]
theorem siteAt_mod (i : ℕ) : C.siteAt (i % C.bonds.length) = C.siteAt i := by
  simp only [siteAt, Nat.mod_mod]

/-- The initial site of the bond `q` (the index read modulo the perimeter) is `x_q`. -/
theorem site_getElem_mod (q : ℕ) :
    (C.bonds[q % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site = C.siteAt q :=
  rfl

/-- The final site of the bond `q` (the index read modulo the perimeter) is `x_{q+1}`. -/
theorem plus_getElem_mod (q : ℕ) :
    (C.bonds[q % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).plus = C.siteAt (q + 1) := by
  rw [C.plus_getElem _ (Nat.mod_lt _ C.perimeter_pos),
    C.getElem_congr _ (Nat.mod_add_mod _ _ _)]
  rfl

/-- The lifted site `x̃_i` lies over the site `x_i`. -/
theorem cast_liftSite_eq_siteAt [NeZero n] (i : ℕ) :
    (fun μ ↦ ((C.liftSite i μ : ℤ) : ZMod n)) = C.siteAt i :=
  funext fun μ ↦ C.liftSite_cast i μ

/-- A lifted site translated by a period of the torus lies over a site of the loop. -/
theorem cast_liftSite_add_mem_sites [NeZero n] (m : ℕ) (k : Fin 4 → ℤ) :
    (fun μ ↦ ((C.liftSite m μ + n * k μ : ℤ) : ZMod n)) ∈ C.sites := by
  refine List.mem_map.2 ⟨_, List.getElem_mem (Nat.mod_lt m C.perimeter_pos), funext fun μ ↦ ?_⟩
  simp [C.liftSite_cast]

/-- Two lifted sites which differ by a period of the torus have the same index modulo the
perimeter: the loop visits no site twice. -/
theorem mod_eq_of_liftSite_add_eq [NeZero n] {m m' : ℕ} {k k' : Fin 4 → ℤ}
    (h : ∀ μ, C.liftSite m μ + n * k μ = C.liftSite m' μ + n * k' μ) :
    m % C.bonds.length = m' % C.bonds.length := by
  by_contra hne
  refine C.site_getElem_ne (Nat.mod_lt _ C.perimeter_pos) (Nat.mod_lt _ C.perimeter_pos) hne ?_
  funext μ
  have h' := congrArg (Int.cast : ℤ → ZMod n) (h μ)
  simpa [C.liftSite_cast] using h'

/-- `x̃_{i + P} = x̃_i + (x̃_P - x̃_0)`. -/
theorem liftSite_add_perimeter' (i : ℕ) :
    C.liftSite (i + C.perimeter) = C.liftSite i + (C.liftSite C.perimeter - C.liftSite 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_right_comm, C.liftSite_succ, ih, C.orientAt_add_perimeter, C.liftSite_succ]
    abel

/-- `x̃_{i + c P} = x̃_i + c (x̃_P - x̃_0)`: the lift of a loop is periodic up to the translation
by `n` times its winding vector. -/
theorem liftSite_add_mul_perimeter' (i c : ℕ) :
    C.liftSite (i + c * C.perimeter) =
      C.liftSite i + c • (C.liftSite C.perimeter - C.liftSite 0) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, C.liftSite_add_perimeter', ih, succ_nsmul]
    abel

/-! ### The winding vector ([WL] `def:loop-ensemble`(i)) -/

/-- The lifted sites `x̃_P` and `x̃_0` lie over the same site of the torus: a loop is closed. -/
theorem dvd_liftSite_perimeter_sub [NeZero n] (μ : Fin 4) :
    (n : ℤ) ∣ C.liftSite C.perimeter μ - C.liftSite 0 μ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, C.liftSite_cast,
    C.liftSite_cast]
  have e : C.perimeter % C.bonds.length = 0 % C.bonds.length := by simp [perimeter]
  rw [C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) e]

/-- The winding vector `w(C) ∈ ℤ⁴` of a loop on the torus with `n` sites per side: after one
turn the lift of the loop is translated by the period `n w(C)`
([WL] `def:loop-ensemble`(i)). -/
def winding (C : Loop n) : Fin 4 → ℤ :=
  fun μ ↦ (C.liftSite C.perimeter μ - C.liftSite 0 μ) / n

/-- `n w(C) = x̃_P - x̃_0`. -/
theorem natCast_mul_winding [NeZero n] (μ : Fin 4) :
    (n : ℤ) * C.winding μ = C.liftSite C.perimeter μ - C.liftSite 0 μ :=
  Int.mul_ediv_cancel' (C.dvd_liftSite_perimeter_sub μ)

/-- After one turn the lift of a loop is translated by a period of the torus:
`x̃_{i + P} = x̃_i + n w(C)`. -/
theorem liftSite_add_perimeter_apply [NeZero n] (i : ℕ) (μ : Fin 4) :
    C.liftSite (i + C.perimeter) μ = C.liftSite i μ + n * C.winding μ := by
  rw [C.natCast_mul_winding, C.liftSite_add_perimeter', Pi.add_apply, Pi.sub_apply]

/-- After `c` turns the lift of a loop is translated by `c` periods:
`x̃_{i + c P} = x̃_i + n c w(C)`. -/
theorem liftSite_add_mul_perimeter_apply [NeZero n] (i c : ℕ) (μ : Fin 4) :
    C.liftSite (i + c * C.perimeter) μ = C.liftSite i μ + n * (c * C.winding μ) := by
  rw [C.liftSite_add_mul_perimeter', Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    ← C.natCast_mul_winding, nsmul_eq_mul]
  ring

/-- The winding vector vanishes if and only if the lift of the loop is closed. -/
theorem winding_eq_zero_iff [NeZero n] :
    C.winding = 0 ↔ C.liftSite C.perimeter = C.liftSite 0 := by
  constructor
  · intro h
    funext μ
    have h1 := C.natCast_mul_winding μ
    rw [h, Pi.zero_apply, mul_zero] at h1
    exact (sub_eq_zero.1 h1.symm)
  · intro h
    funext μ
    simp [winding, h]

/-- The orientations do not change when the index is increased by a multiple of the
perimeter. -/
@[simp]
theorem orientAt_add_mul_perimeter (i c : ℕ) :
    C.orientAt (i + c * C.perimeter) = C.orientAt i := by
  simp [orientAt]

/-- The bonds of a loop without corners have one orientation. -/
theorem orientAt_of_no_corner (hno : ¬ ∃ i, C.IsCornerAt i) (m : ℕ) :
    C.orientAt m = C.orientAt 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_contra hne
    exact hno ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), by
      simpa [ih] using fun e : C.orientAt 0 = C.orientAt (m + 1) ↦ hne e.symm⟩

/-- The lift of a loop without corners is a straight line. -/
theorem liftSite_of_no_corner (hno : ¬ ∃ i, C.IsCornerAt i) (m : ℕ) :
    C.liftSite m = C.liftSite 0 + (m : ℤ) • orientVec (C.orientAt 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [C.liftSite_succ, ih, C.orientAt_of_no_corner hno m, Nat.cast_succ, add_smul, one_smul,
      add_assoc]

/-- A loop without corners is a closed line around the torus: its perimeter is a multiple of the
number `n` of sites per side. -/
theorem dvd_perimeter_of_no_corner [NeZero n] (hno : ¬ ∃ i, C.IsCornerAt i) :
    n ∣ C.perimeter := by
  have hP := congrFun (C.liftSite_of_no_corner hno C.perimeter) (C.orientAt 0).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hP
  -- the sites `x̃_P` and `x̃_0` lie over the same site of the torus
  have h := C.dvd_liftSite_perimeter_sub (C.orientAt 0).1
  rw [hP, add_sub_cancel_left] at h
  rcases orientVec_apply_self (C.orientAt 0) with hσ | hσ
  · rw [hσ, mul_one] at h
    exact Int.natCast_dvd_natCast.1 h
  · rw [hσ, mul_neg, mul_one, dvd_neg] at h
    exact Int.natCast_dvd_natCast.1 h

/-- **[WL] `prop:loops-on-torus`(ii)**, the first case: a loop without corners is a closed line
along a coordinate axis, and `P(C) = N`. -/
theorem perimeter_eq_of_no_corner [NeZero n] (hno : ¬ ∃ i, C.IsCornerAt i) :
    C.perimeter = n := by
  have hdvd := C.dvd_perimeter_of_no_corner hno
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hP : 0 < C.perimeter := C.perimeter_pos
  refine le_antisymm ?_ (Nat.le_of_dvd hP hdvd)
  by_contra hlt
  have hlt' : n < C.bonds.length := not_le.1 hlt
  -- the sites `x̃_n` and `x̃_0` lie over the same site of the torus
  have h := C.mod_eq_of_liftSite_add_eq (m := n) (m' := 0)
    (k := fun _ ↦ 0) (k' := fun μ ↦ orientVec (C.orientAt 0) μ) fun μ ↦ by
      have := congrFun (C.liftSite_of_no_corner hno n) μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      ring
  rw [Nat.mod_eq_of_lt hlt', Nat.zero_mod] at h
  exact hn.ne' h

/-- For a loop without corners, every point of `ℤ⁴` on a line of its unfolding lies over a site
of the loop: the loop is a closed line around the torus, which visits every site of its line
([WL] `prop:loops-on-torus`(ii)). -/
theorem cast_mem_sites_of_no_corner [NeZero n] (hno : ¬ ∃ i, C.IsCornerAt i) {y k : Fin 4 → ℤ}
    (hy : ∀ μ, μ ≠ (C.orientAt 0).1 → y μ = C.liftSite 0 μ + n * k μ) :
    (fun μ ↦ (y μ : ZMod n)) ∈ C.sites := by
  set o := C.orientAt 0 with ho
  set d := orientVec o o.1 * (y o.1 - C.liftSite 0 o.1) with hd
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : ((d % n).toNat : ℤ) = d - n * (d / n) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg d hn), Int.emod_def]
  convert C.cast_liftSite_add_mem_sites (d % n).toNat k using 1
  funext μ
  rw [C.liftSite_of_no_corner hno, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm]
  by_cases hμ : μ = o.1
  · subst hμ
    have hσ : ((orientVec o o.1 : ℤ) : ZMod n) * orientVec o o.1 = 1 := by
      rcases orientVec_apply_self o with h | h <;> simp [h]
    push_cast
    rw [hd]
    push_cast
    linear_combination (-((y o.1 : ZMod n) - C.liftSite 0 o.1)) * hσ +
      (((d / n : ℤ) : ZMod n) * orientVec o o.1 - k o.1) * ZMod.natCast_self n
  · rw [hy μ hμ, orientVec_apply_ne o hμ, mul_zero, add_zero]

/-- **[WL] `lem:separation`(i)**, `s(C) ≥ a`, on the torus with `n` sites per side: if all
corners of a loop lie in `x_* + a ℤ⁴` and `a` divides `n`, then its shortest segment has at
least `a` bonds.  A loop without corners is a line around the torus, of at least `n ≥ a`
bonds. -/
theorem le_shortestSegment_of_dvd [NeZero n] {a : ℕ} (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) :
    a ≤ C.shortestSegment := by
  refine C.le_shortestSegment a xs hcorner ?_
  by_cases hex : ∃ i, C.IsCornerAt i
  · exact Or.inl hex
  · exact Or.inr (Nat.le_of_dvd C.perimeter_pos (hn.trans (C.dvd_perimeter_of_no_corner hex)))

variable {C}

/-- The points of a segment from `x̃_i` to `x̃_j`, parametrised by arc length: the point at the
arc length `t ∈ [i, j]` is `x̃_i` displaced by `t - i` times the orientation of the segment. -/
theorem IsSegment.point_eq {i j : ℕ} (h : C.IsSegment i j) {t : ℝ} (hit : (i : ℝ) ≤ t)
    (htj : t ≤ j) (μ : Fin 4) :
    C.point t μ = C.liftSite i μ + (t - i) * orientVec (C.orientAt i) μ := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg i).trans hit
  have him : i ≤ ⌊t⌋₊ := Nat.le_floor hit
  have hmj : ⌊t⌋₊ ≤ j := Nat.floor_le_of_le htj
  have hfr : (⌊t⌋₊ : ℝ) + Int.fract t = t := by
    have := Int.floor_add_fract t
    rwa [← natCast_floor_eq_intCast_floor ht0] at this
  have hlift := congrFun (h.liftSite_eq him hmj) μ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlift
  unfold point
  rw [hlift]
  push_cast [Nat.cast_sub him]
  rcases hmj.eq_or_lt with heq | hlt
  · have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have htj' : t ≤ (⌊t⌋₊ : ℝ) := by rw [heq]; exact htj
    have hfr0 : Int.fract t = 0 := by linarith
    rw [hfr0]
    have : t = (⌊t⌋₊ : ℝ) := le_antisymm htj' hfloor
    linear_combination (-(orientVec (C.orientAt i) μ : ℝ)) * this
  · rw [h.orientAt_eq him hlt]
    linear_combination (orientVec (C.orientAt i) μ : ℝ) * hfr

/-- **[WL] `prop:loops-on-torus`(ii)**: every segment of a loop with corners has fewer than `n`
bonds, because its sites are distinct sites of the torus which differ in one coordinate only. -/
theorem IsSegment.sub_lt [NeZero n] {i j : ℕ} (h : C.IsSegment i j) : j - i < n := by
  by_contra hcon
  have hle : i + n ≤ j := by
    have := h.lt
    omega
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- the sites `x̃_{i+n}` and `x̃_i` lie over the same site of the torus
  have hmod := C.mod_eq_of_liftSite_add_eq (m := i + n) (m' := i)
    (k := fun _ ↦ 0) (k' := fun μ ↦ orientVec (C.orientAt i) μ) fun μ ↦ by
      have := congrFun (h.liftSite_eq (Nat.le_add_right i n) hle) μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel_left] at this
      rw [this]
      ring
  -- so the perimeter divides `n`, and the bond before the corner `x̃_i` recurs on the segment
  have hdvd : C.bonds.length ∣ n := (Nat.modEq_iff_dvd' (Nat.le_add_right i n)).1 hmod.symm |>.trans
    (by rw [Nat.add_sub_cancel_left])
  have hPn : C.perimeter ≤ n := Nat.le_of_dvd hn hdvd
  have hi1 : 1 ≤ i := h.one_le
  have hP : 0 < C.perimeter := C.perimeter_pos
  have hor := h.orientAt_eq (m := i - 1 + C.perimeter) (by omega) (by omega)
  rw [C.orientAt_add_perimeter] at hor
  exact h.isCornerAt_left.orientAt_ne hor

end Loop

end WilsonLoop

end CoreLean

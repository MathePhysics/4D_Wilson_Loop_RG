module

public import CoreLean.WilsonLoop.FixedVolumeGap.Bianchi
public import CoreLean.WilsonLoop.FixedVolumeGap.FluxUnique
public import CoreLean.WilsonLoop.ForMathlib.Data.Fin.Tuple.NeZero

/-!
# Time slices of a lattice gauge field, and their flux labels

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:264, fv:278) reads the spatial flux
label of a four-dimensional field on each time slice: "Parallel two-tori are homologous. By
`lem:correction` the spatial label on every slice therefore agrees with `m` on accepted fields",
`m` the spatial periods of the four-dimensional flux cocycle.  This file sets up the slices of the
periodic lattice with sides `(n₀, m)` (time first, as in `traceNorm_transfer_pow`), of its fields
and of its cochains, and proves the agreement: on the sparse event every flux class of a slice is
the spatial part of the periods of each four-dimensional flux cocycle.

## Main definitions

* `CoreLean.WilsonLoop.TorusSite.cons t x`: the site `(t, x)`; `TorusSite.consEquiv`, the sites as
  the pairs `(t, x)`.
* `CoreLean.WilsonLoop.TorusField.slice U t`: the spatial field of `U` on the slice at the time `t`.
* `CoreLean.WilsonLoop.TorusField.temporal U t`: the temporal bonds from the slice at the time `t`
  to the next one.
* `CoreLean.WilsonLoop.TorusCochain.slice w t`: the restriction of a cochain to the spatial cells of
  the slice at the time `t`.
* `CoreLean.WilsonLoop.CoordinatePlane.succ`: the spatial plane `(μ + 1, ν + 1)` of the plane
  `(μ, ν)` of the slice.

## Main statements

* `CoreLean.WilsonLoop.TorusCochain.coboundary_slice`, `TorusCochain.IsCocycle.slice`: slicing
  commutes with the coboundary.
* `CoreLean.WilsonLoop.TorusCochain.periods_slice`: the periods of the slice of a `2`-cocycle are
  its spatial periods ("parallel two-tori are homologous", fv:264).
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_slice_subset_of_isSparse`: on the sparse event,
  every flux class of a slice is the spatial part of the periods of a four-dimensional flux
  cocycle (fv:264).
* `CoreLean.GaugeGroup.UniversalCover.fluxClasses_nonempty_of_isSparse`,
  `CoreLean.GaugeGroup.UniversalCover.fluxClasses_slice_nonempty_of_isSparse` (`sorry`, [FV]
  `lem:correction`, first sentence, and `eq:face`): on the sparse event the field and its slices
  have flux classes.
* `CoreLean.WilsonLoop.FluxLabelling.apply_slice_eq_of_isSparse`: on the sparse event all the
  slices have the same flux label.

## Implementation notes

The existence of flux classes is the half of `lem:correction` which needs the Bianchi identity of
the lattice and the separation of the centres of `G̃` (fv:226); the uniqueness half
(`UniversalCover.isBoxCocycleSum_sub_of_isSparse`) and the comparison with the slices are proved.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {d n₀ : ℕ} {m : Fin d → ℕ}

/-! ### Sites, fields and cochains on a slice -/

namespace TorusSite

/-- **The site `(t, x)`** of the periodic lattice with sides `(n₀, m)`, the time `t` first. -/
def cons (t : ZMod n₀) (x : TorusSite m) : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ) :=
  Fin.cons (α := fun μ ↦ ZMod ((Fin.cons n₀ m : Fin (d + 1) → ℕ) μ)) t x

@[simp]
theorem cons_zero (t : ZMod n₀) (x : TorusSite m) : cons t x 0 = t :=
  rfl

@[simp]
theorem cons_succ (t : ZMod n₀) (x : TorusSite m) (i : Fin d) : cons t x i.succ = x i :=
  rfl

theorem cons_add (t s : ZMod n₀) (x y : TorusSite m) : cons (t + s) (x + y) = cons t x + cons s y :=
  funext fun μ ↦ Fin.cases rfl (fun _ ↦ rfl) μ

/-- A spatial point of the slice at the time `0` is a point of the lattice. -/
theorem cons_zero_single (i : Fin d) (c : ZMod (m i)) :
    cons (0 : ZMod n₀) (Pi.single i c) = Pi.single i.succ c := by
  have h0 : (Fin.cons 0 0 : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ)) = 0 :=
    funext fun μ ↦ Fin.cases rfl (fun _ ↦ rfl) μ
  exact (Fin.cons_update (α := fun μ ↦ ZMod ((Fin.cons n₀ m : Fin (d + 1) → ℕ) μ)) 0 0 i c).trans
    (congrArg (fun f ↦ Function.update f i.succ c) h0)

/-- A spatial unit step on the slice is a unit step of the lattice. -/
theorem cons_add_unit (t : ZMod n₀) (x : TorusSite m) (i : Fin d) :
    cons t (x + unit i) = cons t x + unit i.succ := by
  calc cons t (x + unit i) = cons (t + 0) (x + unit i) := by rw [add_zero]
    _ = cons t x + cons 0 (unit i) := cons_add _ _ _ _
    _ = cons t x + unit i.succ := congrArg (cons t x + ·) (cons_zero_single i 1)

/-- A unit step in time from the slice at the time `t` lands on the slice at the time `t + 1`. -/
theorem cons_add_one (t : ZMod n₀) (x : TorusSite m) :
    cons (t + 1) x = cons t x + unit 0 := by
  have h : (cons (1 : ZMod n₀) 0 : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ)) = unit 0 :=
    funext fun μ ↦ Fin.cases (by simp [unit]; rfl)
      (fun i ↦ by simp [unit, Fin.succ_ne_zero]; rfl) μ
  rw [← h, ← cons_add, add_zero]

/-- **The time** `t` of a site `(t, x)`. -/
def time (z : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ)) : ZMod n₀ :=
  z 0

@[simp]
theorem time_cons (t : ZMod n₀) (x : TorusSite m) : time (cons t x) = t :=
  rfl

/-- **The spatial part** `x` of a site `(t, x)`. -/
def tail (z : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ)) : TorusSite m :=
  fun i ↦ z i.succ

@[simp]
theorem tail_cons (t : ZMod n₀) (x : TorusSite m) : tail (cons t x) = x :=
  rfl

/-- Every site is `(t, x)` for its time `t` and its spatial part `x`. -/
@[simp]
theorem cons_self_tail (z : TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ)) :
    cons (time z) (tail z) = z :=
  Fin.cons_self_tail z

/-- **The sites of the lattice with sides `(n₀, m)` are the pairs** `(t, x)` of a time and a site
of the slice. -/
@[simps]
def consEquiv : ZMod n₀ × TorusSite m ≃ TorusSite (Fin.cons n₀ m : Fin (d + 1) → ℕ) where
  toFun p := cons p.1 p.2
  invFun z := (time z, tail z)
  left_inv _ := rfl
  right_inv := cons_self_tail

/-- `(t, x)` and `(s, y)` are within `D` iff `t` and `s` are, and `x` and `y` are. -/
theorem isWithin_cons_iff {D : ℕ} {t s : ZMod n₀} {x y : TorusSite m} :
    IsWithin D (cons t x) (cons s y) ↔ (ZMod.valMinAbs (t - s)).natAbs ≤ D ∧ IsWithin D x y := by
  simp only [IsWithin, Fin.forall_fin_succ]
  rfl

end TorusSite

namespace TorusField

variable {N : ℕ} {G : GaugeGroup N}

/-- **The slice of a field at the time `t`**: the spatial bonds `U_{i+1}(t, x)` of the lattice with
sides `(n₀, m)`, as a field on the lattice with sides `m`. -/
def slice (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀) : TorusField G m :=
  fun i x ↦ U i.succ (TorusSite.cons t x)

@[simp]
theorem slice_apply (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀) (i : Fin d)
    (x : TorusSite m) : U.slice t i x = U i.succ (TorusSite.cons t x) :=
  rfl

/-- The slice at a fixed time is a continuous function of the field. -/
@[fun_prop]
theorem continuous_slice (t : ZMod n₀) :
    Continuous fun U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ) ↦ U.slice t :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _ |>.comp (continuous_apply _)

/-- The plaquettes of a slice are the spatial plaquettes of the field. -/
theorem plaq_slice (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀) (μ ν : Fin d)
    (x : TorusSite m) : (U.slice t).plaq μ ν x = U.plaq μ.succ ν.succ (TorusSite.cons t x) := by
  simp [plaq, TorusSite.cons_add_unit]

/-- The marks of a slice are the marked spatial plaquettes of the field. -/
theorem isMarked_slice {δ : ℝ} (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀)
    (μ ν : Fin d) (x : TorusSite m) :
    (U.slice t).IsMarked δ μ ν x ↔ U.IsMarked δ μ.succ ν.succ (TorusSite.cons t x) := by
  simp [IsMarked, plaq_slice]

/-- **The temporal bonds at the time `t`**: `W_t(x) = U_0(t, x)`, from the site `(t, x)` to
`(t + 1, x)`. -/
def temporal (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀) :
    TorusSite m → G.carrier :=
  fun x ↦ U 0 (TorusSite.cons t x)

@[simp]
theorem temporal_apply (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀)
    (x : TorusSite m) : U.temporal t x = U 0 (TorusSite.cons t x) :=
  rfl

/-- The temporal bonds at a fixed time are a continuous function of the field. -/
@[fun_prop]
theorem continuous_temporal (t : ZMod n₀) :
    Continuous fun U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ) ↦ U.temporal t :=
  continuous_pi fun _ ↦ continuous_apply _ |>.comp (continuous_apply _)

end TorusField

/-- **The spatial plane** `(μ + 1, ν + 1)` of the lattice with sides `(n₀, m)` of the plane `(μ, ν)`
of a slice. -/
def CoordinatePlane.succ (p : CoordinatePlane d) : CoordinatePlane (d + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩

@[simp]
theorem CoordinatePlane.succ_coe (p : CoordinatePlane d) :
    (p.succ : Fin (d + 1) × Fin (d + 1)) = (p.1.1.succ, p.1.2.succ) :=
  rfl

namespace TorusCochain

variable {A : Type*} [AddCommGroup A]

/-- **The slice of a cochain at the time `t`**: its values on the spatial cells of the slice. -/
def slice (w : TorusCochain A (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀) : TorusCochain A m :=
  fun S x ↦ w (S.map (Fin.succEmb d)) (TorusSite.cons t x)

omit [AddCommGroup A] in
@[simp]
theorem slice_apply (w : TorusCochain A (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀)
    (S : Finset (Fin d)) (x : TorusSite m) :
    w.slice t S x = w (S.map (Fin.succEmb d)) (TorusSite.cons t x) :=
  rfl

/-- Slicing preserves the orientation signs. -/
theorem faceSign_map_succEmb (S : Finset (Fin d)) (i : Fin d) :
    faceSign (S.map (Fin.succEmb d)) i.succ = faceSign S i := by
  simp only [faceSign, filter_map, card_map]
  congr 3
  ext j
  simp [Fin.succ_lt_succ_iff]

/-- **Slicing commutes with the coboundary.** -/
theorem coboundary_slice (w : TorusCochain A (Fin.cons n₀ m : Fin (d + 1) → ℕ)) (t : ZMod n₀)
    (S : Finset (Fin d)) (x : TorusSite m) :
    coboundary (w.slice t) S x = coboundary w (S.map (Fin.succEmb d)) (TorusSite.cons t x) := by
  simp only [coboundary_apply, sum_map, slice_apply, TorusSite.cons_add_unit]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.coe_succEmb, faceSign_map_succEmb, map_erase]
  rfl

/-- **The slice of a cocycle is a cocycle.** -/
theorem IsCocycle.slice {j : ℕ} {w : TorusCochain A (Fin.cons n₀ m : Fin (d + 1) → ℕ)}
    (hw : IsCocycle j w) (t : ZMod n₀) : IsCocycle j (w.slice t) := fun S hS ↦ funext fun x ↦ by
  rw [coboundary_slice, hw _ (by rw [card_map, hS])]
  rfl

variable [NeZero n₀] [∀ i, NeZero (m i)]

/-- **The periods of a slice of a `2`-cocycle are its spatial periods** ([FV] fv:264, "parallel
two-tori are homologous"): the sum over the coordinate two-torus of the slice through `(t, 0)` is
the period (`planeSum_eq_period`). -/
theorem periods_slice {w : TorusCochain A (Fin.cons n₀ m : Fin (d + 1) → ℕ)} (hw : IsCocycle 2 w)
    (t : ZMod n₀) (p : CoordinatePlane d) : periods (w.slice t) p = periods w p.succ := by
  obtain ⟨⟨μ, ν⟩, h⟩ := p
  have h' : μ.succ < ν.succ := Fin.succ_lt_succ_iff.2 h
  rw [periods_apply, periods_apply, CoordinatePlane.succ_coe, ← planeSum_eq_period hw h'
    (TorusSite.cons t 0), planeSum_apply, period]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hx : TorusSite.cons t (Pi.single μ a + Pi.single ν b) =
      Pi.single μ.succ a + Pi.single ν.succ b + TorusSite.cons t 0 := by
    rw [← TorusSite.cons_zero_single, ← TorusSite.cons_zero_single, ← TorusSite.cons_add,
      ← TorusSite.cons_add, zero_add, zero_add, add_zero]
  simp only [slice_apply, map_insert, map_singleton, Fin.coe_succEmb, hx]

end TorusCochain

end WilsonLoop

/-! ### The flux labels of the slices -/

namespace GaugeGroup.UniversalCover

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover) {d : ℕ}

/-- **On the sparse event the flux class of a slice is the spatial class of the field** ([FV] §4,
fv:264: "Parallel two-tori are homologous. By `lem:correction` the spatial label on every slice
therefore agrees with `m` on accepted fields"), in spatial dimension `d ≥ 3`: for small
thresholds `δ`, all ranges `D` (of the field) and `D'` (of the slice) and every bound `k`, there is
a radius `R` such that, on every periodic lattice with sides `(n₀, m)`, `m_i > R`, for every field
`U` on which no box of radius `R` contains `k` marks, every flux cocycle `w` of `U` and every time
`t`, every flux class of the slice `U(t)` is the spatial part `(m_{μ+1, ν+1})_{μ < ν}` of the
periods of `w`.

The slice `w(t)` of `w` is a cocycle with the spatial periods of `w` (`periods_slice`); it agrees
with a flux cocycle `w'` of `U(t)` (for the slice of the same lift) on the spatial plaquettes
farther than `max D D'` from the marks of `U` whose times are within `max D D'` of `t`
(`exists_eq_of_mem_sheet`); these marks, projected to the slice, are sparse, so that
`w(t) - w'` is a sum of box cocycles (`IsCocycle.isBoxCocycleSum_sub_of_eq`, as for two flux
cocycles of one field in `isBoxCocycleSum_sub_of_isSparse`), which does not change the periods. -/
theorem fluxClasses_slice_subset_of_isSparse (hd : 2 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ D D' k : ℕ, ∃ R : ℕ,
      ∀ (n₀ : ℕ) (m : Fin d → ℕ) [NeZero n₀] [∀ i, NeZero (m i)], (∀ i, R < m i) →
      ∀ U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ), U.IsSparse δ R k →
      ∀ Ũ, c.IsLift Ũ U → ∀ w, c.IsFluxCocycle δ D U Ũ w → ∀ t,
        c.fluxClasses δ D' (U.slice t) ⊆ {fun p ↦ TorusCochain.periods w p.succ} := by
  classical
  obtain ⟨δ₀, hδ₀, heq⟩ := c.exists_eq_of_mem_sheet
  refine ⟨δ₀, hδ₀, fun δ hδ D D' k ↦ ?_⟩
  set E := max D D'
  set R₃ := (k - 1) * (2 * E + 2)
  refine ⟨max (max R₃ E) (2 * ((k - 2) * (2 * E + 2) + E) + 2),
    fun n₀ m _ _ hm U hU Ũ hŨ w hw t μ hμ ↦ ?_⟩
  have hŨt : c.IsLift (Ũ.slice t) (U.slice t) := fun i x ↦ hŨ i.succ _
  rw [c.fluxClasses_eq_of_isLift hŨt] at hμ
  obtain ⟨w', hw', rfl⟩ := hμ
  -- the marks of `U` within `E` of the slice, projected to the slice
  set M : Finset (TorusSite m) := ((U.markSites δ).filter fun z ↦
    (ZMod.valMinAbs (TorusSite.time z - t)).natAbs ≤ E).image TorusSite.tail
  have hmem {z} (hz : z ∈ U.markSites δ) (ht : (ZMod.valMinAbs (TorusSite.time z - t)).natAbs ≤ E) :
      TorusSite.tail z ∈ M :=
    mem_image_of_mem _ (mem_filter.2 ⟨hz, ht⟩)
  -- `w(t)` and `w'` agree away from these marks
  have heqfar (μ ν : Fin d) (x : TorusSite m) (hμν : μ < ν)
      (hfar : ∀ y ∈ M, ¬ TorusSite.IsWithin E x y) : w.slice t {μ, ν} x = w' {μ, ν} x := by
    have h₄ : ¬ U.IsNearMark δ D (TorusSite.cons t x) := fun ⟨μ', ν', z, hμ'ν', hz, hxz⟩ ↦ by
      rw [← TorusSite.cons_self_tail z, TorusSite.isWithin_cons_iff] at hxz
      have hz' : z ∈ U.markSites δ := TorusField.mem_markSites.2 ⟨μ', ν', hμ'ν', hz⟩
      refine hfar _ (hmem hz' ?_) (hxz.2.mono (le_max_left _ _))
      rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
      exact hxz.1.trans (le_max_left _ _)
    have h₃ : ¬ (U.slice t).IsNearMark δ D' x := fun ⟨μ', ν', y, hμ'ν', hy, hxy⟩ ↦ by
      rw [TorusField.isMarked_slice] at hy
      have hz' : TorusSite.cons t y ∈ U.markSites δ :=
        TorusField.mem_markSites.2 ⟨_, _, Fin.succ_lt_succ_iff.2 hμ'ν', hy⟩
      exact hfar y (hmem hz' (by simp)) (hxy.mono (le_max_right _ _))
    have hsucc : μ.succ < ν.succ := Fin.succ_lt_succ_iff.2 hμν
    have h₁ := hw.2 _ _ _ hsucc h₄
    have h₂ := hw'.2 _ _ _ hμν h₃
    rw [TorusField.plaq_slice] at h₂
    simpa [TorusCochain.slice_apply, Finset.map_insert] using heq δ hδ _ _ _ h₁ h₂
  -- the projected marks are sparse
  have hM (y : TorusSite m) : #{x ∈ M | TorusSite.IsWithin R₃ x y} < k := by
    refine lt_of_le_of_lt ?_ (hU.card_filter_markSites_lt (TorusSite.cons t y))
    refine (card_le_card fun x hx ↦ ?_).trans (card_image_le (f := TorusSite.tail))
    obtain ⟨hxM, hxy⟩ := mem_filter.1 hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hxM
    obtain ⟨hz, ht⟩ := mem_filter.1 hz
    refine mem_image_of_mem _ (mem_filter.2 ⟨hz, ?_⟩)
    rw [← TorusSite.cons_self_tail z, TorusSite.isWithin_cons_iff]
    exact ⟨ht.trans ((le_max_right _ _).trans (le_max_left _ _)),
      hxy.mono ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hbox := (hw.1.slice t).isBoxCocycleSum_sub_of_eq hw'.1 heqfar hM le_rfl
    fun i ↦ (le_max_right _ _).trans_lt (hm i)
  rw [Set.mem_singleton_iff, ← hbox.periods_eq hd]
  exact funext fun p ↦ TorusCochain.periods_slice hw.1 t p

/-- **[FV] `lem:correction`, first sentence** (fv:244–255): on the sparse event a flux cocycle
exists, in dimension `d ≥ 4`: for small thresholds `δ` and every bound `k` there is a range `D₀`
such that for every range `D ≥ D₀` there is a radius `R` such that, on every periodic lattice
with sides larger than `R`, a field on which no box of radius `R` contains `k` marks has a flux
class at the range `D`.

[FV]'s argument: let `z_p ∈ Γ` be the centre nearest to the lifted plaquette product (fv:226);
for small `δ` the transported Bianchi product on a three-cell with six unmarked faces forces
`j = dz` to vanish there, so `j` is a `3`-cocycle supported near the marks; on the sparse event
the marks fall into clusters of bounded size, and the restriction of `j` to the neighbourhood of
each cluster is the coboundary of a cochain `c_b` in a box (the lattice Poincaré lemma in degree
`3 < d`, `TorusCochain.exists_coboundary_eq_of_isCocycle`); `z - c_b` is a flux cocycle.  The
vanishing of `j` on the three-cells with six faces on their sheets is
`exists_coboundary_eq_zero_of_mem_sheet` (by the lattice Bianchi identity
`TorusField.plaq_bianchi`), and the clusters are those of
`TorusCochain.IsCocycle.isBoxCocycleSum_of_support_near`.  Still missing: the existence of
`z_p` on each unmarked plaquette (that `{s < δ}` is connected for small `δ`), and the support of
the primitive of a sum of box cocycles. -/
theorem fluxClasses_nonempty_of_isSparse (hd : 3 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ k : ℕ, ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ R : ℕ,
      ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)], (∀ i, R < n i) →
      ∀ U : TorusField G n, U.IsSparse δ R k → (c.fluxClasses δ D U).Nonempty := by
  have _ := @c.exists_coboundary_eq_zero_of_mem_sheet
  sorry

/-- **[FV] `lem:correction`, the face equation** (`eq:face`, fv:251–255: "This construction also
works on any one spatial slice"): on the sparse event of a field on the lattice with sides
`(n₀, m)`, in spatial dimension `d ≥ 3`, every slice has a flux class: for small thresholds `δ`
and every bound `k` there is a range `D₀` such that for every range `D ≥ D₀` there is a radius
`R` such that, on every lattice with sides larger than `R`, if no box of radius `R` contains `k`
marks of the field `U`, every slice `U(t)` has a flux class at the range `D`.

The slice alone need not have one (a cluster of marks of `U` crossing the slice may carry a
nonzero magnetic charge in the slice); [FV]'s argument uses the four-dimensional correction
`c_b` of `fluxClasses_nonempty_of_isSparse`: its restriction to the slice solves
`d c = d (z|_S)`; the components of its dual chain with zero boundary are removed (they are
boundaries in their boxes), and the others meet a three-cell of the slice with a marked face, so
that the remaining correction lives within a fixed range of the marks of the slice. -/
theorem fluxClasses_slice_nonempty_of_isSparse (hd : 2 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ k : ℕ, ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ R : ℕ,
      ∀ (n₀ : ℕ) (m : Fin d → ℕ) [NeZero n₀] [∀ i, NeZero (m i)], R < n₀ → (∀ i, R < m i) →
      ∀ U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ), U.IsSparse δ R k →
        ∀ t, (c.fluxClasses δ D (U.slice t)).Nonempty := by
  sorry

end GaugeGroup.UniversalCover

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {c : G.UniversalCover} {d : ℕ}

/-- **On the sparse event all the slices have the same flux label** ([FV] §4, fv:264 and fv:276:
"the periods agree for all choices on the common sparse event"), in spatial dimension `d ≥ 3`:
for small thresholds `δ` and every bound `k` there is a range `D₀` such that for every range
`D ≥ D₀` there is a radius `R` such that, on every lattice with sides `(n₀, m)` larger than `R`,
every flux labelling `ℓ` of the slices at the range `D` takes the same value on all the slices of
a field on which no box of radius `R` contains `k` marks.  Each slice has a flux class
(`fluxClasses_slice_nonempty_of_isSparse`), so that the label is one, and every flux class of a
slice is the spatial part of the periods of one flux cocycle of the field
(`fluxClasses_nonempty_of_isSparse`, `fluxClasses_slice_subset_of_isSparse`). -/
theorem FluxLabelling.apply_slice_eq_of_isSparse (hd : 2 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ k : ℕ, ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ R : ℕ,
      ∀ (n₀ : ℕ) (m : Fin d → ℕ) [NeZero n₀] [∀ i, NeZero (m i)], R < n₀ → (∀ i, R < m i) →
      ∀ (ℓ : FluxLabelling c δ D m) (U : TorusField G (Fin.cons n₀ m : Fin (d + 1) → ℕ)),
        U.IsSparse δ R k → ∀ t t', ℓ (U.slice t) = ℓ (U.slice t') := by
  obtain ⟨δ₄, hδ₄, h₄⟩ := c.fluxClasses_nonempty_of_isSparse (d := d + 1) (by omega)
  obtain ⟨δ₃, hδ₃, h₃⟩ := c.fluxClasses_slice_nonempty_of_isSparse hd
  obtain ⟨δ₂, hδ₂, h₂⟩ := c.fluxClasses_slice_subset_of_isSparse hd
  refine ⟨min δ₄ (min δ₃ δ₂), lt_min hδ₄ (lt_min hδ₃ hδ₂), fun δ hδ hδδ₀ k ↦ ?_⟩
  have hδ₄' := hδδ₀.trans (min_le_left _ _)
  have hδ₃' := hδδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂' := hδδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D₄, hD₄⟩ := h₄ δ hδ hδ₄' k
  obtain ⟨D₃, hD₃⟩ := h₃ δ hδ hδ₃' k
  refine ⟨D₃, fun D hD ↦ ?_⟩
  obtain ⟨R₄, hR₄⟩ := hD₄ D₄ le_rfl
  obtain ⟨R₃, hR₃⟩ := hD₃ D hD
  obtain ⟨R₂, hR₂⟩ := h₂ δ hδ₂' D₄ D k
  refine ⟨max R₄ (max R₃ R₂), fun n₀ m _ _ hn₀ hm ℓ U hU t t' ↦ ?_⟩
  have hR₄n : ∀ i, R₄ < (Fin.cons n₀ m : Fin (d + 1) → ℕ) i := fun i ↦ Fin.cases
    ((le_max_left _ _).trans_lt hn₀) (fun j ↦ (le_max_left _ _).trans_lt (hm j)) i
  obtain ⟨_, Ũ, hŨ, w, hw, -⟩ := hR₄ _ hR₄n U (hU.mono (le_max_left _ _) le_rfl)
  have hR₃' : R₃ ≤ max R₄ (max R₃ R₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂' : R₂ ≤ max R₄ (max R₃ R₂) := (le_max_right _ _).trans (le_max_right _ _)
  have hlabel (s : ZMod n₀) : ℓ (U.slice s) = fun p ↦ TorusCochain.periods w p.succ :=
    hR₂ n₀ m (fun i ↦ hR₂'.trans_lt (hm i)) U (hU.mono hR₂' le_rfl) Ũ hŨ w hw s
      (ℓ.mem_fluxClasses _ (hR₃ n₀ m (hR₃'.trans_lt hn₀) (fun i ↦ hR₃'.trans_lt (hm i)) U
        (hU.mono hR₃' le_rfl) s))
  rw [hlabel t, hlabel t']

end WilsonLoop

end CoreLean

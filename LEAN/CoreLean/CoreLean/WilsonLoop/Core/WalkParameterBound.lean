module

public import CoreLean.ParameterWalks
public import CoreLean.SummationMeasure
public import CoreLean.WilsonLoop.Core.WalkParameterCubes

@[expose] public section

/-!
# The bound of the parameter of a walk — `lem:parameter-walks`, `eq:parameter-walks`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-walks`: for a walk `ω` with
`X(ω)` formed of cubes of side at most `Ma_n/L`, `L ≥ 28`, for `κ₁ ≥ 0`, `δM ≥ 2¹⁴κ₁` and
`|s(Δ)| ≤ e^{κ₁}`, the parameter of `ω` satisfies `|s_ω| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}` for all
`y`, `y'` (`eq:parameter-walks`).

Upstream proves the lemma in `CoreLean/ParameterWalks.lean` (`ParamWalks.parameter_walks`) for an
abstract grid `ParamWalks.Grid` on the torus, whose cubes are the half-open cells
`{z | ⌊z_ν/M⌋ ≡ c_ν mod K}`, and for chains of sets with a distance of `DomainData`.  The parameters
of the operators with parameters (`WalkFamilies.walkParam`) are instead formed with the closed
cells `cell (Ma_n) c` centred at the lattice points `c`.  This file connects the two.

## Main definitions

* `ParamWalks.Grid.halfShift`, `ParamWalks.Grid.cellIdx`: the translation by half a cube, which maps
  the cell centred at a lattice point `c` onto the cube `cellIdx c` of the grid.
* `DomainData.flat`: the data with the single domain the torus and the spacing `1`; its weighted
  distance is the `ℓ¹` distance.

## Main statements

* `ParamWalks.Grid.idx_add_halfShift`, `ParamWalks.Grid.injOn_cellIdx`: a point of the interior of
  the cell of `c` is moved into the cube `cellIdx c`, and distinct lattice points have distinct
  cubes.
* `WalkFamilies.dist1_ef_le_mul_dF`: if the old sequence has no domain `Ω_{n+1}`, then
  `|x - x'|₁ ≤ a_n d(x, x')` (the weight is at least `a_n⁻¹`).
* `WalkFamilies.norm_walkParam_le`: `eq:parameter-walks` for upstream's parameters,
  `|s_ω| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}`.

## Implementation notes

The sites of the fine lattice do not lie on the boundaries of the cells of `π_n` (`L` is odd), so
that each lies in the interior of exactly one cell; the translation by `Ma_n/2` turns these cells
into the cubes of a `ParamWalks.Grid` of side `Ma_n`, in the torus units.  The distance of the
walks is the weighted distance of the old sequence; since its weight is at least `a_n⁻¹`, the
`ℓ¹`-length of a chain is at most `a_n` times its weighted length, and `ParamWalks.parameter_walks`
is applied with the flat data `DomainData.flat` and the rate `δ/a_n`.  If the side `Ma_n` exceeds
half the torus (`m + n > m_𝕋 + k`), the lattice of `π_n` has at most `2⁴` points and the bound is
immediate.

## References

* Core, `lem:parameter-walks`, `eq:parameter-walks`, `def:parameter-operators`(i).
-/

noncomputable section

open Set
open scoped ENNReal

namespace CoreLean

/-! ### The flat data -/

/-- **The flat data** on the torus `(ℝ/pℤ)⁴`: the single domain `Ω_0`, the torus, with the spacing
`1`.  Its weight is `1`, and its weighted distance is the `ℓ¹` distance (`wdist_flat_le`). -/
def DomainData.flat (p : ℝ) : DomainData p where
  k := 0
  Ω j := if j = 0 then univ else ∅
  a _ := 1
  Ω_zero := by simp
  Ω_succ j := by split_ifs <;> simp_all
  Ω_closed j := by split_ifs <;> simp
  Ω_top := by simp
  a_pos := one_pos
  a_mono _ _ _ := le_rfl
  a_top := rfl

/-- The weighted distance of the flat data is at most the `ℓ¹` distance. -/
theorem DomainData.wdist_flat_le {p : ℝ} (z z' : Tor p) :
    wdist (DomainData.flat p) z z' ≤ ENNReal.ofReal (dist1 z z') := by
  simpa [DomainData.flat] using wdist_le (DomainData.flat p) z z'

/-- The `ℓ¹` distance is invariant under translations. -/
theorem dist1_add_right {p : ℝ} (z z' h : Tor p) : dist1 (z + h) (z' + h) = dist1 z z' := by
  simp only [dist1, Pi.add_apply, add_sub_add_right_eq_sub]

/-! ### The cells of a lattice as the cubes of a grid -/

namespace ParamWalks.Grid

variable {p : ℝ} (G : Grid p)

/-- **The translation by half a cube**, `z ↦ z + (M/2, …, M/2)`: it maps the cells
`Lattices.cell M c` centred at the points `c` of `Lattices.Lat p M` onto the cubes
`{⌊z_ν/M⌋ ≡ i_ν}` of the grid. -/
def halfShift : Tor p := projT p fun _ ↦ G.M / 2

/-- **The cube of the grid of the cell centred at `c`**: the cube of `c + (M/2, …, M/2)`. -/
def cellIdx (c : Tor p) : Fin 4 → ZMod G.K := G.idx (c + G.halfShift)

/-- The cube of the point `rM + v + M/2` of a circle, for `-M/2 ≤ v < M/2`, is `r`. -/
theorem idxR_add_half {r : ℤ} {v : ℝ} (hv : -(G.M / 2) ≤ v) (hv' : v < G.M / 2) :
    G.idxR (r * G.M + v + G.M / 2) = r := by
  have hM := G.M_pos
  have e : (r * G.M + v + G.M / 2) / G.M = (v / G.M + 1 / 2) + r := by field_simp; ring
  have h0 : ⌊v / G.M + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    constructor
    · have : -(1 / 2 : ℝ) ≤ v / G.M := by rw [le_div_iff₀ hM]; linarith
      linarith
    · have : v / G.M < 1 / 2 := by rw [div_lt_iff₀ hM]; linarith
      linarith
  simp only [idxR, e, Int.floor_add_intCast, h0, zero_add]

/-- The cube of the cell centred at the lattice point `(r_ν M)_ν` is `(r_ν mod K)_ν`. -/
theorem cellIdx_coe (r : Fin 4 → ℤ) :
    G.cellIdx (fun ν ↦ (((r ν : ℝ) * G.M : ℝ) : AddCircle p)) = fun ν ↦ (r ν : ZMod G.K) := by
  funext ν
  have := G.idxR_add_half (r := r ν) (v := 0) (by linarith [G.M_pos]) (by linarith [G.M_pos])
  rw [add_zero] at this
  exact this

/-- **A point of the interior of the cell of a lattice point `c` lies in the cube `cellIdx c`**
after the translation by half a cube. -/
theorem idx_add_halfShift {c z : Tor p} (hc : c ∈ Lattices.Lat p G.M)
    (hz : ∀ ν, ‖z ν - c ν‖ < G.M / 2) : G.idx (z + G.halfShift) = G.cellIdx c := by
  choose r hr using hc
  have hc' : c = fun ν ↦ (((r ν : ℝ) * G.M : ℝ) : AddCircle p) := funext hr
  subst hc'
  rw [cellIdx_coe]
  funext ν
  obtain ⟨v, hv, hvn⟩ := Lattices.exists_rep (z ν - (((r ν : ℝ) * G.M : ℝ) : AddCircle p))
  have hzν : z ν = ((r ν * G.M + v : ℝ) : AddCircle p) := by
    rw [AddCircle.coe_add, ← hv, add_sub_cancel]
  have hlt : |v| < G.M / 2 := hvn ▸ hz ν
  have e : (z + G.halfShift) ν = ((r ν * G.M + v + G.M / 2 : ℝ) : AddCircle p) := by
    simp only [Pi.add_apply, halfShift, projT, hzν, AddCircle.coe_add]
  rw [show G.idx (z + G.halfShift) ν = G.idxR_periodic.lift ((z + G.halfShift) ν) from rfl, e]
  exact G.idxR_add_half (abs_le.1 hlt.le).1 (abs_lt.1 hlt).2

/-- **Distinct lattice points have distinct cubes.** -/
theorem injOn_cellIdx : InjOn G.cellIdx (Lattices.Lat p G.M) := by
  intro c hc c' hc' h
  choose r hr using hc
  choose r' hr' using hc'
  rw [show c = _ from funext hr, show c' = _ from funext hr', cellIdx_coe, cellIdx_coe] at h
  funext ν
  rw [hr, hr']
  have hK := congrFun h ν
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hK
  obtain ⟨t, ht⟩ := hK
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-t, ?_⟩
  have ht' : ((r' ν : ℤ) : ℝ) - r ν = G.K * t := by exact_mod_cast ht
  rw [zsmul_eq_mul]
  push_cast
  linear_combination G.M * ht' - (t : ℝ) * G.side

end ParamWalks.Grid

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The distance of the old sequence and the `ℓ¹` distance -/

/-- **`|x - x'|₁ ≤ a_n d(x, x')`** if the old sequence has no domain `Ω_{n+1}`: the weight
`a_{j(z)}⁻¹` of `eq:weighted-length` is then at least `a_n⁻¹` (Core, the proof of
`lem:parameter-walks`). -/
theorem dist1_ef_le_mul_dF {n : ℕ} (hn : S.Ω (n + 1) = ∅) (x x' : Fine) :
    dist1 (S.ef x) (S.ef x') ≤ sp S.L S.k n * S.dF x x' := by
  set D := (S.toContSeq).D
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hw : ∀ z, (sp S.L S.k n)⁻¹ ≤ D.weight z := fun z ↦ by
    have hs : D.scale z ≤ n := by
      by_contra h
      have hz : z ∈ S.Ω (D.scale z) := by
        rw [← S.toContSeq_Ω]; exact (D.mem_scale z).1
      rw [← Set.mem_empty_iff_false z, ← hn]
      exact S.Ω_anti (by omega) hz
    refine inv_anti₀ (D.a_pos' _) ?_
    rw [sp_eq_aa]
    exact D.a_mono _ _ hs
  have h : ENNReal.ofReal ((sp S.L S.k n)⁻¹ * dist1 (S.ef x) (S.ef x')) ≤
      wdist D (S.ef x) (S.ef x') :=
    le_iInf fun P ↦ Summation.mul_dist1_le_wlen D P (inv_nonneg.2 hsp.le) fun t _ ↦ hw _
  have h' := (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 h
  rw [inv_mul_le_iff₀ hsp] at h'
  exact h'

/-! ### The cubes of the walks -/

/-- **The cubes of `𝒟` lie in the domains of their scales**: if `Ω_{n+1} = ∅`, every cube of `𝒟`
has a scale of at most `n`. -/
theorem scale_le_of_inD {n : ℕ} (hn : S.Ω (n + 1) = ∅) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : (q.1 : ℕ) ≤ n := by
  obtain ⟨G, -, -, hGΩ, -⟩ := (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)).cellb
  have hGG : G ∈ cell (sM S q.1) G :=
    mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos _) two_pos).le)
  by_contra h
  have := S.Ω_anti (by omega : n + 1 ≤ q.1) (hGΩ hGG)
  rw [hn] at this
  exact this

/-- **The enlarged cubes `□̃^{r+9}` of a walk have sides at most `(20 + 2R_W)M_wa_n`**: two of their
sites are at the `ℓ^∞`-distance at most `(20 + 2R_W)M_wa_n`. -/
theorem dist_ef_le_of_mem_enl {n : ℕ} (hn : S.Ω (n + 1) = ∅) (ω : RWalk hD RW) {c}
    (hc : c ∈ ω.cubes) {x x' : Fine} (hx : x ∈ enl c.1 (c.2 + 9)) (hx' : x' ∈ enl c.1 (c.2 + 9)) :
    dist (S.ef x) (S.ef x') ≤ (20 + 2 * RW) * sM S n := by
  obtain ⟨hq, hr⟩ := ω.mem c hc
  have hs : sM S c.1.1 ≤ sM S n := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    unfold sM sp eta
    gcongr
    exact scale_le_of_inD hn hq
  have h1 : dist (S.ef x) (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hx
  have h2 : dist (S.ef x') (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hx'
  have hr' : (c.2 : ℝ) ≤ RW := by exact_mod_cast hr
  have h0 := sM_pos (S := S) c.1.1
  push_cast at h1 h2
  calc dist (S.ef x) (S.ef x') ≤ dist (S.ef x) (cubeC hM hR (q := c.1)) +
        dist (S.ef x') (cubeC hM hR (q := c.1)) := dist_triangle_right _ _ _
    _ ≤ (20 + 2 * c.2) * sM S c.1.1 := by linarith
    _ ≤ (20 + 2 * RW) * sM S n := by gcongr

/-! ### The chain of the enlarged cubes of a walk -/

/-- **The enlarged cubes `□̃_l^{r_l+9}` of a walk as sets of points of the torus**, translated by
`h`: the chain of sets of `ParamWalks.dω` (empty after the last cube). -/
def RWalk.cubeChain (ω : RWalk hD RW) (h : Tor (ellT S.L S.mT)) : ℕ → Set (Tor (ellT S.L S.mT)) :=
  fun l ↦ if hl : l < ω.cubes.length then
    (fun x ↦ S.ef x + h) '' enl (ω.cubes[l]).1 ((ω.cubes[l]).2 + 9) else ∅

/-- **The `ℓ¹`-length of the chains through the enlarged cubes is at most `a_n d_ω`**: if the old
sequence has no domain `Ω_{n+1}`, the least `ℓ¹`-length of a chain from `y` to `y'` through the
(translated) enlarged cubes of `ω` in their order is at most `a_n d_ω(y, y')`. -/
theorem toReal_dω_le {n : ℕ} (hn : S.Ω (n + 1) = ∅) (ω : RWalk hD RW) (h : Tor (ellT S.L S.mT))
    (y y' : Fine) :
    (ParamWalks.dω (wdist (DomainData.flat _)) (ω.cubeChain h) (ω.cubes.length - 1) (S.ef y + h)
      (S.ef y' + h)).toReal ≤ sp S.L S.k n * ω.dist y y' := by
  set a := sp S.L S.k n
  have ha : 0 < a := Lattices.sp_pos S.Lpos n
  have hpair : ∀ u u' : Fine, wdist (DomainData.flat _) (S.ef u + h) (S.ef u' + h) ≤
      ENNReal.ofReal (a * S.dF u u') := fun u u' ↦
    (DomainData.wdist_flat_le _ _).trans (ENNReal.ofReal_le_ofReal
      (by rw [dist1_add_right]; exact dist1_ef_le_mul_dF hn u u'))
  rw [ω.dist_eq, ← div_le_iff₀' ha]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro d ⟨z, hz, rfl⟩
  rw [div_le_iff₀' ha]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha.le (pathCost_nonneg _ _ _ _)) ?_
  refine (iInf₂_le (fun l ↦ S.ef (z l) + h) fun l hl ↦ ?_).trans ?_
  · have hl' : l < ω.cubes.length := by have := List.length_pos_of_ne_nil ω.ne; omega
    simp only [RWalk.cubeChain, hl', ↓reduceDIte]
    exact ⟨z l, hz l hl', rfl⟩
  · have h0 : ∀ u u' : Fine, 0 ≤ a * S.dF u u' := fun u u' ↦ mul_nonneg ha.le (S.dF_nonneg _ _)
    calc _ ≤ ENNReal.ofReal (a * S.dF y (z 0)) +
          ∑ l ∈ Finset.range (ω.cubes.length - 1), ENNReal.ofReal (a * S.dF (z l) (z (l + 1))) +
          ENNReal.ofReal (a * S.dF (z (ω.cubes.length - 1)) y') := by
          gcongr with l <;> exact hpair _ _
      _ = ENNReal.ofReal (a * pathCost y y' ω.cubes.length z) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ h0 _ _, ← ENNReal.ofReal_add (h0 _ _)
            (Finset.sum_nonneg fun l _ ↦ h0 _ _), ← ENNReal.ofReal_add (add_nonneg (h0 _ _)
            (Finset.sum_nonneg fun l _ ↦ h0 _ _)) (h0 _ _), pathCost, mul_add, mul_add,
            Finset.mul_sum]

/-! ### `eq:parameter-walks` -/

/-- The sites of the fine lattice lie in the interior of the cells of `π_n`. -/
theorem norm_ef_sub_lt {m n : ℕ} {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {x : Fine}
    (hx : S.ef x ∈ cell (piSide (S := S) m n) c) (ν : Fin 4) :
    ‖S.ef x ν - c ν‖ < piSide (S := S) m n / 2 := by
  have hle := mem_cell.1 hx
  have hne : ‖S.ef x - c‖ ≠ piSide (S := S) m n / 2 := by
    rw [piSide_eq_sp]
    exact not_mem_boundary (Lattices.sp_pos S.Lpos 0) (M_pos S.Lpos 0)
      (ellT_eq S.Lpos (Nat.zero_le _)) S.L_odd.pow rfl (S.ef_mem_TL0 x) (by rwa [piSide_eq_sp] at hc)
  exact (coord_le (S.ef x - c) ν).trans_lt (lt_of_le_of_ne hle hne)

/-- If the side `Ma_n` is larger than the torus, the points of the lattice of `π_n` have the
coordinates `0` and `ℓ_𝕋/2` only. -/
theorem lat_piSide_subset_of_lt {m n : ℕ} (h : S.mT + S.k < m + n) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (ν : Fin 4) :
    c ν = 0 ∨ c ν = ((ellT S.L S.mT / 2 : ℝ) : AddCircle (ellT S.L S.mT)) := by
  obtain ⟨r, hr⟩ := hc ν
  set q : ℕ := S.L ^ (m + n - S.k - S.mT)
  have hq : piSide (S := S) m n = q * (ellT S.L S.mT / 2) := by
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    simp only [piSide, RetainedSmallField.gridSide, sp, eta, ellT, q]
    push_cast
    rw [show m + n - S.k - S.mT = (m + n) - (S.k + S.mT) by omega, pow_sub₀ _ hL (by omega)]
    field_simp
    ring
  rw [hr, hq]
  obtain ⟨t, ht | ht⟩ := Int.even_or_odd' (r * q)
  · left
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨t, ?_⟩
    have : ((r * q : ℤ) : ℝ) = 2 * t := by exact_mod_cast ht
    push_cast at this
    rw [zsmul_eq_mul]
    linear_combination (-(ellT S.L S.mT / 2)) * this
  · right
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨t, ?_⟩
    have : ((r * q : ℤ) : ℝ) = 2 * t + 1 := by exact_mod_cast ht
    push_cast at this
    rw [zsmul_eq_mul]
    linear_combination (-(ellT S.L S.mT / 2)) * this

open Classical in
/-- **`eq:parameter-walks`** (Core, `lem:parameter-walks`) for upstream's parameters
`WalkFamilies.walkParam`: in the setting of `def:parameter-operators`(i) (`L ≥ 28`, the cubes of the
walks of side at most `Ma_n/L`, the old sequence without a domain `Ω_{n+1}`), for `κ₁ ≥ 0`,
`δ > 0` with `δM ≥ 2¹⁴κ₁` and `|s(Δ)| ≤ e^{κ₁}` on `σ₀`,
`|s_ω| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}` for every walk `ω` and all sites `y`, `y'`. -/
theorem norm_walkParam_le {m n : ℕ} (hL : 28 ≤ S.L)
    (hm : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hδM : 2 ^ 14 * κ ≤ δ * (S.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κ) (ω : RWalk hD RW) (y y' : Fine) :
    ‖walkParam m n Yc s ω‖ ≤ Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
  set T := (finite_walkParamCubes m n Yc ω).toFinset
  have hT : ∀ c ∈ T, c ∈ walkParamCubes m n Yc ω := fun c hc ↦ (Set.Finite.mem_toFinset _).1 hc
  rw [norm_walkParam]
  rcases le_or_gt (m + n) (S.mT + S.k) with hmn | hmn
  · -- the grid `π_n` of side `Ma_n`, in the units of the torus
    have hside : ellT S.L S.mT =
        ((2 * S.L ^ (S.mT + S.k - (m + n)) : ℕ) : ℝ) * piSide (S := S) m n := by
      rw [ellT_eq (m := S.mT) S.Lpos (Nat.zero_le S.k), piSide_eq_sp, ← mul_assoc]
      congr 1
      norm_cast
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    have : NeZero (2 * S.L ^ (S.mT + S.k - (m + n))) := ⟨by have := S.Lpos; positivity⟩
    let G : ParamWalks.Grid (ellT S.L S.mT) :=
      { K := 2 * S.L ^ (S.mT + S.k - (m + n)), M := piSide (S := S) m n,
        M_pos := piSide_pos m n, side := hside }
    set a := sp S.L S.k n
    have ha : 0 < a := Lattices.sp_pos S.Lpos n
    have hlen : 0 < ω.cubes.length := List.length_pos_of_ne_nil ω.ne
    -- the enlarged cubes of the walk, translated by half a cube
    set C := ω.cubeChain G.halfShift
    set m' := ω.cubes.length - 1
    have hC : ∀ l ≤ m', ∀ x ∈ C l, ∀ x' ∈ C l, ∀ ν,
        ‖x ν - x' ν‖ ≤ (20 + 2 * RW) * sM S n := by
      intro l hl x hx x' hx' ν
      have hl' : l < ω.cubes.length := by omega
      simp only [C, RWalk.cubeChain, hl', ↓reduceDIte] at hx hx'
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨u', hu', rfl⟩ := hx'
      change ‖(S.ef u + G.halfShift) ν - (S.ef u' + G.halfShift) ν‖ ≤ _
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
      refine (norm_le_pi_norm (S.ef u - S.ef u') ν).trans ?_
      rw [← dist_eq_norm]
      exact dist_ef_le_of_mem_enl hn ω (List.getElem_mem hl') hu hu'
    have hne : ∀ l ≤ m', (C l).Nonempty := fun l hl ↦ by
      have hl' : l < ω.cubes.length := by omega
      simp only [C, RWalk.cubeChain, hl', ↓reduceDIte, Set.image_nonempty]
      exact exists_mem_enl hD (ω.mem _ (List.getElem_mem hl')).1 _
    have hεM : 4 * ((20 + 2 * RW) * sM S n) < G.M := by
      have h1 : ((20 + 2 * RW) * S.L * S.L ^ S.mM : ℝ) ≤ (S.L : ℝ) ^ m := by exact_mod_cast hm
      have h2 : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
      have hA : (0 : ℝ) < (20 + 2 * RW) * (S.L : ℝ) ^ S.mM := by
        have := S.Lpos; positivity
      change 4 * ((20 + 2 * RW) * sM S n) < piSide (S := S) m n
      simp only [sM, piSide, RetainedSmallField.gridSide]
      push_cast
      have : 4 * ((20 + 2 * RW) * (S.L : ℝ) ^ S.mM) < (S.L : ℝ) ^ m := by nlinarith
      nlinarith
    -- the cubes of `σ₀` meeting `X(ω)` as cubes of the grid
    have hinj : InjOn G.cellIdx T :=
      G.injOn_cellIdx.mono fun c hc ↦ (hT c hc).1.1
    let s' : (Fin 4 → ZMod G.K) → ℂ := fun i ↦ s (Function.invFunOn G.cellIdx T i)
    have hs' : ∀ c ∈ T, s' (G.cellIdx c) = s c := fun c hc ↦ by
      simp only [s', hinj.leftInvOn_invFunOn hc]
    have hδa : δ / a * G.M = δ * (S.L : ℝ) ^ m := by
      change δ / a * (((S.L ^ m : ℕ) : ℝ) * a) = _
      push_cast
      field_simp
    let σ : Finset (Fin 4 → ZMod G.K) := T.image G.cellIdx
    have hpw : ∏ c ∈ (T.image G.cellIdx).filter
          (fun i ↦ ∃ x ∈ ParamWalks.Xω C m', G.idx x = i), ‖s' c‖ ≤
        Real.exp (16 * κ) * Real.exp (δ / a / 2 * (ParamWalks.dω (wdist (DomainData.flat _)) C m'
          (S.ef y + G.halfShift) (S.ef y' + G.halfShift)).toReal) :=
      ParamWalks.parameter_walks (wdist (DomainData.flat _)) (dist1_le_wdist _)
      (wdist_ne_top _) G.toSys C m'
      (mul_nonneg (by positivity) (sM_pos n).le) hεM hC hne
      (S.ef y + G.halfShift) (S.ef y' + G.halfShift) σ s' hκ (div_pos hδ ha)
      (hδa ▸ hδM)
      (by
        intro i hi
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (show i ∈ σ from hi)
        rw [hs' c hc]
        exact hs c (hT c hc).1)
    -- every cube of `σ₀` meeting `X(ω)` meets the translated chain
    have hfilter : (T.image G.cellIdx).filter
        (fun i ↦ ∃ x ∈ ParamWalks.Xω C m', G.idx x = i) = T.image G.cellIdx := by
      refine Finset.filter_true_of_mem ?_
      simp only [Finset.mem_image]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨-, x, hx, hxc⟩ := hT c hc
      obtain ⟨cc, hcc, hxcc⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hcc
      refine ⟨S.ef x + G.halfShift, ⟨l, by omega, ?_⟩, ?_⟩
      · simp only [C, RWalk.cubeChain, hl, ↓reduceDIte]
        exact ⟨x, hxcc, rfl⟩
      · exact G.idx_add_halfShift (hT c hc).1.1 (norm_ef_sub_lt (hT c hc).1.1 hxc)
    rw [hfilter, Finset.prod_image hinj] at hpw
    rw [Finset.prod_congr rfl fun c hc ↦ by rw [hs' c hc]] at hpw
    refine hpw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
    calc δ / a / 2 * (ParamWalks.dω _ C m' _ _).toReal ≤ δ / a / 2 * (a * ω.dist y y') :=
          mul_le_mul_of_nonneg_left (toReal_dω_le hn ω _ y y') (by positivity)
      _ = δ / 2 * ω.dist y y' := by field_simp
  · -- the lattice of `π_n` has at most `2⁴` points
    have hcard : T.card ≤ 16 := by
      let P : Finset (AddCircle (ellT S.L S.mT)) := {0, ((ellT S.L S.mT / 2 : ℝ) : AddCircle _)}
      have hsub : T ⊆ Fintype.piFinset fun _ ↦ P := fun c hc ↦ by
        rw [Fintype.mem_piFinset]
        intro ν
        rcases lat_piSide_subset_of_lt hmn (hT c hc).1.1 ν with h | h <;> simp [P, h]
      refine (Finset.card_le_card hsub).trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ _ν : Fin 4, P.card ≤ ∏ _ν : Fin 4, 2 :=
            Finset.prod_le_prod fun _ _ ↦ Finset.card_le_two
        _ = 16 := by simp
    calc ∏ c ∈ T, ‖s c‖ ≤ ∏ _c ∈ T, Real.exp κ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c hc ↦ hs c (hT c hc).1
      _ = Real.exp κ ^ T.card := Finset.prod_const _
      _ ≤ Real.exp κ ^ 16 := pow_le_pow_right₀ (Real.one_le_exp hκ) hcard
      _ = Real.exp (16 * κ) * 1 := by rw [← Real.exp_nat_mul, mul_one]; norm_num
      _ ≤ Real.exp (16 * κ) * Real.exp (δ / 2 * ω.dist y y') := by
          gcongr
          exact Real.one_le_exp (mul_nonneg (by positivity) (ω.dist_nonneg y y'))

end WalkFamilies

end CoreLean

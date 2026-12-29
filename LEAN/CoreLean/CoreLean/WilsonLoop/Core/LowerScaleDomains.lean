module

public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.FluctuationGeometry
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover

/-!
# Domains of the lower scales in the grid of the scale `n`

A term of a scale `j < n` lives on a domain `X' ∈ 𝐃_j`, and the exponentiation of the operation of
the order `n` is made in the grid `π_n`.  The term is assigned to the domain `X'^{(n - j)} ∈ 𝐃_n`
which the contractions of `lem:contracted-geometry`(iii) make of `X'`, with three layers in the
first contraction (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:lower-scale-domains`).

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.scaleDomain`: the set `X'^{(n - j)}`.
* `CoreLean.WilsonLoop.CubeSystem.scaleRatio`: the number `λ = (1 + 972 / L) / L`.

## Main statements

* `CubeSystem.IsConn.scaleDomain`, `CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain`,
  `CubeSystem.exists_dinf_le_of_mem_scaleDomain`: `lem:lower-scale-domains`(i).
* `CubeSystem.linSize_scaleDomain_le`: `d_n(X'^{(m)}) ≤ λ^m d_j(X') + 16`, and
  `CubeSystem.scaleRatio_inv_pow_mul_le`: `lem:lower-scale-domains`(ii).
* `CubeSystem.sum_exp_neg_linSize_scaleDomain_le`: the sum over the domains of one scale, and
  `CubeSystem.sum_sum_exp_neg_linSize_scaleDomain_le`: `eq:lower-scale-sum`,
  `lem:lower-scale-domains`(iii).

## Implementation notes

* **The distance in (i)** is stated for the sites of the finest lattice `T^{(0)}`, in units of
  `a₀`, in which the side of `π_n` is `M L^n`: a site of `X'^{(m)}` has a site of `X'` within
  `(L + 3) / (L - 1) · M L^n`.
* **The first contraction** is `CubeGrid.activityCentre`, the smallest union of cubes of the coarser
  grid which contains `Z^{∼3}`, and the others are `CubeSystem.contractTo`.  So `scaleDomain`
  differs from `contractTo` from `π_j` to `π_n` (`def:collection`) by the three layers, in the place
  of one, in the first contraction; it is the larger set (`contractTo_subset_scaleDomain`).

## References

* Core, `lem:lower-scale-domains`, `eq:lower-scale-sum`, `lem:contracted-geometry`(iii),
  `def:collection`, `lem:cube-count`, `eq:domain-sum`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes
open PolymerGrid (D7)

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The points of `Z'_l` are close to `Z`** (Core, the proof of `lem:lower-scale-domains`(i)): a
site of the union `Z'_l` of the cubes of the coarser grid `G` which contain a cube of `Z^{∼l}` has a
site of `Z` within the `ℓ^∞`-distance of the side of `G` and `l` sides of `g`. -/
theorem exists_dinf_le_of_mem_cover_enlargeIter (h : g.side ∣ G.side) {l : ℕ} {Z : Finset g.Idx}
    {x : Site n} (hx : x ∈ G.unionSites (cover g G (enlargeIter l Z))) :
    ∃ y ∈ g.unionSites Z, Blocks.dinf x y ≤ G.side + l * g.side := by
  obtain ⟨c, hc, hcx⟩ := mem_cover.1 (mem_unionSites.1 hx)
  obtain ⟨c₀, hc₀, hcc₀⟩ := mem_enlargeIter.1 hc
  have hcc : Near l (g.cubeOf (g.centre c)) (g.cubeOf (g.centre c₀)) := by
    simpa using hcc₀.symm
  obtain ⟨z, hz, hcz⟩ := g.exists_cubeOf_eq_dinf_le hcc
  refine ⟨z, mem_unionSites.2 (by simpa [hz] using hc₀), ?_⟩
  have h1 : Blocks.dinf x (g.centre c) ≤ G.side - 1 := G.dinf_le_side_sub_one_of_mem_sites
    (mem_sites.2 rfl) (mem_sites.2 (by rw [← parent_cubeOf h, cubeOf_centre, hcx]))
  have := Blocks.dinf_triangle x (g.centre c) z
  omega

end CubeGrid

namespace CubeSystem

open CubeGrid

variable {C : CubeSystem} {j n : ℕ}

variable (C) in
/-- **The domain `X'^{(n - j)}` of the scale `n`** (Core, `lem:lower-scale-domains`): the operation
`Z ↦ Z'_3` of `lem:contracted-geometry`(iii) from `π_j` to `π_{j+1}`, followed by the operations
`Z ↦ Z'` from `π_i` to `π_{i+1}`, `j + 1 ≤ i < n`.  `CubeSystem.contractTo` from `π_j` to `π_n` has
the operation `Z ↦ Z'`, with one layer in the place of three, also in the first contraction; see
`contractTo_subset_scaleDomain`. -/
noncomputable def scaleDomain (hjn : j < n) (hn : n ≤ C.k)
    (X : Finset (C.pi j (hjn.le.trans hn)).Idx) : Finset (C.pi n hn).Idx :=
  C.contractTo (Nat.succ_le_of_lt (hjn.trans_le hn)) (Nat.succ_le_of_lt hjn) hn
    (activityCentre (C.pi j (hjn.le.trans hn)) (C.pi (j + 1) (hjn.trans_le hn)) X)

variable (C) in
/-- The number `λ = (1 + 972 / L) / L` of `lem:lower-scale-domains` (Core). -/
noncomputable def scaleRatio : ℝ :=
  (1 + 972 / C.L) / C.L

@[simp]
theorem scaleDomain_succ_self (hj : j + 1 ≤ C.k) (X : Finset (C.pi j (by omega)).Idx) :
    C.scaleDomain (Nat.lt_succ_self j) hj X = activityCentre (C.pi j _) (C.pi (j + 1) hj) X :=
  contractTo_self hj _

theorem scaleDomain_succ (hjn : j < n) (hn : n + 1 ≤ C.k) (X : Finset (C.pi j (by omega)).Idx) :
    C.scaleDomain (hjn.trans (Nat.lt_succ_self n)) hn X =
      meet (C.pi n (by omega)) (C.pi (n + 1) hn) (C.scaleDomain hjn (by omega) X) :=
  contractTo_succ (Nat.succ_le_of_lt hjn) hn _

theorem scaleDomain_mono (hjn : j < n) (hn : n ≤ C.k) {X Y : Finset (C.pi j (by omega)).Idx}
    (hXY : X ⊆ Y) : C.scaleDomain hjn hn X ⊆ C.scaleDomain hjn hn Y :=
  contractTo_mono _ _ (activityCentre_mono hXY)

/-- The contraction of `def:collection` (Core), with one layer at every step, lies in `X'^{(m)}`,
which has three layers in the first step. -/
theorem contractTo_subset_scaleDomain (hjn : j < n) (hn : n ≤ C.k)
    (X : Finset (C.pi j (by omega)).Idx) :
    C.contractTo (hjn.le.trans hn) hjn.le hn X ⊆ C.scaleDomain hjn hn X := by
  induction n, Nat.succ_le_of_lt hjn using Nat.le_induction with
  | base =>
    rw [scaleDomain_succ_self, contractTo_succ le_rfl, contractTo_self, meet_eq_cover_enlarge,
      ← enlargeIter_one]
    exact cover_mono (enlargeIter_mono_left (by norm_num) X)
  | succ n hjn' ih =>
    rw [scaleDomain_succ hjn', contractTo_succ (Nat.le_of_lt hjn')]
    exact meet_mono (ih hjn' (by omega) X)

/-- **`X'^{(m)}` is a domain** (Core, `lem:lower-scale-domains`(i)). -/
theorem IsConn.scaleDomain (hjn : j < n) (hn : n ≤ C.k) {X : Finset (C.pi j (by omega)).Idx}
    (hX : Cubes.IsConn X) : Cubes.IsConn (C.scaleDomain hjn hn X) :=
  IsConn.contractTo _ _
    (CubeGrid.IsConn.cover (C.pi_side_dvd_pi_of_le (Nat.le_succ j) _) (hX.enlargeIter 3))

theorem scaleDomain_mem_domains (hjn : j < n) (hn : n ≤ C.k) {X : Finset (C.pi j (by omega)).Idx}
    (hX : X ∈ domains (C.pi j (by omega)).num) :
    C.scaleDomain hjn hn X ∈ domains (C.pi n hn).num :=
  mem_domains.2 (IsConn.scaleDomain hjn hn (mem_domains.1 hX))

/-- **`X'^{(m)}` contains `X'^{∼3}`** (Core, `lem:lower-scale-domains`(i)). -/
theorem unionSites_enlargeIter_three_subset_scaleDomain (hjn : j < n) (hn : n ≤ C.k)
    (X : Finset (C.pi j (by omega)).Idx) :
    (C.pi j (by omega)).unionSites (enlargeIter 3 X) ⊆
      (C.pi n hn).unionSites (C.scaleDomain hjn hn X) := by
  refine Subset.trans ?_ (unionSites_subset_contractTo _ _ _)
  rw [← unionSites_refine (C.pi_side_dvd_pi_of_le (Nat.le_succ j) (by omega))]
  exact unionSites_mono (enlargeIter_subset_refine_activityCentre X)

/-- `X' ⊆ X'^{(m)}`, in the cubes of `π_j`. -/
theorem subset_refine_scaleDomain (hjn : j < n) (hn : n ≤ C.k)
    (X : Finset (C.pi j (by omega)).Idx) :
    X ⊆ refine (C.pi j (by omega)) (C.pi n hn) (C.scaleDomain hjn hn X) := by
  rw [← unionSites_subset_unionSites, unionSites_refine (C.pi_side_dvd_pi_of_le hjn.le hn)]
  exact (unionSites_mono (subset_enlargeIter 3 X)).trans
    (unionSites_enlargeIter_three_subset_scaleDomain hjn hn X)

/-- **The points of `X'^{(m)}` are close to `X'`** (Core, `lem:lower-scale-domains`(i)): within
`(L + 3) / (L - 1) · M a_n`, here in units of `a₀`. -/
theorem exists_dinf_le_of_mem_scaleDomain (hjn : j < n) (hn : n ≤ C.k)
    {X : Finset (C.pi j (by omega)).Idx} {x : Site C.size}
    (hx : x ∈ (C.pi n hn).unionSites (C.scaleDomain hjn hn X)) :
    ∃ y ∈ (C.pi j (by omega)).unionSites X,
      (Blocks.dinf x y : ℝ) ≤ (C.L + 3) / (C.L - 1) * (C.M * C.L ^ n) := by
  have hL : 1 < C.L := C.one_lt_L
  have hL' : (0 : ℝ) < C.L - 1 := by
    have : (1 : ℝ) < C.L := by exact_mod_cast hL
    linarith
  suffices h : ∃ y ∈ (C.pi j (by omega)).unionSites X,
      ((C.L : ℝ) - 1) * Blocks.dinf x y ≤ (C.L + 3) * (C.M * C.L ^ n) by
    obtain ⟨y, hy, hxy⟩ := h
    refine ⟨y, hy, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hL']
    linarith
  have hML : (0 : ℝ) ≤ C.M * C.L ^ n := by positivity
  induction n, Nat.succ_le_of_lt hjn using Nat.le_induction generalizing x with
  | base =>
    rw [scaleDomain_succ_self, activityCentre] at hx
    obtain ⟨y, hy, hxy⟩ := exists_dinf_le_of_mem_cover_enlargeIter
      (C.pi_side_dvd_pi_of_le (Nat.le_succ j) hn) hx
    refine ⟨y, hy, ?_⟩
    rw [pi_side, pi_side] at hxy
    have hxy' : (Blocks.dinf x y : ℝ) ≤ C.M * C.L ^ (j + 1) + 3 * (C.M * C.L ^ j) := by
      exact_mod_cast hxy
    have := mul_le_mul_of_nonneg_left hxy' hL'.le
    have h0 : (0 : ℝ) ≤ (C.L + 3) * (C.M * C.L ^ j) := by positivity
    refine this.trans ?_
    rw [Nat.succ_eq_add_one, pow_succ]
    linarith
  | succ n hjn' ih =>
    rw [scaleDomain_succ hjn', meet_eq_cover_enlarge, ← enlargeIter_one] at hx
    obtain ⟨z, hz, hxz⟩ := exists_dinf_le_of_mem_cover_enlargeIter
      (C.pi_side_dvd_pi_of_le (Nat.le_succ n) hn) hx
    obtain ⟨y, hy, hzy⟩ := ih hjn' (by omega) hz (by positivity)
    refine ⟨y, hy, ?_⟩
    have hxy := Blocks.dinf_triangle x z y
    rw [pi_side, pi_side] at hxz
    have hxz' : (Blocks.dinf x y : ℝ) ≤
        C.M * C.L ^ (n + 1) + 1 * (C.M * C.L ^ n) + Blocks.dinf z y := by
      exact_mod_cast hxy.trans (Nat.add_le_add_right hxz _)
    have := mul_le_mul_of_nonneg_left hxz' hL'.le
    have h0 : (0 : ℝ) ≤ (C.L - 1) * (C.M * C.L ^ n) := mul_nonneg hL'.le (by positivity)
    refine this.trans ?_
    rw [pow_succ]
    linarith

/-! ### The linear size -/

theorem scaleRatio_pos : 0 < C.scaleRatio := by
  have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [scaleRatio]
  positivity

/-- `λ ≤ 9/20` for `L ≥ 49` (Core, `lem:lower-scale-domains`). -/
theorem scaleRatio_le (hL : 49 ≤ C.L) : C.scaleRatio ≤ 9 / 20 := by
  have hL' : (49 : ℝ) ≤ C.L := by exact_mod_cast hL
  rw [scaleRatio, div_le_iff₀ (by linarith)]
  have : 972 / (C.L : ℝ) ≤ 972 / 49 := by gcongr
  linarith

/-- **The linear size of `X'^{(m)}`** (Core, the proof of `lem:lower-scale-domains`(ii)):
`d_n(X'^{(m)}) ≤ λ^m d_j(X') + 16`. -/
theorem linSize_scaleDomain_le (hL : 49 ≤ C.L) (hjn : j < n) (hn : n ≤ C.k)
    {X : Finset (C.pi j (by omega)).Idx} (hX : Cubes.IsConn X) :
    (C.pi n hn).linSize (C.scaleDomain hjn hn X) ≤
      C.scaleRatio ^ (n - j) * (C.pi j (by omega)).linSize X + 16 := by
  have hL' : (49 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < C.L := by linarith
  have hratio : ∀ i (hi : i + 1 ≤ C.k),
      (C.pi (i + 1) hi).side / (C.pi i (by omega)).side = C.L := fun i hi ↦ by
    rw [C.pi_side_div (Nat.le_succ i) (by omega) hi, Nat.succ_eq_add_one, Nat.add_sub_cancel_left,
      pow_one]
  induction n, Nat.succ_le_of_lt hjn using Nat.le_induction with
  | base =>
    have h := linSize_cover_enlargeIter_le (g := C.pi j (by omega)) (G := C.pi (j + 1) hn)
      (C.pi_side_dvd_pi_of_le (Nat.le_succ j) hn) (l := 3) (by rw [hratio j hn]; omega) hX
    rw [hratio j hn] at h
    rw [scaleDomain_succ_self, activityCentre]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one, scaleRatio]
    refine le_of_mul_le_mul_left (h.trans ?_) hL0
    have : (C.L : ℝ) * ((1 + 972 / C.L) / C.L * (C.pi j (by omega)).linSize X + 16) =
      (1 + 972 / C.L) * (C.pi j (by omega)).linSize X + 16 * C.L := by field_simp
    rw [this]
    norm_num
    linarith
  | succ n hjn' ih =>
    have ih := ih hjn' (by omega) hX hratio
    have h := linSize_cover_enlargeIter_le (g := C.pi n (by omega)) (G := C.pi (n + 1) hn)
      (C.pi_side_dvd_pi_of_le (Nat.le_succ n) hn) (l := 1) (by rw [hratio n hn]; omega)
      (IsConn.scaleDomain hjn' (by omega) hX)
    rw [hratio n hn] at h
    rw [scaleDomain_succ hjn', meet_eq_cover_enlarge, ← enlargeIter_one,
      Nat.succ_sub (Nat.le_of_lt hjn'), pow_succ']
    set s := (C.pi n (by omega)).linSize (C.scaleDomain hjn' (by omega) X)
    have hs : 0 ≤ s := linSize_nonneg _
    have h1 : (C.pi (n + 1) hn).linSize (cover (C.pi n (by omega)) (C.pi (n + 1) hn)
        (enlargeIter 1 (C.scaleDomain hjn' (by omega) X))) ≤ C.scaleRatio * s + 162 / C.L := by
      refine le_of_mul_le_mul_left (h.trans ?_) hL0
      have e : (C.L : ℝ) * (C.scaleRatio * s + 162 / C.L) = (1 + 972 / C.L) * s + 162 := by
        rw [scaleRatio]; field_simp
      rw [e]
      have : 324 / (C.L : ℝ) ≤ 972 / C.L := by gcongr; norm_num
      have := mul_le_mul_of_nonneg_right this hs
      push_cast
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left ih (scaleRatio_pos (C := C)).le
    have h3 := scaleRatio_le hL
    have h4 : 162 / (C.L : ℝ) ≤ 162 / 49 := by gcongr
    rw [mul_assoc]
    linarith

/-- **`d_j(X') ≥ λ^{-m} (d_n(X'^{(m)}) - 16)`** (Core, `lem:lower-scale-domains`(ii)). -/
theorem scaleRatio_inv_pow_mul_le (hL : 49 ≤ C.L) (hjn : j < n) (hn : n ≤ C.k)
    {X : Finset (C.pi j (by omega)).Idx} (hX : Cubes.IsConn X) :
    (C.scaleRatio ^ (n - j))⁻¹ * ((C.pi n hn).linSize (C.scaleDomain hjn hn X) - 16) ≤
      (C.pi j (by omega)).linSize X := by
  rw [inv_mul_le_iff₀ (pow_pos scaleRatio_pos _)]
  linarith [linSize_scaleDomain_le hL hjn hn hX]

/-! ### The sum over the domains of the lower scales -/

/-- **The sum over the domains of one lower scale** (Core, the proof of
`lem:lower-scale-domains`(iii)): for `d = d_n(Y) ≥ max{32, 8 log L}` the domains `X' ∈ 𝐃_j` with
`X'^{(n - j)} = Y` have a sum of at most `2⁹ c_dom e^{-(κ̃ - κ_c - 2) (10/9)^{n-j} d}`. -/
theorem sum_exp_neg_linSize_scaleDomain_le (hL : 49 ≤ C.L) (hjn : j < n) (hn : n ≤ C.k) {κ : ℝ}
    (hκ : kappaC + 2 ≤ κ) {Y : Finset (C.pi n hn).Idx} (hY : Cubes.IsConn Y)
    (hd : 32 ≤ (C.pi n hn).linSize Y) (hdL : 8 * Real.log C.L ≤ (C.pi n hn).linSize Y) :
    ∑ X ∈ domains (C.pi j (by omega)).num with C.scaleDomain hjn hn X = Y,
        Real.exp (-(κ * (C.pi j (by omega)).linSize X)) ≤
      2 ^ 9 * D7 *
        Real.exp (-((κ - kappaC - 2) * ((10 / 9) ^ (n - j) * (C.pi n hn).linSize Y))) := by
  classical
  set d := (C.pi n hn).linSize Y with hd_def
  set g := C.pi j (by omega)
  set m := n - j with hm_def
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  -- `ν = (20/9)^m / 2` is at least `1`, `m / 2` and `(10/9)^m`
  set ν : ℝ := (20 / 9) ^ m / 2 with hν
  have hbern : 1 + (m : ℝ) * (11 / 9) ≤ (20 / 9) ^ m :=
    (one_add_mul_le_pow (by norm_num) m).trans_eq (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hν1 : 1 ≤ ν := by rw [hν]; linarith
  have hνm : (m : ℝ) / 2 ≤ ν := by rw [hν]; linarith
  have hν' : (10 / 9 : ℝ) ^ m ≤ ν := by
    have h2 : (2 : ℝ) ≤ 2 ^ m := by
      simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (by omega : 1 ≤ m)
    have e : (20 / 9 : ℝ) ^ m = 2 ^ m * (10 / 9) ^ m := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (10 / 9) ^ m)
    rw [hν, e]
    linarith
  -- the linear size of a domain of the sum
  have hsize : ∀ X, Cubes.IsConn X → C.scaleDomain hjn hn X = Y → ν * d ≤ g.linSize X := by
    intro X hX hXY
    refine le_trans ?_ (scaleRatio_inv_pow_mul_le hL hjn hn hX)
    rw [hXY, ← hd_def, ← inv_pow]
    have h1 : (20 / 9 : ℝ) ≤ C.scaleRatio⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) scaleRatio_pos]
      exact (scaleRatio_le hL).trans (by norm_num)
    calc ν * d = (20 / 9) ^ m * (d / 2) := by rw [hν]; ring
      _ ≤ C.scaleRatio⁻¹ ^ m * (d - 16) := by gcongr; linarith
  calc ∑ X ∈ domains g.num with C.scaleDomain hjn hn X = Y, Real.exp (-(κ * g.linSize X))
      ≤ ∑ X ∈ domains g.num with C.scaleDomain hjn hn X = Y,
          Real.exp (-((κ - kappaC) * (ν * d))) * Real.exp (-(kappaC * g.linSize X)) := by
        refine sum_le_sum fun X hX ↦ ?_
        obtain ⟨hX, hXY⟩ := mem_filter.1 hX
        rw [← Real.exp_add]
        have := mul_le_mul_of_nonneg_left (hsize X (mem_domains.1 hX) hXY)
          (by linarith : 0 ≤ κ - kappaC)
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ Real.exp (-((κ - kappaC) * (ν * d))) * (#(refine g (C.pi n hn) Y) * D7) := by
        rw [← mul_sum]
        gcongr
        calc _ ≤ ∑ Q ∈ refine g (C.pi n hn) Y, ∑ X ∈ domains g.num with Q ∈ X,
              Real.exp (-(kappaC * g.linSize X)) := by
              refine sum_le_sum_sum_of_forall_exists_mem (fun X hX ↦ ?_)
                fun _ _ _ _ ↦ (Real.exp_pos _).le
              obtain ⟨hX, hXY⟩ := mem_filter.1 hX
              obtain ⟨Q, hQ⟩ := (mem_domains.1 hX).nonempty
              exact ⟨Q, hXY ▸ subset_refine_scaleDomain hjn hn X hQ, mem_filter.2 ⟨hX, hQ⟩⟩
          _ ≤ ∑ _Q ∈ refine g (C.pi n hn) Y, D7 :=
              sum_le_sum fun Q _ ↦ g.sum_exp_neg_linSize_le_D7 le_rfl Q
          _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (-((κ - kappaC) * (ν * d))) *
          (2 ^ 9 * Real.exp (ν * d) * Real.exp (ν * d) * D7) := by
        have hD7 := PolymerGrid.D7_pos.le
        gcongr
        rw [card_refine (C.pi_side_dvd_pi_of_le hjn.le hn), C.pi_side_div hjn.le _ hn,
          Nat.cast_mul]
        gcongr
        · refine (card_le_two_pow_nine_mul (g := C.pi n hn) hY).trans ?_
          have h1 := Real.add_one_le_exp d
          have h2 : Real.exp d ≤ Real.exp (ν * d) :=
            Real.exp_le_exp.2 (le_mul_of_one_le_left (by linarith) hν1)
          linarith
        · have e : (((C.L ^ (n - j)) ^ 4 : ℕ) : ℝ) = Real.exp (4 * m * Real.log C.L) := by
            rw [mul_assoc, ← Real.log_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              ← Real.log_pow, Real.exp_log (by positivity)]
            push_cast
            rfl
          rw [e]
          have h1 := mul_le_mul_of_nonneg_left hdL (by positivity : (0 : ℝ) ≤ m / 2)
          have h2 := mul_le_mul_of_nonneg_right hνm (by linarith : 0 ≤ d)
          exact Real.exp_le_exp.2 (by linarith)
    _ = 2 ^ 9 * D7 * Real.exp (-((κ - kappaC - 2) * (ν * d))) := by
        rw [show -((κ - kappaC - 2) * (ν * d)) = -((κ - kappaC) * (ν * d)) + ν * d + ν * d by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ _ := by
        have hD7 := PolymerGrid.D7_pos.le
        have hκ' : 0 ≤ κ - kappaC - 2 := by linarith
        have hd0 : 0 ≤ d := by linarith
        gcongr

/-- **The sum over the domains of the lower scales** (Core, `eq:lower-scale-sum`,
`lem:lower-scale-domains`(iii)): for `κ̃ ≥ κ_c + 8` and a domain `Y ∈ 𝐃_n` with
`d_n(Y) ≥ max{32, 8 log L}`, the sum over the scales `j < n` and the domains `X' ∈ 𝐃_j` with
`X'^{(n - j)} = Y` of `e^{-κ̃ d_j(X')}` is at most `2¹⁰ c_dom e^{-(10/9) (κ̃ - κ_c - 2) d_n(Y)}`. -/
theorem sum_sum_exp_neg_linSize_scaleDomain_le (hL : 49 ≤ C.L) (hn : n ≤ C.k) {κ : ℝ}
    (hκ : kappaC + 8 ≤ κ) {Y : Finset (C.pi n hn).Idx} (hY : Cubes.IsConn Y)
    (hd : 32 ≤ (C.pi n hn).linSize Y) (hdL : 8 * Real.log C.L ≤ (C.pi n hn).linSize Y) :
    ∑ j : Fin n, ∑ X ∈ domains (C.pi j (j.2.le.trans hn)).num with C.scaleDomain j.2 hn X = Y,
        Real.exp (-(κ * (C.pi j (j.2.le.trans hn)).linSize X)) ≤
      2 ^ 10 * D7 * Real.exp (-(10 / 9 * (κ - kappaC - 2) * (C.pi n hn).linSize Y)) := by
  set d := (C.pi n hn).linSize Y
  set c := (κ - kappaC - 2) * d with hc_def
  have hc : 6 * 32 ≤ c := mul_le_mul (by linarith) hd (by norm_num) (by linarith)
  have hD7 := PolymerGrid.D7_pos.le
  -- the terms decrease geometrically in `m = n - j`
  have hterm : ∀ i : ℕ, Real.exp (-(c * (10 / 9) ^ (i + 1))) ≤
      Real.exp (-(10 / 9 * c)) * (1 / 2) ^ i := fun i ↦ by
    have hbern : 1 + (i : ℝ) * (1 / 9) ≤ (10 / 9) ^ i :=
      (one_add_mul_le_pow (by norm_num) i).trans_eq (by norm_num)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.exp (-(c * (10 / 9) ^ (i + 1))) ≤ Real.exp (-(10 / 9 * c) + i * -1) := by
          refine Real.exp_le_exp.2 ?_
          have h1 := mul_le_mul_of_nonneg_left hbern (by linarith : 0 ≤ 10 / 9 * c)
          have h3 : (i : ℝ) * (6 * 32) ≤ i * c := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg i)
          have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          rw [pow_succ]
          nlinarith
      _ = Real.exp (-(10 / 9 * c)) * Real.exp (-1) ^ i := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ j : Fin n, 2 ^ 9 * D7 * Real.exp (-(c * (10 / 9) ^ (n - j))) := by
        refine sum_le_sum fun j _ ↦ ?_
        have e : c * (10 / 9) ^ (n - j) = (κ - kappaC - 2) * ((10 / 9) ^ (n - j) * d) := by
          rw [hc_def]
          ring
        rw [e]
        exact sum_exp_neg_linSize_scaleDomain_le hL j.2 hn (by linarith) hY hd hdL
    _ = ∑ i ∈ range n, 2 ^ 9 * D7 * Real.exp (-(c * (10 / 9) ^ (i + 1))) := by
        rw [Fin.sum_univ_eq_sum_range fun j ↦ 2 ^ 9 * D7 * Real.exp (-(c * (10 / 9) ^ (n - j))),
          ← sum_range_reflect]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [show n - (n - 1 - i) = i + 1 by have := mem_range.1 hi; omega]
    _ ≤ ∑ i ∈ range n, 2 ^ 9 * D7 * (Real.exp (-(10 / 9 * c)) * (1 / 2) ^ i) := by
        gcongr with i _
        exact hterm i
    _ ≤ 2 ^ 9 * D7 * (Real.exp (-(10 / 9 * c)) * 2) := by
        rw [← mul_sum, ← mul_sum]
        gcongr
        exact sum_geometric_two_le n
    _ = _ := by
        rw [hc_def, ← mul_assoc (10 / 9 : ℝ)]
        ring

end CubeSystem

end CoreLean.WilsonLoop

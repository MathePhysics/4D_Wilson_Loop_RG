module

public import CoreLean.ContractedOne
public import CoreLean.CubeAsm7
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CollectedTerms

@[expose] public section

/-!
# The bound of the collected terms

Core (`BALABAN_CORE.tex`), `lem:collected-terms`(i).

* `CubeGrid.linSize_meet_le`: `t d(Z') ≤ (1 + 324/t) d(Z) + 162` (`lem:contracted-geometry`(iii) for `D = ∅`).
* `CubeSystem.linSize_contractIter_le`: `2^D d_m(X^{(D)}) ≤ d_j(X) + 12·2^D`; `CubeSystem.two_mul_linSize_contractIter_le`:
  `d_j(X) ≥ 2d_m(X^{(D)}) - 24`.
* `RTermFamily.norm_sum_valueOn_le`: the bound `eq:collected-bound` of the sum of the terms over any set of domains `X` with `X^{(D)} = X̂`.
* `RTermFamily.norm_collectedFamily_le`: `eq:collected-bound`.

The rate `(23/20)κ` needs `2κ_c + 1 ≤ (17/20)κ`, the condition which the proof of the core imposes.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The full linear size under the contraction** (`lem:contracted-geometry`(iii), the first inequality): for nested grids of the ratio `t` and a
connected union `Z` of cubes of `g`, `t d_G(Z') ≤ (1 + 324/t) d_g(Z) + 162`. -/
theorem linSize_meet_le (h : g.side ∣ G.side) (hlt : g.side < G.side) {Z : Finset g.Idx} (hZ : Cubes.IsConn Z) :
    ((G.side / g.side : ℕ) : ℝ) * G.linSize (meet g G Z) ≤ (1 + 324 / ((G.side / g.side : ℕ) : ℝ)) * g.linSize Z + 162 := by
  obtain ⟨hh, hs⟩ : ∃ hh, 2 * hh + 1 = G.side / g.side := ⟨_, two_mul_half_add_one h⟩
  have hn : g.toContracted.n = (2 * hh + 1) * G.num := num_eq_of_two_mul_add_one hs h
  have hh1 : 1 ≤ hh := by
    have h2 : 1 < G.side / g.side := (Nat.lt_div_iff_mul_lt' h 1).2 (by rwa [mul_one])
    omega
  have hprime : meet g G Z = Contracted.Grid.prime hn Z := meet_eq_prime h hn Z
  have hcoarse : ∀ A B : Finset G.Idx, (Contracted.Grid.coarse g.toContracted hh G.num hn).d A B = G.toContracted.d A B :=
    fun A B => Contracted.Grid.d_congr_grid (by
      rw [← side_mul_div_side h, ← hs]
      push_cast
      ring) A B
  rw [linSize_of_isConn (IsConn.meet h hZ), linSize_of_isConn hZ, ← hcoarse, hprime, ← hs]
  exact Contracted.Grid.contracted_iii_one hh1 hZ

/-- `#Y ≤ 2⁹e^{d(Y)}` for a connected union (`lem:cube-count`). -/
theorem card_le_exp_linSize {Y : Finset g.Idx} (hY : IsConn Y) : (#Y : ℝ) ≤ 2 ^ 9 * Real.exp (g.linSize Y) :=
  (card_le_two_pow_nine_mul g hY).trans (mul_le_mul_of_nonneg_left (by
    rw [add_comm]; exact Real.add_one_le_exp _) (by norm_num))

/-- The sum over the domains which contain a cube (`eq:domain-sum`). -/
theorem sum_exp_linSize_le {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (c : g.Idx) (𝓕 : Finset (Finset g.Idx))
    (h𝓕 : ∀ Y ∈ 𝓕, c ∈ Y ∧ IsConn Y) : ∑ Y ∈ 𝓕, Real.exp (-(κ * g.linSize Y)) ≤ 2 ^ (6 * 2 ^ 10) + 1 := by
  refine le_trans (le_of_eq (sum_congr rfl fun Y hY => ?_))
    (RetainedSmallField.finset_domain_sum (s := g.side) (by exact_mod_cast g.side_pos) hκ c 𝓕 h𝓕)
  rw [linSize_eq_size g (h𝓕 Y hY).2, neg_mul]

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j : ℕ}

/-- `2^D d_m(X^{(D)}) ≤ d_j(X) + 12(2^D - 1)`, the `D` applications of `d(Z') ≤ ½d(Z) + 6`. -/
theorem linSize_contractIter_le (hL : 28 ≤ C.L) {D : ℕ} (h : j + D ≤ C.k) {X : Finset (C.pi j (by omega)).Idx} (hX : IsConn X) :
    2 ^ D * (C.pi (j + D) h).linSize (C.contractIter j D h X) ≤ (C.pi j (by omega)).linSize X + 12 * (2 ^ D - 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hs : (C.pi (j + D + 1) h).side = (C.pi (j + D) (by omega)).side * C.L := by
      rw [CubeSystem.pi_side, CubeSystem.pi_side, pow_succ, mul_assoc]
    have h1 := CubeGrid.linSize_meet_le (g := C.pi (j + D) (by omega)) (G := C.pi (j + D + 1) h) (C.pi_side_dvd_pi_of_le (by omega) _)
      (by rw [hs]; exact lt_mul_of_one_lt_right (C.pi _ _).side_pos C.one_lt_L) (IsConn.contractIter (j := j) (D := D) (by omega) hX)
    rw [hs, Nat.mul_div_cancel_left _ (C.pi _ _).side_pos] at h1
    have hL' : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    have hL0 : (0 : ℝ) < C.L := by linarith only [hL']
    have hd0 := (C.pi (j + D) (by omega)).linSize_nonneg (C.contractIter j D (by omega) X)
    -- one step
    have h2 : (C.pi (j + (D + 1)) h).linSize (C.contractIter j (D + 1) h X) ≤
        (C.pi (j + D) (by omega)).linSize (C.contractIter j D (by omega) X) / 2 + 6 := by
      refine le_of_mul_le_mul_left (h1.trans ?_) hL0
      have h3 : 1 + 324 / (C.L : ℝ) ≤ C.L / 2 := by
        have h4 : 324 / (C.L : ℝ) ≤ 324 / 28 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL'
        have h5 : (324 : ℝ) / 28 ≤ 12 := by norm_num
        linarith only [h4, h5, hL']
      have h6 := mul_le_mul_of_nonneg_right h3 hd0
      linarith only [h6, hL']
    have h7 := mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_two (D + 1) : (0 : ℝ) ≤ 2 ^ (D + 1))
    have h8 := ih (by omega) hX
    rw [pow_succ] at h7 ⊢
    linarith only [h7, h8]

/-- **`d_j(X) ≥ 2d_m(X^{(D)}) - 24`** for `D ≥ 1` (`lem:collected-terms`(i)). -/
theorem two_mul_linSize_contractIter_le (hL : 28 ≤ C.L) {D : ℕ} (hD : 1 ≤ D) (h : j + D ≤ C.k) {X : Finset (C.pi j (by omega)).Idx} (hX : IsConn X) :
    2 * (C.pi (j + D) h).linSize (C.contractIter j D h X) - 24 ≤ (C.pi j (by omega)).linSize X := by
  have h1 := linSize_contractIter_le hL h hX
  have h2 : (2 : ℝ) ≤ 2 ^ D := le_self_pow₀ one_le_two (by omega)
  have hd0 := (C.pi j (by omega)).linSize_nonneg X
  rcases le_total 12 ((C.pi (j + D) h).linSize (C.contractIter j D h X)) with h3 | h3
  · have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h3)
    linarith only [h1, h4]
  · linarith only [h3, hd0]

end CubeSystem

variable {N : ℕ} {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} {G : GaugeGroup N}

/-- **The sum of `eq:collected-bound`**: the sum of `ϱe^{-κd_j(X)}` over any set of domains `X` with `X^{(D)} = X̂`. -/
theorem CubeSystem.sum_collectedFrom_le (hL : 28 ≤ C.L) {ϱ κ : ℝ} (hϱ : 0 ≤ ϱ) (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {D : ℕ} (hD : 1 ≤ D) (h : j + D ≤ C.k)
    {Xh : Finset (C.pi (j + D) h).Idx} (hXh : IsConn Xh) {𝓕 : Finset (Finset (C.pi j hj).Idx)} (h𝓕 : 𝓕 ⊆ CubeSystem.collectedFrom C j D h Xh) :
    ∑ X ∈ 𝓕, ϱ * Real.exp (-κ * (C.pi j hj).linSize X) ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ *
      Real.exp (-(23 / 20 * κ * (C.pi (j + D) h).linSize Xh)) := by
  classical
  obtain ⟨κc, hκc⟩ : ∃ κc : ℝ, κc = 2 ^ 9 * (6 * Real.log 2 + 1) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 2 ^ (6 * 2 ^ 10) + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (C.pi (j + D) h).linSize Xh := ⟨_, rfl⟩
  have hD0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  have hd0 : 0 ≤ d := hd ▸ (C.pi (j + D) h).linSize_nonneg Xh
  have hκc0 : 0 ≤ κc := by rw [hκc]; have := Real.log_nonneg one_le_two; positivity
  rw [← hκc] at hκ
  rw [← hD₀, ← hd]
  -- the domains
  have hX : ∀ X ∈ 𝓕, IsConn X ∧ C.contractIter j D h X = Xh := fun X hX => by
    have h1 := Finset.mem_filter.1 (h𝓕 hX)
    exact ⟨mem_domains.1 h1.1, h1.2⟩
  -- one term
  have hterm : ∀ X ∈ 𝓕, ϱ * Real.exp (-κ * (C.pi j hj).linSize X) ≤ ϱ * Real.exp (24 * κ) * Real.exp (-((23 / 20 * κ + 1) * d)) *
      Real.exp (-(κc * (C.pi j hj).linSize X)) := fun X hXF => by
    obtain ⟨hc, he⟩ := hX X hXF
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hϱ
    have h2 := C.two_mul_linSize_contractIter_le hL hD h hc
    rw [he, ← hd] at h2
    have h3 : 0 ≤ κ - κc := by linarith only [hκ, hκc0]
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 := mul_le_mul_of_nonneg_right hκ hd0
    linarith only [h4, h5, hκc0]
  -- the sum over the domains, by a cube of each
  have hsum : ∑ X ∈ 𝓕, Real.exp (-(κc * (C.pi j hj).linSize X)) ≤ (#Xh * C.L ^ (4 * D) : ℝ) * D₀ := by
    have hdvd := C.pi_side_dvd_pi_of_le (j := j) (i := j + D) (by omega) h
    have hcard : (#((C.pi j hj).pointsIn ((C.pi (j + D) h).unionSites Xh)) : ℝ) = #Xh * C.L ^ (4 * D) := by
      rw [CubeGrid.card_pointsIn_unionSites (c := C.pi j hj) (G := C.pi (j + D) h) hdvd, C.pi_side_div (by omega) hj h, Nat.add_sub_cancel_left, ← pow_mul, mul_comm D]
      push_cast
      rfl
    calc ∑ X ∈ 𝓕, Real.exp (-(κc * (C.pi j hj).linSize X))
        ≤ ∑ X ∈ 𝓕, ∑ c ∈ (C.pi j hj).pointsIn ((C.pi (j + D) h).unionSites Xh), if c ∈ X then Real.exp (-(κc * (C.pi j hj).linSize X)) else 0 :=
          sum_le_sum fun X hXF => by
            obtain ⟨c, hcX⟩ := (hX X hXF).1.nonempty
            have hc : c ∈ (C.pi j hj).pointsIn ((C.pi (j + D) h).unionSites Xh) := CubeGrid.mem_pointsIn.2 (by
              rw [← (hX X hXF).2]
              exact CubeSystem.unionSites_subset_contractIter h X (CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])))
            have h1 := single_le_sum (f := fun c => if c ∈ X then Real.exp (-(κc * (C.pi j hj).linSize X)) else 0)
              (fun c _ => by positivity) hc
            rwa [ite_eq_left hcX] at h1
      _ = ∑ c ∈ (C.pi j hj).pointsIn ((C.pi (j + D) h).unionSites Xh), ∑ X ∈ 𝓕 with c ∈ X, Real.exp (-(κc * (C.pi j hj).linSize X)) := by
          rw [sum_comm]
          exact sum_congr rfl fun c _ => (sum_filter _ _).symm
      _ ≤ ∑ _c ∈ (C.pi j hj).pointsIn ((C.pi (j + D) h).unionSites Xh), D₀ := sum_le_sum fun c _ => by
          rw [hD₀]
          exact CubeGrid.sum_exp_linSize_le (g := C.pi j hj) hκc.ge c _ fun X hXc =>
            have h1 := mem_filter.1 hXc
            ⟨h1.2, (hX X h1.1).1⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  have hcardX : (#Xh : ℝ) ≤ 2 ^ 9 * Real.exp d := hd ▸ CubeGrid.card_le_exp_linSize (g := C.pi (j + D) h) hXh
  calc ∑ X ∈ 𝓕, ϱ * Real.exp (-κ * (C.pi j hj).linSize X) ≤ ∑ X ∈ 𝓕, ϱ * Real.exp (24 * κ) * Real.exp (-((23 / 20 * κ + 1) * d)) * Real.exp (-(κc * (C.pi j hj).linSize X)) :=
        sum_le_sum hterm
    _ = ϱ * Real.exp (24 * κ) * Real.exp (-((23 / 20 * κ + 1) * d)) * ∑ X ∈ 𝓕, Real.exp (-(κc * (C.pi j hj).linSize X)) := (mul_sum _ _ _).symm
    _ ≤ ϱ * Real.exp (24 * κ) * Real.exp (-((23 / 20 * κ + 1) * d)) * (2 ^ 9 * Real.exp d * C.L ^ (4 * D) * D₀) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardX (by positivity)) hD0)) (by positivity)
    _ = 2 ^ 9 * D₀ * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ * (Real.exp (-((23 / 20 * κ + 1) * d)) * Real.exp d) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- **The bound `eq:collected-bound`** for the sum of the terms `𝐑(X, q|_X)` over any set of domains `X` with `X^{(D)} = X̂`, at a pair `q` on `X̂`
whose restrictions lie in the domains of these terms. -/
theorem RTermFamily.norm_sum_valueOn_le (hL : 28 ≤ C.L) {R : RTermFamily N (C.pi j hj)} {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))}
    {r : CubeGrid C.size} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) (hϱ : 0 ≤ ϱ) (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {D : ℕ}
    (hD : 1 ≤ D) (h : j + D ≤ C.k) {Xh : Finset (C.pi (j + D) h).Idx} (hXh : IsConn Xh) {𝓕 : Finset (Finset (C.pi j hj).Idx)}
    (h𝓕 : 𝓕 ⊆ CubeSystem.collectedFrom C j D h Xh) {q : PairOn N ((C.pi (j + D) h).unionSites Xh)}
    (hq : ∀ X ∈ 𝓕, ∀ hs : R.sites X ⊆ (C.pi (j + D) h).unionSites Xh, q.restrict hs ∈ R.domain X) :
    ‖∑ X ∈ 𝓕, R.valueOn X q‖ ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ *
      Real.exp (-(23 / 20 * κ * (C.pi (j + D) h).linSize Xh)) := by
  classical
  refine ((norm_sum_le _ _).trans (sum_le_sum fun X hXF => ?_)).trans (CubeSystem.sum_collectedFrom_le (hj := hj) hL hϱ hκ hD h hXh h𝓕)
  rw [RTermFamily.valueOn]
  split_ifs with hs
  · exact hR.norm_le X (Finset.mem_filter.1 (h𝓕 hXF)).1 _ (hq X hXF hs)
  · rw [norm_zero]; positivity

/-- **`eq:collected-bound`**: `|𝐄'(X̂, q, z)| ≤ 2⁹(2^{6·2^{10}} + 1)e^{24κ}L^{4D}ϱ_j e^{-(23/20)κd_m(X̂)}` at every pair `q` whose restrictions lie in the
domains of the terms. -/
theorem RTermFamily.norm_collectedFamily_le (hL : 28 ≤ C.L) {R : RTermFamily N (C.pi j hj)}
    {𝔘 : (X : Finset (C.pi j hj).Idx) → Set (PairOn N (R.sites X))} {r : CubeGrid C.size} {ϱ κ : ℝ} (hR : R.IsBounded G 𝔘 r ϱ κ) (hϱ : 0 ≤ ϱ)
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {D : ℕ} (hD : 1 ≤ D) (h : j + D ≤ C.k) {Xh : Finset (C.pi (j + D) h).Idx}
    (hXh : IsConn Xh) {q : PairOn N ((C.pi (j + D) h).unionSites Xh)} (hq : ∀ X ∈ CubeSystem.collectedFrom C j D h Xh,
      ∀ hs : R.sites X ⊆ (C.pi (j + D) h).unionSites Xh, q.restrict hs ∈ R.domain X) (z : (C.cells (j + D) h).Idx) :
    ‖R.collectedFamily D h Xh q z‖ ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * C.L ^ (4 * D) * ϱ *
      Real.exp (-(23 / 20 * κ * (C.pi (j + D) h).linSize Xh)) := by
  refine le_trans ?_ (R.norm_sum_valueOn_le hL hR hϱ hκ hD h hXh subset_rfl hq)
  show ‖_ * _‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (Nat.cast_inv_le_one _)

end CoreLean.WilsonLoop

end

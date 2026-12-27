module

public import CoreLean.P3B9
public import CoreLean.RetainedUnitCircCompare
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar
public import CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The averages of `e^{iX}U` at every bond, and the Core's averages of `e^{iX}` near `1`

Core `prop:relative-average-order`(vi) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
quotient `M^n(e^{ia_iA}𝐔)(c) M^n(𝐔)(c)⁻¹ - 1` by `C'_3 ‖a_jA‖_∞`, with constants which do not
depend on `n`, for `𝐔 = e^{ia_iA'}U` with a gauge field `U` and a second small form `A'`.  Upstream
proves the case `A' = 0` for its holomorphic averages (`Mpow` with the domain `True` and the series
`LogM`) at the level `i = 0`, in the form `M^n(e^{iX}U)(c) = e^{iY} M^n(U)(c)` with `‖Y‖ ≤ K_o t`,
under hypotheses on a region of the bond `c`
(`RetainedRegionalRegularAverages.levels_moved_deviation`); the pair `(A', A)` is upstream's
`RetainedAdmissiblePair.admissiblePair_order_levels`.  This file reads the case `A' = 0` at every
bond of every level of the sequence, and transfers it to the Core's averages (`Mpow` with the domain
`Average.InBall r` and the logarithm `Average.logU`, both branches of `eq:average`) at the
trivial background: when the links of every level lie near `1`, so do the loops of every bond
(they have at most `6L` links), the averages take the first branch of `eq:average`, and the two
averages agree.

## Main statements

* `MultiscaleAverages.exists_Mpow_LogM_moveC_eq_expU_mul`: Core `prop:relative-average-order`(vi)
  at `i = 0` for the holomorphic averages, at every bond of `T^{(j)}`, `j ≤ k`, for a gauge
  field with small plaquettes.
* `Config.norm_hol_lpathZ_sub_one_le_exp`, `Config.avgLoopsIn_of_norm_sub_one_le_exp`: if the
  links and their inverses lie within `e^a - 1` of `1`, the loops of every bond lie within
  `e^{6La} - 1` of `1`, hence in the ball of the averages.
* `MultiscaleAverages.Mpow_LogM_eq_inBall_of_norm_sub_one_le_exp`: if the links of the holomorphic
  averages of the levels `i < j` lie near `1`, the holomorphic `M^j` is the Core's.
* `MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le`: the Core's averages
  `M^j(e^{iX})` lie within `C L^j |X|_∞` of `1`, uniformly in `j`.

## Implementation notes

Upstream's theorem asks for a gauge group `G` with `G.mats` closed; at the trivial background any
will do, and `SU(N)` is used.  Its hypotheses on the region of the bond are implied by the global
ones taken here, and its bond `baseOf c0 j j` runs over all of `T^{(j)}` as `c0` does.

## References

* Core `prop:relative-average-order`(i), (vi), `def:average`, `lem:average-domain`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `e^X` and its inverse lie within `e^{‖X‖} - 1` of `1`. -/
theorem norm_expU_sub_one_le (X : Mat) :
    ‖((expU X : GLN) : Mat) - 1‖ ≤ Real.exp ‖X‖ - 1 ∧
      ‖(((expU X)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  refine ⟨?_, ?_⟩
  · simpa [expU_val] using BakerCampbellHausdorff.norm_exp_sub_one_le ℂ X
  · rw [expU_inv, expU_val]
    simpa using BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (-X)

/-- `‖e^{iB} - 1‖ ≤ 2‖B‖` for a complex matrix with `‖B‖ ≤ 1`. -/
theorem norm_expU_I_smul_sub_one_le_two_mul {B : Mat} (hB : ‖B‖ ≤ 1) :
    ‖((expU (Complex.I • B) : GLN) : Mat) - 1‖ ≤ 2 * ‖B‖ := by
  have h : ‖Complex.I • B‖ = ‖B‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  rw [expU_val, ← h]
  exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans
    (exp_sub_one_le_two_mul' (norm_nonneg _) (h ▸ hB))

namespace Config

open AverageHolo BlockPaths LatticePaths WilsonLoop

variable {L n : ℕ} [NeZero (L * n)] {U : Config N (L * n)} {a r : ℝ}

/-- **The loops of a configuration near `1`** (Core, `def:average`): if the values of `U` and
their inverses lie within `e^a - 1` of `1`, `a ≥ 0`, then every loop `ℓ_c(x, Γ, Γ')` of every bond
lies within `e^{6La} - 1` of `1`, for odd `L`: the loops have at most `6L` links
(`length_lpathZ_le`, `Config.norm_hol_sub_one_le_exp`).  No gauge group enters. -/
theorem norm_hol_lpathZ_sub_one_le_exp (hL : Odd L) (ha : 0 ≤ a)
    (hU : ∀ σ w, ‖((U σ w : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 ∧
      ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp a - 1)
    (y : Site n) (μ : Fin 4) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ‖((U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) :
      Mat) - 1‖ ≤ Real.exp (6 * L * a) - 1 := by
  refine (norm_hol_sub_one_le_exp (S := fun _ ↦ True) (fun σ w _ _ ↦ hU σ w)
    fun _ _ ↦ ⟨trivial, trivial⟩).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  refine mul_le_mul_of_nonneg_right ?_ ha
  exact_mod_cast length_lpathZ_le hL _ μ x Γ Γ'

/-- **A configuration near `1` lies in `⋂_c 𝒪_c`** (Core, `def:average`): if its values and
their inverses lie within `e^a - 1` of `1` and `e^{6La} - 1 ≤ r`, the loops of every bond lie in
the ball of radius `r`. -/
theorem avgLoopsIn_of_norm_sub_one_le_exp (hL : Odd L) (ha : 0 ≤ a)
    (hU : ∀ σ w, ‖((U σ w : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 ∧
      ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp a - 1)
    (hr : Real.exp (6 * L * a) - 1 ≤ r) : U.AvgLoopsIn r L := fun μ y x Γ Γ' ↦
  (norm_hol_lpathZ_sub_one_le_exp hL ha hU y μ x Γ Γ').trans hr

end Config

namespace MultiscaleAverages

open RetainedRegionalRegularAverages LevelsBridge AxialStraightLattice AverageHolo LatticeKappa

/-- Below the top level the lattices of a sequence with `m ≥ 1` and `h ≥ 1` hold the boxes of
upstream's regional averages: `4h + 4 ≤ nn l` for `l < k`. -/
theorem four_mul_add_four_le_nn {h m k l : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hl : l < k) :
    4 * h + 4 ≤ nn h m k l := by
  have h2 : (2 * h + 1) ^ 2 ≤ (2 * h + 1) ^ (m + (k - l)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 4 * h + 4 ≤ 2 * (2 * h + 1) ^ 2 := by nlinarith
  unfold nn
  omega

/-- **The holomorphic averages of `e^{iX}U` at every bond** (Core
`prop:relative-average-order`(vi) at the level `i = 0`, only for `A' = 0`, for upstream's
holomorphic averages): for a gauge group `G` with `G.mats` closed and `L = 2h + 1 ≥ 3` there are
numbers `c > 0` and `K_o ≥ 0`, depending on `G` and `h` only, such that for every lattice of the
sequence (`m ≥ 1`), every level `j ≤ k`, every `G`-field `U` whose plaquettes satisfy
`|U(∂p) - 1| ≤ α L^{-2j}`, `α ≤ c`, and every complex `1`-form `X` with `L^j |X(b)| ≤ t ≤ c`,
at every bond `(μ, y)` of `T^{(j)}`, `M^j(e^{iX}U)(μ, y) = e^{iA'} M^j(U)(μ, y)` with
`‖A'‖ ≤ K_o t`.

This is upstream's `RetainedRegionalRegularAverages.levels_moved_deviation` with its hypotheses on
the region of the bond replaced by global ones, at every bond: its bond `baseOf c0 j j` is the
site `c0` of `T^{(j)}`.  The Core asks the hypotheses on `B^n(c)` only; the local form is
upstream's theorem itself. -/
theorem exists_Mpow_LogM_moveC_eq_expU_mul [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ Ko ≥ (0 : ℝ), ∀ {m k : ℕ}, 1 ≤ m → ∀ j ≤ k,
      ∀ (U : Config N (nn h m k 0)) (X : Form1 N (nn h m k 0)) {α t : ℝ},
        IsGField G U → 0 ≤ α → α ≤ c → t ≤ c →
        (∀ ν κ x, hs (((plaq U ν κ x : GLN) : Mat) - 1) ≤
          α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ j) →
        (∀ ρ x, ((2 * h + 1 : ℕ) : ℝ) ^ j * ‖X ρ x‖ ≤ t) → ∀ μ y,
          ∃ A' : Mat, Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC U X) j μ y =
              expU (Complex.I • A') *
                Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j μ y ∧
            ‖A'‖ ≤ Ko * t := by
  obtain ⟨c, Ko, hc, hKo, hdev⟩ := levels_moved_deviation G hG h hh
  refine ⟨c, hc, Ko, hKo, fun {m k} hm j hj U X α t hU hα hαc htc hpl hX μ y ↦ ?_⟩
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ j := by positivity
  have ht : 0 ≤ t := (mul_nonneg hL.le (norm_nonneg _)).trans (hX μ 0)
  obtain ⟨A', hA', hA'n⟩ := hdev m k j μ hj
    (fun l hl ↦ four_mul_add_four_le_nn hh hm (hl.trans_le hj)) (fun σ ↦ ((y σ).val : ℤ)) U X α t
    hU hα ht hαc htc (fun ν κ x _ _ _ _ _ ↦ hpl ν κ _) fun ρ x _ _ _ ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ hL, mul_comm]
      exact hX ρ _
  have hy : baseOf h m k (fun σ ↦ ((y σ).val : ℤ)) j j = y := RetainedUnit.baseOf_top h m k j y
  exact ⟨A', hy ▸ hA', hA'n⟩

variable {h m k j : ℕ}

/-- **Near `1`, the holomorphic averages are the Core's**: if at every level `i < j` the values of
the holomorphic average `M^i(U)` (`Mpow` with the domain `True` and the series `LogM`) and their
inverses lie within `e^a - 1` of `1`, `a ≥ 0`, with `e^{6La} - 1 ≤ r`, `L = 2h + 1`, then the
loops of every bond of every level lie in the ball of radius `r` (the first branch of
`eq:average`), and the holomorphic `M^j(U)` is the Core's (`Mpow_LogM_of_avgLoopsIn'`). -/
theorem Mpow_LogM_eq_inBall_of_norm_sub_one_le_exp {U : Config N (nn h m k 0)} (hj : j ≤ k)
    {r a : ℝ} (ha : 0 ≤ a) (hr : Real.exp (6 * (2 * h + 1 : ℕ) * a) - 1 ≤ r)
    (hU : ∀ i < j, ∀ σ w,
      ‖((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U i σ w : GLN) : Mat) - 1‖ ≤
          Real.exp a - 1 ∧
        ‖(((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U i σ w)⁻¹ : GLN) : Mat) - 1‖ ≤
          Real.exp a - 1) :
    Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j =
      Mpow h m k (Average.InBall r) Average.logU U j :=
  Mpow_LogM_of_avgLoopsIn' U hj fun i hi ↦
    Config.avgLoopsIn_of_norm_sub_one_le_exp ⟨h, rfl⟩ ha
      (fun σ w ↦ by simpa only [Config.cast_apply] using hU i hi σ _) hr

/-- **The holomorphic averages of `e^{iX}` at the trivial background** (Core
`prop:relative-average-order`(vi) at the level `i = 0`, the gauge field `U = 1` and `A' = 0`, in
upstream's form): there are numbers `c > 0` and `K_o ≥ 0`, depending on `h` and `N` only, such
that for every lattice of the sequence (`m ≥ 1`), every level `j ≤ k` and every complex `1`-form
`X` of the fine lattice with `L^j |X(b)| ≤ t ≤ c` at every bond, the holomorphic average
`M^j(e^{iX})` is `e^{iA'}` with `‖A'‖ ≤ K_o t` at every bond of `T^{(j)}`
(`exists_Mpow_LogM_moveC_eq_expU_mul` in the gauge group `SU(N)`, `M^j(1) = 1`). -/
theorem exists_Mpow_LogM_moveC_one_eq_expU {h : ℕ} (hh : 1 ≤ h) :
    ∃ c > (0 : ℝ), ∃ Ko ≥ (0 : ℝ), ∀ {m k : ℕ}, 1 ≤ m → ∀ j ≤ k,
      ∀ (X : Form1 N (nn h m k 0)) {t : ℝ}, t ≤ c →
        (∀ ρ x, ((2 * h + 1 : ℕ) : ℝ) ^ j * ‖X ρ x‖ ≤ t) → ∀ μ y,
          ∃ A' : Mat, Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC 1 X) j μ y =
              expU (Complex.I • A') ∧ ‖A'‖ ≤ Ko * t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, one_pos, 0, le_rfl, fun {m k} _ j _ X t _ _ μ y ↦ ⟨0, ?_, by simp⟩⟩
    exact Units.ext (Subsingleton.elim _ _)
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, hc, Ko, hKo, hdev⟩ := exists_Mpow_LogM_moveC_eq_expU_mul
    (GaugeGroup.specialUnitary N) (GaugeGroup.specialUnitary N).isClosed_mats hh
  refine ⟨c, hc, Ko, hKo, fun {m k} hm j hj X t htc hX μ y ↦ ?_⟩
  obtain ⟨A', hA', hn⟩ := hdev hm j hj 1 X (α := 0) (t := t)
    (fun _ _ ↦ (GaugeGroup.specialUnitary N).carrier.one_mem) le_rfl hc.le htc
    (fun ν κ x ↦ by simp [WilsonLoop.plaq_one, CoreLean.SupportCont.hs_zero]) hX μ y
  rw [Mpow_one (by rw [Units.val_one, LogM_one]), Pi.one_apply, Pi.one_apply, mul_one] at hA'
  exact ⟨A', hA', hn⟩

/-- **The Core's averages of `e^{iX}` lie near `1`, uniformly in the level** (Core
`prop:relative-average-order`(vi) at the level `i = 0`, the gauge field `U = 1` and `A' = 0`,
at every bond of `T^{(j)}`): for `r > 0` and `L = 2h + 1 ≥ 3` there are numbers `δ > 0` and
`C ≥ 0`, depending on `h`, `r` and `N` only, such that for every lattice of the sequence
(`m ≥ 1`), every level `j ≤ k`, and every complex `1`-form `X` of the fine lattice with
`L^j |X(b)| ≤ t ≤ δ` at every bond, every value of the Core's average `M^j(e^{iX})`
(`Mpow` with `Average.InBall r` and `Average.logU`) lies within `C t` of `1`.

In the Core's normalisation `X = a₀A`, so that `L^j|X| = a_j|A|`: (vi) reads
`‖M^n(e^{ia_0A})(c) - 1‖ ≤ C'_3 ‖a_jA‖_∞` for `‖a_jA‖_∞ < c'_4`, and "the constants do not depend on
`n`".  Upstream's `RetainedRegionalRegularAverages.levels_moved_deviation` proves (vi) with `A' = 0`
for its holomorphic averages (`Mpow` with the domain `True` and the series `LogM`) at every bond of
every level, in the form `M^j(e^{iX}U) = e^{iY} M^j(U)` with `‖Y‖ ≤ K_o t`, for gauge fields `U`
with small plaquettes (`exists_Mpow_LogM_moveC_one_eq_expU` at `U = 1`).  At every level `i < j` the
links of `M^i(e^{iX})` are then within `e^{K_o t} - 1` of `1`, so that the loops of every bond
lie in the ball of radius `r` for small `t`, and the holomorphic averages are the Core's
(`Mpow_LogM_eq_inBall_of_norm_sub_one_le_exp`). -/
theorem exists_norm_Mpow_inBall_moveC_one_sub_one_le {r : ℝ} (hr : 0 < r) {h : ℕ}
    (hh : 1 ≤ h) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {m k : ℕ}, 1 ≤ m → ∀ j ≤ k,
      ∀ (X : Form1 N (nn h m k 0)) {t : ℝ}, t ≤ δ →
        (∀ μ x, ((2 * h + 1 : ℕ) : ℝ) ^ j * ‖X μ x‖ ≤ t) → ∀ μ y,
          ‖((Mpow h m k (Average.InBall r) Average.logU (AverageHolo.moveC 1 X) j μ y : GLN) :
            Mat) - 1‖ ≤ C * t := by
  obtain ⟨c, hc, Ko, hKo, hdev⟩ := exists_Mpow_LogM_moveC_one_eq_expU (N := N) hh
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  let δ := min c (min 1 (r / 4) / (6 * L * (Ko + 1)))
  refine ⟨δ, lt_min hc (by positivity), 2 * Ko, by positivity,
    fun {m k} hm j hj X t htδ hX μ y ↦ ?_⟩
  have ht : 0 ≤ t := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hX μ 0)
  have hKt₀ : 0 ≤ Ko * t := mul_nonneg hKo ht
  -- `6 L K_o t ≤ min 1 (r/4)`
  have hKt : 6 * L * (Ko * t) ≤ min 1 (r / 4) := by
    have h1 : t ≤ min 1 (r / 4) / (6 * L * (Ko + 1)) := htδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the holomorphic averages of every level `i ≤ j` are `e^{iA'}`, `‖e^{±iA'} - 1‖ ≤ e^{K_o t} - 1`
  have hlev : ∀ i ≤ j, ∀ σ w,
      ‖((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC 1 X) i σ w : GLN) : Mat) -
          1‖ ≤ Real.exp (Ko * t) - 1 ∧
        ‖(((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (moveC 1 X) i σ w)⁻¹ : GLN) :
          Mat) - 1‖ ≤ Real.exp (Ko * t) - 1 := by
    intro i hi σ w
    obtain ⟨A', hA', hn⟩ := hdev hm i (hi.trans hj) X (htδ.trans (min_le_left _ _))
      (fun ρ x ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hi) (norm_nonneg _)).trans
        (hX ρ x)) σ w
    have he := sub_le_sub_right (Real.exp_le_exp.2 hn) 1
    obtain ⟨h1, h2⟩ := norm_expU_sub_one_le (Complex.I • A')
    rw [norm_smul, Complex.norm_I, one_mul] at h1 h2
    rw [hA']
    exact ⟨h1.trans he, h2.trans he⟩
  have heq := Mpow_LogM_eq_inBall_of_norm_sub_one_le_exp (U := moveC 1 X) hj hKt₀ (r := r)
    ((exp_sub_one_le_two_mul' (by positivity) (hKt.trans (min_le_left _ _))).trans
      (by linarith [min_le_right (1 : ℝ) (r / 4)])) fun i hi ↦ hlev i hi.le
  rw [← heq]
  refine (hlev j le_rfl μ y).1.trans ((exp_sub_one_le_two_mul' hKt₀ ?_).trans_eq (by ring))
  nlinarith [min_le_left (1 : ℝ) (r / 4)]

end MultiscaleAverages

end CoreLean

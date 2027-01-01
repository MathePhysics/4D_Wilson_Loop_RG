module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.GaugeFieldValues
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder

/-!
# The first remainder at the trivial configuration, locally

Supplement `lem:moved-average`(iii) at `U = 1`, read on a set of sites: if a form `𝐀` on the
lattice `T^{(-1)}` of run B is of the size `ϱ` at the scale `j + 1` on a set `X` which contains
the sites within the `ℓ^∞`-distance `3L` of the fine site `Ly` of a site `y` of `T^{(0)}`, then the
first remainder `r₁(𝐀)` of `eq:moved-average-field` and its first differences at `y` are
`O((a₀/a_j) ϱ²)` in the units of `a_j`, and its values at `y` lie in `𝔤^c` when those of `𝐀` do.
Only the two boxes of the bond and of its translate enter, so nothing is assumed of `𝐀` off `X`.
This is the local calculation behind Supplement `S-lem:two-lattice-current`(i).

## Main statements

* `MultiscaleAverages.dinf_le_of_mem_boxR_union_cPlus_ite`: the two boxes which the remainder of
  an average reads lie within `3h + 1` of the base, or `5h + 2` when the translate is along the
  bond.
* `MultiscaleAverages.dinf_up_le`: the lift of sites multiplies their distance by at most `L`.
* `HolderBoundOn.of_norm_le`: a supremum bound gives a Hölder bound at every exponent `β ≥ 0`.
* `RelativeAverage.Crem_one_mem_lieC`: the remainder `C(1; B)` of `eq:linear-part` lies in `𝔤^c`.
* `exists_firstRemainder_one_le`: the local estimate and the membership of `r₁(𝐀)` at a site.

## Implementation notes

The estimate is `MultiscaleAverages.exists_norm_grad_firstRemainder_le` at `U = 1`, `ω = 0`,
`a = a_{-1}` and `t = a_j`: the averaged transport is `1` (`firstAverage_one`), and the two boxes
of the bond lie in `X`.  For the membership, `C(1; B) = (1/i) log 𝓜_1(B) - L Q(1)B`; the first
term lies in `𝔤^c` by Core `prop:relative-average` on the box of the bond (`ZeroBackgroundAt`),
the second because `Q(1)` is the derivative of the first along rays (`LocalLevels.Qlin_mem_at`).

## References

* Supplement `lem:moved-average`(iii), `eq:moved-average-field`, `S-lem:two-lattice-current`(i).
* Core `prop:relative-average`, `eq:linear-part`, `eq:holder`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Boxes of sites and their distances -/

/-- A box of sites grows with its bounds. -/
theorem LatticePaths.boxR_mono {n : ℕ} {y : Site n} {lo hi lo' hi' : Fin 4 → ℤ} (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : boxR y lo hi ⊆ boxR y lo' hi' := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, fun σ ↦ ⟨(hlo σ).trans (hv σ).1, (hv σ).2.trans (hhi σ)⟩, rfl⟩

/-- A site of a box whose bounds lie in `[-d, d]` is within the `ℓ^∞`-distance `d` of its corner. -/
theorem LatticePaths.dinf_le_of_mem_boxR_of_bounds {n : ℕ} [NeZero n] {y z : Site n}
    {lo hi : Fin 4 → ℤ} {d : ℕ} (hz : z ∈ boxR y lo hi) (hd : ∀ σ, -(d : ℤ) ≤ lo σ ∧ hi σ ≤ d) :
    Blocks.dinf z y ≤ d := by
  obtain ⟨v, hv, rfl⟩ := hz
  refine Finset.sup_le fun σ _ ↦ ?_
  have e : ofs y v σ - y σ = ((v σ : ℤ) : ZMod n) := by simp [ofs]
  rw [e]
  refine (Blocks.cd_intCast_le _).trans ?_
  have := hv σ
  have := hd σ
  omega

namespace MultiscaleAverages

open LatticePaths RegularAverages

/-- **The two boxes of a bond and of its translate** (Supplement, `lem:moved-average`(iii)): the
box `Δ` of the bond `(y₀, μ)` and that of `(y₀ + L e_ν, μ)` lie within `3h + 1` of `y₀`, and
within `5h + 2` when `ν = μ`. -/
theorem dinf_le_of_mem_boxR_union_cPlus_ite {n h : ℕ} [NeZero n] {μ ν : Fin 4} {y₀ z : Site n}
    (hz : z ∈ Set.union (boxR y₀ (loD h) (hiD h μ μ))
      (boxR (RelativeAverage.cPlus y₀ ν h) (loD h) (hiD h μ μ))) :
    Blocks.dinf z y₀ ≤ 3 * h + 1 + if μ = ν then 2 * h + 1 else 0 := by
  rcases hz with hz | ⟨v, hv, rfl⟩
  · refine LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun σ ↦ ?_
    simp only [loD, hiD]
    split_ifs <;> omega
  · rw [RelativeAverage.cPlus, ofs_ofs]
    refine LatticePaths.dinf_le_of_mem_boxR_of_bounds ⟨_, fun σ ↦ ⟨le_rfl, le_rfl⟩, rfl⟩
      fun σ ↦ ?_
    have := hv σ
    simp only [loD, hiD, or_self, Pi.add_apply] at this ⊢
    by_cases hσ : σ = ν
    · subst hσ
      rw [Pi.single_eq_same]
      push_cast
      split_ifs at this ⊢ <;> omega
    · rw [Pi.single_eq_of_ne hσ, zero_add]
      split_ifs at this ⊢ <;> omega

/-- The two boxes of the bond `(y₀, μ)` and of its translate by `L e_ν`, `ν ≠ μ`, which the
remainder of the average reads (Supplement, `lem:moved-average`(iii)), lie within `3h + 1` of
`y₀`. -/
theorem dinf_le_of_mem_boxR_union_cPlus {h : ℕ} {μ ν : Fin 4} {n : ℕ} [NeZero n]
    {y₀ z : Site n} (hμν : μ ≠ ν) (hz : z ∈ Set.union (boxR y₀ (loD h) (hiD h μ μ))
      (boxR (RelativeAverage.cPlus y₀ ν h) (loD h) (hiD h μ μ))) :
    Blocks.dinf z y₀ ≤ 3 * h + 1 := by
  simpa [hμν] using dinf_le_of_mem_boxR_union_cPlus_ite hz

/-- The two boxes of a bond and of its translate lie in the `ℓ^∞`-ball of radius `3L` about the
base. -/
theorem mem_siteBox_of_mem_boxR_union_cPlus {n h : ℕ} [NeZero n] {μ ν : Fin 4} {y₀ z : Site n}
    (hz : z ∈ Set.union (boxR y₀ (loD h) (hiD h μ μ))
      (boxR (RelativeAverage.cPlus y₀ ν h) (loD h) (hiD h μ μ))) :
    z ∈ WilsonLoop.siteBox y₀ (3 * (2 * h + 1)) := by
  rw [WilsonLoop.mem_siteBox]
  refine (dinf_le_of_mem_boxR_union_cPlus_ite hz).trans ?_
  split_ifs <;> omega

/-- **The lift of sites multiplies their distance by at most `L`**: the sites `Ly`, `Ly'` of
`T^{(j)}` are within `L |y - y'|_∞`. -/
theorem dinf_up_le {h m k j : ℕ} (hj : j < k) (y y' : Site (nn h m k (j + 1))) :
    Blocks.dinf (up h m k j y) (up h m k j y') ≤ (2 * h + 1) * Blocks.dinf y y' := by
  have e := displacement_up_add hj y y' 0
  simp only [add_zero] at e
  refine Finset.sup_le fun ν _ ↦ ?_
  rw [← WilsonLoop.natAbs_displacement, e, Int.natAbs_mul, WilsonLoop.natAbs_displacement]
  exact Nat.mul_le_mul (by omega) (Blocks.cd_le_dinf y y' ν)

/-- **The average of the trivial configuration is trivial**, for a logarithm with `log 1 = 0`. -/
theorem firstAverage_one {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} (hlog : log 1 = 0) :
    firstAverage (h := h) (m := m) (k := k) inN log 1 = 1 := by
  rw [firstAverage, Mcfg_one hlog, Config.cast_one]

end MultiscaleAverages

/-- The plaquettes of the trivial configuration are `1`. -/
theorem BlockHolonomies.plaqBoundHS_one {n : ℕ} [NeZero n] {R : Set (Site n)} {α : ℝ}
    (hα : 0 ≤ α) : BlockHolonomies.PlaqBoundHS (1 : Config N n) R α := fun μ ν x _ ↦ by
  rw [show (1 : Config N n) = RelativeAverage.oneC from rfl, LevelsBridge.plaq_oneC,
    Units.val_one, sub_self, SupportCont.hs_zero]
  exact hα

/-! ### The remainder of the relative average at the trivial configuration lies in `𝔤^c` -/

namespace RelativeAverage

open LatticePaths RegularAverages MultiscaleAverages

variable {G : GaugeGroup N}

/-- **The remainder lies in `𝔤^c`** (Core `eq:linear-part`): if `(1/i) log 𝓜_U(B)` does and
`Q(U)` is the derivative along rays in `𝔤^c` (`LocalLevels.RayAt`), then so does
`C(U; B) = (1/i) log 𝓜_U(B) - L Q(U)B`. -/
theorem Crem_mem_lieC (hG : G.LieInput) {n h : ℕ} [NeZero n] {U : Config N n} {B : Form1 N n}
    {y : Site n} {μ : Fin 4} (hrel : relLog U B y μ h ∈ G.lieC)
    (hray : LocalLevels.RayAt G U y μ h) (hB : ∀ ρ z, B ρ z ∈ G.lieC) :
    Crem U B y μ h ∈ G.lieC := by
  rw [Crem, ← GaugeGroup.mem_lieCSubmodule hG]
  refine (G.lieCSubmodule hG).sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 hrel) ?_
  exact Submodule.smul_mem _ _
    ((GaugeGroup.mem_lieCSubmodule hG).2 (LocalLevels.Qlin_mem_at hG hray hB))

/-- **`Q(1)` is the derivative along rays in `𝔤^c`** (Core `prop:relative-average` at the trivial
configuration, whose plaquettes are `1`). -/
theorem rayAt_one (G : GaugeGroup N) (hGc : IsClosed G.mats) {n h : ℕ} [NeZero n]
    (hn : 4 * h + 4 ≤ n) (y : Site n) (μ : Fin 4) : LocalLevels.RayAt G (1 : Config N n) y μ h := by
  obtain ⟨c, hc, H⟩ := rayAt_of_regular G hGc h μ
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  refine H 1 LatticeKappa.IsGField.one hn y 0 0 le_rfl le_rfl hc.le hc.le
    (BlockHolonomies.plaqBoundHS_one le_rfl) 0 (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    (fun _ _ _ ↦ by simp) 1 fun ν z _ _ ↦ ?_
  rw [moveC_zero]

/-- **The remainder at the trivial configuration lies in `𝔤^c`** (Core `prop:relative-average`,
`eq:linear-part`) for a form `B` with values in `𝔤^c` whose restriction to the box of the bond is
smaller than `movedAverageRadius`. -/
theorem Crem_one_mem_lieC [NeZero N] (hGc : IsClosed G.mats) {n h : ℕ} [NeZero n]
    (hn : 4 * h + 4 ≤ n) (y : Site n) (μ : Fin 4) [DecidablePred (InBoxB y h μ)]
    {B : Form1 N n} (hB : ∀ ρ z, B ρ z ∈ G.lieC)
    (hsmall : ‖restrictF B (InBoxB y h μ)‖ < movedAverageRadius G hGc h) :
    Crem 1 B y μ h ∈ G.lieC := by
  obtain ⟨C₂, C₃, -, -, H⟩ := exists_zeroBackgroundAt G hGc h
  have hz := H 1 (LatticeKappa.IsGField.one (G := G)).gauge hn y μ (BlockHolonomies.plaqBoundHS_one
    (movedAverageRadius_pos G hGc h).le) B hsmall
  exact Crem_mem_lieC (GaugeGroup.lieInput_of_isClosed hGc)
    (hz.complex LatticeKappa.IsGField.one hB) (rayAt_one G hGc hn y μ) hB

end RelativeAverage

namespace WilsonLoop

open MultiscaleAverages LatticePaths RegularAverages RelativeAverage Transports

/-! ### A supremum bound is a Hölder bound -/

/-- **A supremum bound is a Hölder bound** (Core `eq:holder`): if the components of `f` are at most
`b` on `X` and on `T`, then the Hölder quotient of `f` over the pairs at most `s` apart is at most
`2 b s^β` for every `β ≥ 0`, since the distance of distinct sites is at least `1`. -/
theorem HolderBoundOn.of_norm_le {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    {X T : Finset (Site n)} {s : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n}
    {b β : ℝ} (hβ : 0 ≤ β) (hX : ∀ i, ∀ x ∈ X, ‖f i x‖ ≤ b)
    (hT : ∀ i, ∀ x ∈ T, ‖f i x‖ ≤ b) :
    HolderBoundOn U X T s cell f (2 * b * (s : ℝ) ^ β) β := by
  intro i x x' γ hx hx' _ h0 hs _
  have hd : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast h0
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast h0.trans_le hs
  have hb : 0 ≤ b := (norm_nonneg _).trans (hT i x hx)
  have hw : 1 ≤ (s : ℝ) ^ β * ((Blocks.d1 x x' : ℝ) / s) ^ β := by
    rw [← Real.mul_rpow hs₀.le (by positivity), mul_div_cancel₀ _ hs₀.ne']
    exact Real.one_le_rpow hd hβ
  calc ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ ‖f i x'‖ + ‖f i x‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [SupportCont.opNorm_Ad_unitary (hol_isU hU _)]
    _ ≤ 2 * b := by linarith [hX i x' hx', hT i x hx]
    _ ≤ 2 * b * ((s : ℝ) ^ β * ((Blocks.d1 x x' : ℝ) / s) ^ β) :=
        le_mul_of_one_le_right (by positivity) hw
    _ = 2 * b * (s : ℝ) ^ β * ((Blocks.d1 x x' : ℝ) / s) ^ β := by ring

/-- **`(a₀/a_j) (L^j)^β = (a₀/a_j)^{1-β}`**: the factor of `HolderBoundOn.of_norm_le` at the
distance unit `L^j` of the scale `j`. -/
theorem Scales.spacing_zero_div_mul_rpow (S : Scales) (j : ℕ) (β : ℝ) :
    S.spacing 0 / S.spacing j * ((S.L ^ j : ℕ) : ℝ) ^ β =
      (S.spacing 0 / S.spacing j) ^ (1 - β) := by
  have hq : 0 < S.spacing 0 / S.spacing j := div_pos (S.spacing_pos 0) (S.spacing_pos j)
  rw [Real.rpow_sub hq, Real.rpow_one, div_eq_mul_inv (S.spacing 0 / S.spacing j),
    ← Real.inv_rpow hq.le, S.spacing_zero_div_spacing, inv_inv, Nat.cast_pow]

/-! ### The grids of the two runs -/

/-- **The grids of the two runs** (`lem:change-of-base`): run B has one more step on the same
torus. -/
theorem ChangeOfBase.isShift_grid (h m k : ℕ) [NeZero h] [NeZero m] :
    (ChangeOfBase.grid h m k).IsShift (ChangeOfBase.grid h m (k + 1)) :=
  ⟨rfl, rfl, rfl⟩

/-- `a₀ = L a_{-1}`: the spacing of `T^{(0)}` is `L` times that of `T^{(-1)}`. -/
theorem ChangeOfBase.spacing_zero_grid (h m k : ℕ) [NeZero h] [NeZero m] :
    (ChangeOfBase.grid h m k).spacing 0 =
      ((2 * h + 1 : ℕ) : ℝ) * (ChangeOfBase.grid h m (k + 1)).spacing 0 := by
  rw [← (ChangeOfBase.isShift_grid h m k).spacing_succ 0, Scales.spacing_succ]
  rfl

/-- A field of a size `ϱ` on a set with a bond has `ϱ ≥ 0`, for any configuration
(`IsFieldOfSize.nonneg` is the case `U = 1`). -/
theorem IsFieldOfSize.nonneg_of_mem_bondsIn {S : Scales} {U : Config N S.size}
    {X : Finset (Site S.size)} {j : ℕ} {ρ : ℝ} {A : Form1 N S.size}
    (hA : IsFieldOfSize S U X j ρ A) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) : 0 ≤ ρ :=
  (mul_nonneg (S.spacing_pos j).le (norm_nonneg _)).trans (hA.A_le b hb)

/-! ### The first remainder at a site -/

section

variable [NeZero N] {G : GaugeGroup N} {h m k : ℕ} [NeZero h] [NeZero m]

omit [NeZero N] in
/-- The ball of radius `3L` about `Ly` holds a bond, so a size on it is nonnegative. -/
private theorem nonneg_of_siteBox_subset {j : ℕ} {ϱ : ℝ} {X : Finset (Site (nn h m (k + 1) 0))}
    {A : Form1 N (nn h m (k + 1) 0)}
    (hsize : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 X (j + 1) ϱ A)
    {y : Site (nn h m (k + 1) 1)} (hy : siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)) ⊆ X) :
    0 ≤ ϱ := by
  refine hsize.nonneg_of_mem_bondsIn (b := ((0 : Fin 4), up h m (k + 1) 0 y))
    (mem_bondsIn.2 ⟨hy ?_, hy ?_⟩)
  · simp
  · exact mem_siteBox.2 ((dinf_add_unit (n := nn h m (k + 1) 0) _ 0).trans (by omega))

/-- **The membership of `r₁(𝐀)` in `𝔤^c`** at a site `y` of `T^{(0)}` (Supplement
`S-lem:two-lattice-current`(i), from Core `prop:relative-average` at `U = 1`): if `𝐀` has values
in `𝔤^c` and is of a size `ϱ` below `movedAverageRadius` on a set containing the ball of radius
`3L` about `Ly`, then `r₁(𝐀)` at `y` lies in `𝔤^c`. -/
theorem firstRemainder_one_mem_lieC (hGc : IsClosed G.mats) {j : ℕ} {ϱ : ℝ}
    (hϱ : ϱ < movedAverageRadius G hGc h) {X : Finset (Site (nn h m (k + 1) 0))}
    {A : Form1 N (nn h m (k + 1) 0)} (hA : ∀ κ z, A κ z ∈ G.lieC)
    (hsize : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 X (j + 1) ϱ A)
    {y : Site (nn h m (k + 1) 1)} (hy : siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)) ⊆ X)
    (μ : Fin 4) :
    firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A μ
      (y.cast (nn_succ_succ h m k 0)) ∈ G.lieC := by
  classical
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  have hϱ₀ := nonneg_of_siteBox_subset hsize hy
  set a := (ChangeOfBase.grid h m (k + 1)).spacing 0
  set t := (ChangeOfBase.grid h m (k + 1)).spacing (j + 1)
  have ha := (ChangeOfBase.grid h m (k + 1)).spacing_pos 0
  have hat : a ≤ t := (ChangeOfBase.grid h m (k + 1)).spacing_monotone (Nat.zero_le _)
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 :=
    four_mul_add_four_le_nn NeZero.one_le NeZero.one_le (Nat.succ_pos k)
  have hmem {z} (hz : InBoxB (up h m (k + 1) 0 y) h μ z) : z ∈ X :=
    hy (mem_siteBox_of_mem_boxR_union_cPlus (ν := μ) (Or.inl (mem_of_inBox
      (regB_subset_boxR _ _) (regB_cPlus_subset_boxR _ _) hz)))
  have hbox : ‖restrictF ((a : ℂ) • A) (InBoxB (up h m (k + 1) 0 y) h μ)‖ ≤ ϱ := by
    refine norm_restrictF_box_le hϱ₀ fun ρ z hz ↦ ?_
    have hA := hsize.A_le (ρ, z) (mem_bondsIn.2 ⟨hmem hz.1, hmem hz.2⟩)
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_right hat (norm_nonneg _)).trans hA
  rw [firstRemainder_apply, ← GaugeGroup.mem_lieCSubmodule hG]
  refine Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 ?_)
  refine Crem_one_mem_lieC hGc hn _ μ (fun ρ z ↦ ?_) (hbox.trans_lt hϱ)
  rw [Pi.smul_apply, Pi.smul_apply, ← GaugeGroup.mem_lieCSubmodule hG]
  exact Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 (hA ρ z))

end

/-- **The first remainder at the trivial configuration, at one site** (Supplement
`S-lem:two-lattice-current`(i), from `lem:moved-average`(iii) at `U = 1`): there are `c > 0` and
`C ≥ 0` such that, if `𝐀` is of a size `ϱ ≤ c` at the scale `j + 1` of the fine grid on a set `X`
containing the ball of radius `3L` about `Ly`, then at `y`
`a_j ‖r₁(𝐀)_μ‖ ≤ C (a₀/a_j) ϱ²` and `a_j² ‖D_ν r₁(𝐀)_μ‖ ≤ C (a₀/a_j) ϱ²`, with the differences
at the spacing `a₀`, and `r₁(𝐀)_μ ∈ 𝔤^c` if `𝐀` has values in `𝔤^c`.  Nothing is assumed of
`𝐀` off `X`. -/
theorem exists_firstRemainder_one_le [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) [NeZero h] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ} [NeZero m] (j : ℕ) (ϱ : ℝ), ϱ ≤ c →
      ∀ (X : Finset (Site (nn h m (k + 1) 0))) (A : Form1 N (nn h m (k + 1) 0)),
      (∀ κ z, A κ z ∈ G.lieC) →
      IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 X (j + 1) ϱ A →
      ∀ y : Site (nn h m (k + 1) 1), siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)) ⊆ X →
      ∀ μ ν : Fin 4,
        (ChangeOfBase.grid h m k).spacing j *
            ‖firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A μ
              (y.cast (nn_succ_succ h m k 0))‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
            ϱ ^ 2 ∧
        (ChangeOfBase.grid h m k).spacing j ^ 2 *
            ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 ν
              (firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A μ)
              (y.cast (nn_succ_succ h m k 0))‖ ≤
          C * ((ChangeOfBase.grid h m k).spacing 0 / (ChangeOfBase.grid h m k).spacing j) *
            ϱ ^ 2 ∧
        firstRemainder 1 ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) A μ
          (y.cast (nn_succ_succ h m k 0)) ∈ G.lieC := by
  obtain ⟨c₀, C, hc₀, hC, H⟩ := exists_norm_grad_firstRemainder_le G hGc h NeZero.one_le
  have hr := movedAverageRadius_pos G hGc h
  refine ⟨min c₀ (movedAverageRadius G hGc h / 2), C, lt_min hc₀ (by positivity), hC, ?_⟩
  intro m k _ j ϱ hϱc X A hA hsize y hy μ ν
  have hϱ₀ := nonneg_of_siteBox_subset hsize hy
  set Sf := ChangeOfBase.grid h m (k + 1)
  set Sc := ChangeOfBase.grid h m k
  have ht : Sf.spacing (j + 1) = Sc.spacing j := (ChangeOfBase.isShift_grid h m k).spacing_succ j
  have hLa : Sc.spacing 0 = ((2 * h + 1 : ℕ) : ℝ) * Sf.spacing 0 :=
    ChangeOfBase.spacing_zero_grid h m k
  have ha := Sf.spacing_pos 0
  have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hat : ((2 * h + 1 : ℕ) : ℝ) * Sf.spacing 0 ≤ Sc.spacing j :=
    hLa ▸ Sc.spacing_monotone (Nat.zero_le j)
  have hq : 0 < ((2 * h + 1 : ℕ) : ℝ) * Sf.spacing 0 / Sc.spacing j :=
    div_pos (mul_pos (by positivity) ha) (Sc.spacing_pos j)
  have hsmall : Sf.spacing 0 / Sc.spacing j * ϱ ≤ c₀ := by
    refine (mul_le_of_le_one_left hϱ₀ ((div_le_one (Sc.spacing_pos j)).2 ?_)).trans
      (hϱc.trans (min_le_left _ _))
    exact (le_mul_of_one_le_left ha.le hL).trans hat
  -- The two boxes of the bond `(Ly, μ)` and of its translate by `L e_ν` lie in `X`.
  have hmem := fun {z} hz ↦ hy (mem_siteBox_of_mem_boxR_union_cPlus
    (y₀ := up h m (k + 1) 0 y) (z := z) (μ := μ) (ν := ν) hz)
  obtain ⟨-, h₁, h₂⟩ := H (by have := NeZero.pos m; omega) 1 LatticeKappa.IsGField.one
    (Sf.spacing 0) (Sc.spacing j) ϱ 0 ha hat hϱ₀ hsmall (mul_nonneg hc₀.le hq.le) A μ ν y
    (BlockHolonomies.plaqBoundHS_one le_rfl)
    (fun i z hz hz' ↦ ht ▸ hsize.A_le (i, z) (mem_bondsIn.2 ⟨hmem hz, hmem hz'⟩))
    (fun i z hz ↦ ht ▸ hsize.grad_le z ν i (plaqCorners_subset_iff.2 ⟨hmem hz.1, hmem hz.2.2.1,
      hmem hz.2.1, add_right_comm z (unit _ i) (unit _ ν) ▸ hmem hz.2.2.2⟩))
  -- The factor `L⁻²` of `lem:moved-average`(iii) is at most `1`.
  have hfac : C * ((2 * h + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
      (((2 * h + 1 : ℕ) : ℝ) * Sf.spacing 0 / Sc.spacing j) * ϱ ^ 2 ≤
      C * (Sc.spacing 0 / Sc.spacing j) * ϱ ^ 2 := by
    rw [hLa]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq.le) (sq_nonneg ϱ)
    exact mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL))
  refine ⟨h₁.trans hfac, ?_, firstRemainder_one_mem_lieC hGc
    ((hϱc.trans (min_le_right _ _)).trans_lt (half_lt_self hr)) hA hsize hy μ⟩
  rw [firstAverage_one (by simp [LogM_one])] at h₂
  refine (le_of_eq ?_).trans (h₂.trans hfac)
  rw [hLa, Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

end WilsonLoop

end CoreLean

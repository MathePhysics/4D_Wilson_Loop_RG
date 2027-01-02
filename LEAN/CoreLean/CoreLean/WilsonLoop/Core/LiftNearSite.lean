module

public import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.LAGridExtend
import CoreLean.WilsonLoop.Core.DivergenceRelations
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.Core.TwoLatticeCurrentLift
import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
import CoreLean.WilsonLoop.Lattice.StairTransport

/-!
# The transposed lift and the averages near one coarse site

For one step between two lattices, the transposed lift `𝓛ᵀ`, the linear average `Q(U)` of `1`-forms
and the block average `Q'(U)` of `0`-forms at a coarse site `y` are compared with the values near
the centre `Ly` of the block, in an axial gauge of the ball of radius `6L` about `Ly`.

## Main statements

* `MultiscaleAverages.exists_norm_Ad_QpStep_sub_one_le`,
  `MultiscaleAverages.exists_norm_Ad_straightLiftT_sub_unitTranspose_le`: in a gauge in which the
  links near `Ly` are within `ε` of `1`, the two maps are given by their weights at the trivial
  field up to `C ε` times the supremum.
* `MultiscaleAverages.exists_norm_averages_sub_centre_le`: all three maps are near the value at `Ly`
  if the form oscillates little.
* `MultiscaleAverages.exists_norm_Q2step_lie_sub_le`: the average of a commutator against the
  commutator of the averages.

## Implementation notes

* The plaquettes are bounded by `ω` within `6L` fine steps of `Ly`, and the ball embeds in the
  torus (`2 · 6L + 1 < n`).  The gauge is that of `exists_gauge_siteBox_of_plaqBoundHS`.
* The transports of the average of `2`-forms run along axial paths, so that the covariant
  differences are summed along the path (`BlockHolonomies.norm_Ad_hol_stair_sub_le`) and no gauge is
  needed for them.

## References

Supplement `lem:two-run-one-cube`(i), `eq:split-mismatch`, `lem:two-run-vertex`,
`eq:two-form-average`, `lem:form-lift`(iv).
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa Blocks BlockHolonomies RegularAverages RelativeAverage BlockPaths
  WilsonLoop SequenceOperators ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

/-! ### The maps in a gauge near one site -/

/-- A configuration whose links on the bonds of `X` are within `ε` of `1`, continued by `1`, is
within `ε` of `1` on every bond. -/
private theorem norm_restrictOn_sub_one_le {n : ℕ} [NeZero n] {X : Finset (Site n)} {V : Config N n}
    {ε : ℝ} (hε : 0 ≤ ε) (hV : ∀ b ∈ bondsIn X, ‖(V b.1 b.2 : Mat) - 1‖ ≤ ε) (ρ : Fin 4)
    (z : Site n) :
    ‖(Config.restrictOn X V ρ z : Mat) - 1‖ ≤ ε := by
  rw [Config.restrictOn]
  split_ifs with hz
  · exact hV (ρ, z) hz
  · rwa [Units.val_one, sub_self, norm_zero]

/-- The mean over the blocks is the transpose of the lift which repeats values on each block
(Supplement `lem:two-lattice-products`). -/
theorem unitTranspose_blockIndex {h m k j : ℕ} (hj : j < k) (μ : Fin 4)
    (f : Form0 N (nn h m k j)) (y : Site (nn h m k (j + 1))) :
    unitTranspose (fun _ b y ↦ if blockIndex hj b = y then 1 else 0) μ f y =
      QpStep h m k j 1 f y := by
  rw [QpStep_one_apply, unitTranspose_apply, ← Complex.coe_smul]
  push_cast
  congr 1
  let e := Equiv.ofBijective _ (RetainedUnit.blockDec_bijective h m k j hj)
  have he (q : Site (nn h m k (j + 1)) × Pts h) : e q = ofs (up h m k j q.1) (offP h q.2) := rfl
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_eq_single_of_mem y (mem_univ y)]
  · simp [he]
  · intro z _ hz
    simp [he, hz]

/-- **The block average in a gauge near one site** (Supplement `lem:two-run-vertex`, "Comparison by
duality"): if the links within `5L` of `Ly` are within `ε` of `1` in the gauge `u`, then
`Ad_{u(Ly)} Q'(U)l` is the mean of `Ad_u l` over the block up to `C ε sup |l|`. -/
theorem exists_norm_Ad_QpStep_sub_one_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ d > 0, ∃ C, 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {u : Site (nn h m k j) → GLN} {y : Site (nn h m k (j + 1))}
        {ε M : ℝ}, 0 ≤ ε → ε ≤ d → IsGField G U → (∀ z, u z ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) →
      ∀ {l : Form0 N (nn h m k j)}, (∀ z ∈ siteBox (up h m k j y) (5 * (2 * h + 1)), ‖l z‖ ≤ M) →
      ‖Ad (u (up h m k j y)) (QpStep h m k j U l y) - QpStep h m k j 1 (AdF0 u l) y‖ ≤
        C * ε * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_blockAvg_sub_blockAvg_one_le N h
  obtain ⟨t, ht, Ht⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c (t / 4), by positivity, C, hC, ?_⟩
  intro m k j hn U u y ε M hε hεd hU hu hb l hl
  set X := siteBox (up h m k j y) (5 * (2 * h + 1))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hl _ (self_mem_siteBox _ _))
  have hUu : IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have hreg : RegB (up h m k j y) h ⊆ (X : Set _) := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_siteBox.2 ((GridMaps.dinf_ofs_self_le _ (B := h) fun i ↦ abs_le.2 (hv i)).trans
      (by omega))
  have hP : PlaqBoundHS U X (4 * ε) := ChangeOfBase.plaqBoundHS_of_norm_gauge_sub_one_le
    (fun z ↦ G.unitary _ (hu z)) fun i z hz hz' ↦
      ⟨G.unitary _ (hUu i z), hb (i, z) (mem_bondsIn.2 ⟨hz, hz'⟩)⟩
  have hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 :=
    (Ht (4 * ε) (by positivity) (by linarith [hεd.trans (min_le_right _ _)])).2
  let l' : Form0 N (nn h m k j) := (X : Set _).indicator (AdF0 u l)
  have hl' (z) : ‖l' z‖ ≤ M := by
    by_cases hz : z ∈ (X : Set _)
    · rw [show l' z = _ from Set.indicator_of_mem hz _, AdF0, G.opNorm_Ad (hu z)]
      exact hl z hz
    · rwa [show l' z = _ from Set.indicator_of_notMem hz _, norm_zero]
  have e₁ : blockAvg (Config.restrictOn X (U.gauge u)) l' (up h m k j y) h =
      Ad (u (up h m k j y)) (QpStep h m k j U l y) :=
    blockAvg_eq_of_gauge (by omega) hU.gauge (fun z ↦ G.unitary _ (hu z)) hω hP
      (fun ρ z hz hz' ↦ ((U.gauge u).eqOnBondsIn_restrictOn X (ρ, z)
        (mem_bondsIn.2 ⟨hz, hz'⟩)).symm) hreg fun z hz ↦ Set.indicator_of_mem (hreg hz) _
  have e₂ : blockAvg 1 l' (up h m k j y) h = QpStep h m k j 1 (AdF0 u l) y :=
    blockAvg_congr (by omega) (fun _ _ _ _ ↦ rfl) fun z hz ↦ Set.indicator_of_mem (hreg hz) _
  rw [← e₁, ← e₂]
  exact H (hεd.trans (min_le_left _ _)) hM (norm_restrictOn_sub_one_le hε hb) hl' _

/-- **The transposed lift in a gauge near one site** (Supplement `lem:two-run-vertex`, "Comparison
by duality", `lem:form-lift`(iv)): in the setting of `exists_norm_Ad_QpStep_sub_one_le`,
`Ad_{u(Ly)} 𝓛ᵀg` is given by the weights at the trivial field up to `C ε sup |g|`. -/
theorem exists_norm_Ad_straightLiftT_sub_unitTranspose_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ d > 0, ∃ C, 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {u : Site (nn h m k j) → GLN} {y : Site (nn h m k (j + 1))}
        {ε M : ℝ}, 0 ≤ ε → ε ≤ d → IsGField G U → (∀ z, u z ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) →
      ∀ {g : Form1 N (nn h m k j)},
      (∀ κ, ∀ z ∈ siteBox (up h m k j y) (5 * (2 * h + 1)), ‖g κ z‖ ≤ M) → ∀ μ,
      ‖Ad (u (up h m k j y)) (straightLiftT U hj ⊤ g μ y) -
          unitTranspose (straightLiftWeight hj) μ (AdF1 u g μ) y‖ ≤ C * ε * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  obtain ⟨t, ht, Ht⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c (t / 4), by positivity, K, hK, ?_⟩
  intro m k j hj hn U u y ε M hε hεd hU hu hb g hg μ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg 0 _ (self_mem_siteBox _ _))
  have hUu : IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 :=
    (Ht (4 * ε) (by positivity) (by linarith [hεd.trans (min_le_right _ _)])).2
  have hW : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε :=
    fun b hb' ↦ ⟨G.unitary _ (hUu b.1 b.2), hb b hb'⟩
  rw [← straightLiftT_gauge_of_near hj hn (fun z ↦ G.unitary _ (hu z)) y hε hω hW,
    ← straightLiftT_one_apply hj hn]
  have hW' : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (U.gauge u b.1 b.2) ∧ IsU ((1 : Config N (nn h m k j)) b.1 b.2) ∧
        ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε ∧
        ‖((1 : Config N (nn h m k j)) b.1 b.2 : Mat) - 1‖ ≤ ε ∧
        ‖(U.gauge u b.1 b.2 : Mat) - (1 : Config N (nn h m k j)) b.1 b.2‖ ≤ ε := fun b hb' ↦ by
    have e : ((1 : Config N (nn h m k j)) b.1 b.2 : Mat) = 1 := rfl
    rw [e, sub_self, norm_zero]
    exact ⟨(hW b hb').1, IsU.one, hb b hb', hε, hb b hb'⟩
  have hg' : ∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖AdF1 u g κ x‖ ≤ M := fun κ x hx ↦ by
    rw [AdF1, G.opNorm_Ad (hu x)]
    exact hg κ x (mem_siteBox.2 (hx.trans (by omega)))
  exact (H hj hn y hε (hεd.trans (min_le_left _ _)) hε hW' hM hg' μ).2

/-! ### The pointwise comparison of one step -/

/-- **The three maps near a site at which the form oscillates little** (Supplement
`lem:two-run-one-cube`(i), `eq:split-mismatch`): if the plaquettes within `6L` of `Ly` are at most
`ω`, and there `‖w‖ ≤ M` and the covariant differences of `w` along the bonds are at most `o`, then
`𝓛ᵀw`, `Q(U)w` and `Q'(U)w_μ` at `y` are within `C(o + ωM)` of `w_μ(Ly)`. -/
theorem exists_norm_averages_sub_centre_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {m k j : ℕ} (hj : j < k), 2 * (6 * (2 * h + 1)) + 1 < nn h m k j →
      ∀ {U : Config N (nn h m k j)} {y : Site (nn h m k (j + 1))} {ω M o : ℝ}, 0 ≤ ω → ω ≤ c →
      IsGField G U → PlaqBoundHS U (siteBox (up h m k j y) (6 * (2 * h + 1))) ω →
      ∀ {w : Form1 N (nn h m k j)},
      (∀ μ, ∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)), ‖w μ z‖ ≤ M) →
      (∀ μ κ, ∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)),
        ‖Ad (U κ z) (w μ (z + unit _ κ)) - w μ z‖ ≤ o) → ∀ μ,
      ‖straightLiftT U hj ⊤ w μ y - w μ (up h m k j y)‖ ≤ C * (o + ω * M) ∧
      ‖Qstep h m k j U w μ y - w μ (up h m k j y)‖ ≤ C * (o + ω * M) ∧
      ‖QpStep h m k j U (w μ) y - w μ (up h m k j y)‖ ≤ C * (o + ω * M) := by
  obtain ⟨d₁, K₁, hd₁, hK₁, H₁⟩ := exists_norm_straightLiftT_sub_const_le_on_box N h
  obtain ⟨d₂, C₂, hd₂, hC₂, H₂⟩ := exists_norm_Ad_Qstep_sub_AdF1_le G h
  obtain ⟨d₃, hd₃, C₃, hC₃, H₃⟩ := exists_norm_Ad_QpStep_sub_one_le G h
  obtain ⟨t, ht, Ht⟩ := exists_axialGauge_threshold N h one_pos
  -- the links are within `T ω` of `1` in the axial gauge
  set T : ℝ := 36 * (2 * h + 1 : ℕ) * Real.sqrt N with hT
  have hT₀ : 0 ≤ T := by positivity
  set D : ℝ := 60 * (2 * h + 1 : ℕ) with hD
  have hD₀ : 0 ≤ D := by positivity
  set d : ℝ := min (min d₁ d₂) (min d₃ (t / 4)) with hd
  have hd₀ : 0 < d := by positivity
  refine ⟨d / (T + 1), by positivity, (K₁ + C₂ + C₃ + 1) * (D + 1) * (2 * T + 1), by positivity, ?_⟩
  intro m k j hj hn U y ω M o hω hωc hU hP w hw ho μ
  obtain ⟨u, hu, hb⟩ := exists_gauge_siteBox_of_plaqBoundHS hn hU hP
  set y₀ := up h m k j y
  set ε : ℝ := T * ω with hε
  have hε₀ : 0 ≤ ε := by positivity
  have hεd : ε ≤ d := by
    have := (le_div_iff₀ (by positivity)).1 hωc
    linarith
  replace hb : ∀ b ∈ bondsIn (siteBox y₀ (6 * (2 * h + 1))),
      ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε := fun b hb' ↦
    (hb b hb').trans_eq (by rw [hε, hT]; push_cast; ring)
  have hbox : siteBox y₀ (5 * (2 * h + 1)) ⊆ siteBox y₀ (6 * (2 * h + 1)) :=
    siteBox_mono _ (by omega)
  have hb₅ : ∀ b ∈ bondsIn (siteBox y₀ (5 * (2 * h + 1))),
      ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε := fun b hb' ↦
    hb b (mem_bondsIn.2 ((mem_bondsIn.1 hb').imp (hbox ·) (hbox ·)))
  have hUu : IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have hi (z) : IsU (u z) := G.unitary _ (hu z)
  have h₀ : y₀ ∈ siteBox y₀ (6 * (2 * h + 1)) := self_mem_siteBox _ _
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw μ _ h₀)
  have ho₀ : 0 ≤ o := (norm_nonneg _).trans (ho μ 0 _ h₀)
  have hn' : 4 * h + 4 ≤ nn h m k j := by omega
  -- the oscillation in the gauge
  set e : ℝ := o + 2 * ε * M with he
  have he₀ : 0 ≤ e := by positivity
  have hosc (κ) {z} (hz : z ∈ siteBox y₀ (6 * (2 * h + 1))) :
      ‖AdF1 u w κ z - AdF1 u w κ y₀‖ ≤ D * e := by
    refine (norm_Ad_sub_le_of_mem_siteBox hi (fun b hb' ↦ ⟨G.unitary _ (hUu b.1 b.2), hb b hb'⟩)
      (hw κ) (fun b hb' ↦ ho κ _ _ (mem_bondsIn.1 hb').1) hz).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ he₀
    rw [hD]
    push_cast
    linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hεM : ε * M ≤ e := by
    have : 0 ≤ ε * M := by positivity
    rw [he]
    linarith
  -- a bound in the gauge is a bound
  have back {Z : Mat} {C' : ℝ} (hC' : 0 ≤ C') (hle : C' ≤ K₁ + C₂ + C₃ + 1)
      (hZ : ‖Ad (u y₀) Z - AdF1 u w μ y₀‖ ≤ C' * (ε * M) + C' * (D * e) ∨
        ‖Ad (u y₀) Z - AdF1 u w μ y₀‖ ≤ C' * (ε * M) + D * e) :
      ‖Z - w μ y₀‖ ≤ (K₁ + C₂ + C₃ + 1) * (D + 1) * (2 * T + 1) * (o + ω * M) := by
    rw [AdF1, ← Ad_sub, G.opNorm_Ad (hu _)] at hZ
    have hDe : 0 ≤ D * e := by positivity
    have h₁ : ‖Z - w μ y₀‖ ≤ (K₁ + C₂ + C₃ + 1) * ((D + 1) * e) := by
      have h₂ := mul_le_mul hle hεM (by positivity) (by positivity)
      have h₃ := mul_le_mul_of_nonneg_right hle hDe
      have h₄ : 1 * (D * e) ≤ (K₁ + C₂ + C₃ + 1) * (D * e) :=
        mul_le_mul_of_nonneg_right (by linarith) hDe
      rcases hZ with hZ | hZ <;> linarith
    have h₂ : e ≤ (2 * T + 1) * (o + ω * M) := by
      have : 0 ≤ ω * M := by positivity
      have : 0 ≤ T * o := by positivity
      rw [he, hε]
      linarith
    calc _ ≤ (K₁ + C₂ + C₃ + 1) * ((D + 1) * ((2 * T + 1) * (o + ω * M))) := h₁.trans (by gcongr)
      _ = _ := by ring
  refine ⟨back (C' := K₁) hK₁ (by linarith) (.inl ?_),
    back (C' := C₂) hC₂ (by linarith) (.inr ?_), back (C' := C₃) hC₃ (by linarith) (.inr ?_)⟩
  · have hω' : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 := (Ht _ (by positivity)
      (by linarith [hεd.trans ((min_le_right _ _).trans (min_le_right _ _))])).2
    have hW : ∀ b ∈ bondsIn (siteBox y₀ (5 * (2 * h + 1))),
        IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε :=
      fun b hb' ↦ ⟨G.unitary _ (hUu b.1 b.2), hb₅ b hb'⟩
    rw [← straightLiftT_gauge_of_near hj hn' hi y hε₀ hω' hW]
    refine (H₁ hj hn' y hε₀ (hεd.trans ((min_le_left _ _).trans (min_le_left _ _))) hW
      (Z := fun κ ↦ AdF1 u w κ y₀) (η := D * e) (M := M) (by positivity) (fun κ ↦ ?_)
      (fun κ x hx ↦ hosc κ (mem_siteBox.2 (hx.trans (by omega)))) μ).trans_eq (by ring)
    rw [AdF1, G.opNorm_Ad (hu _)]
    exact hw κ _ h₀
  · refine (H₂ hj hn' one_pos hε₀ (hεd.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (by omega) hU hu hb hw (q := o) (fun κ z hz ↦ ?_) y₀ h₀).trans ?_
    · rw [Dfw, Complex.ofReal_one, _root_.inv_one, one_smul]
      exact ho μ κ z hz
    · rw [one_mul, ← he, mul_assoc C₂]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he₀)
      rw [hD]
      push_cast
      linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (QpStep h m k j 1 (AdF0 u (w μ)) y) _).trans
      (add_le_add ((H₃ hn' hε₀ (hεd.trans ((min_le_right _ _).trans (min_le_left _ _))) hU hu hb₅
        fun z hz ↦ hw μ z (hbox hz)).trans_eq (mul_assoc _ _ _)) ?_)
    rw [QpStep_one_apply, ← Nat.cast_pow]
    refine norm_inv_smul_sum_sub_le (by positivity) (by simp [Pts]) fun x _ ↦ hosc μ
      (mem_siteBox.2 ((GridMaps.dinf_ofs_self_le _ (B := h) (GridMaps.abs_offP_le h x)).trans
        (by omega)))

/-! ### The average of a commutator, one step -/

/-- **The average of a commutator against the commutator of the averages**, one step (Supplement
`lem:two-run-vertex`, the entry `i[K, λ]`): in the setting of `exists_norm_averages_sub_centre_le`,
with `‖K‖ ≤ B`, the two sides differ by at most `C B (o + ωM)`. -/
theorem exists_norm_Q2step_lie_sub_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ {m k j : ℕ} (_ : j < k), 2 * (6 * (2 * h + 1)) + 1 < nn h m k j →
      ∀ {U : Config N (nn h m k j)} {y : Site (nn h m k (j + 1))} {ω B M o : ℝ}, 0 ≤ ω → ω ≤ c →
      IsGField G U → PlaqBoundHS U (siteBox (up h m k j y) (6 * (2 * h + 1))) ω →
      ∀ {K : Form2 N (nn h m k j)} {l : Form0 N (nn h m k j)} {μ ν : Fin 4},
      (∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)), ‖K μ ν z‖ ≤ B) →
      (∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)), ‖l z‖ ≤ M) →
      (∀ κ, ∀ z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)),
        ‖Ad (U κ z) (l (z + unit _ κ)) - l z‖ ≤ o) →
      ‖Q2step h m k j U (fun i i' x ↦ ⁅K i i' x, l x⁆) μ ν y -
          ⁅Q2step h m k j U K μ ν y, QpStep h m k j U l y⁆‖ ≤ C * B * (o + ω * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_averages_sub_centre_le G h
  refine ⟨c, hc, 2 * (4 * (5 * h : ℕ) + C), by positivity, ?_⟩
  intro m k j hj hn U y ω B M o hω hωc hU hP K l μ ν hK hl ho
  have h₀ := self_mem_siteBox (up h m k j y) (6 * (2 * h + 1))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hK _ h₀)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hl _ h₀)
  have ho₀ : 0 ≤ o := (norm_nonneg _).trans (ho 0 _ h₀)
  have hmean := (H hj hn hω hωc hU hP (w := fun _ ↦ l) (fun _ ↦ hl) (fun _ ↦ ho) μ).2.2
  set Λ := QpStep h m k j U l y
  let f : Mat →ₗ[ℝ] Mat := LinearMap.mulRight ℝ Λ - LinearMap.mulLeft ℝ Λ
  have hf (Z : Mat) : f Z = ⁅Z, Λ⁆ := by simp [f, Ring.lie_def]
  rw [← hf]
  refine norm_Q2step_sub_map_le U U _ K f μ ν y (by positivity) fun x a ha b hb z hz ↦ ?_
  rw [ofs_add_nsmul, ofs_add_nsmul] at hz
  set v : Fin 4 → ℤ := offP h x + Pi.single μ (a : ℤ) + Pi.single ν (b : ℤ)
  have hv (i) : -(h : ℤ) ≤ v i ∧ v i ≤ 5 * h := by
    have h₁ := abs_le.1 (GridMaps.abs_offP_le h x i)
    simp only [v, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  have hzX : z ∈ siteBox (up h m k j y) (6 * (2 * h + 1)) :=
    hz ▸ mem_siteBox.2 ((GridMaps.dinf_ofs_self_le _ (B := 5 * h) fun i ↦ by
      have := hv i
      rw [abs_le]
      push_cast
      omega).trans (by omega))
  have hpath : ‖Ad (uG U (up h m k j y) h z) (l z) - l (up h m k j y)‖ ≤ 4 * (5 * h : ℕ) * o := by
    rw [hz, uG, AxialReference.rep_ofs _ _ fun i ↦ by have := hv i; omega]
    refine (norm_Ad_hol_stair_sub_le (R := 5 * h) hU.gauge l (fun i ↦ ?_) (List.Perm.refl _) ho₀
      fun κ z hz _ ↦ ho κ z (mem_siteBox.2 (hz.trans (by omega)))).trans_eq (by push_cast; ring)
    have := hv i
    push_cast
    omega
  have hΛ : ‖Ad (uG U (up h m k j y) h z) (l z) - Λ‖ ≤
      (4 * (5 * h : ℕ) + C) * (o + ω * M) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (l (up h m k j y)) _).trans ?_
    rw [norm_sub_rev _ Λ]
    have : 0 ≤ ω * M := by positivity
    calc _ ≤ 4 * (5 * h : ℕ) * (o + ω * M) + C * (o + ω * M) :=
          add_le_add (hpath.trans (by gcongr; linarith)) hmean
      _ = _ := by ring
  set τ := uG U (up h m k j y) h z
  have hτ : IsU τ := hol_isU hU.gauge _
  have e : Ad τ ⁅K μ ν z, l z⁆ - ⁅Ad τ (K μ ν z), Λ⁆ =
      Ad τ (K μ ν z) * (Ad τ (l z) - Λ) - (Ad τ (l z) - Λ) * Ad τ (K μ ν z) := by
    rw [Ring.lie_def, Ring.lie_def, Ad_sub, Ad_mul_mul, Ad_mul_mul, mul_sub, sub_mul]
    abel
  rw [hf, e]
  have hKz : ‖Ad τ (K μ ν z)‖ ≤ B := by
    rw [SupportCont.opNorm_Ad_unitary hτ]
    exact hK z hzX
  calc _ ≤ ‖Ad τ (K μ ν z)‖ * ‖Ad τ (l z) - Λ‖ + ‖Ad τ (l z) - Λ‖ * ‖Ad τ (K μ ν z)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * (‖Ad τ (K μ ν z)‖ * ‖Ad τ (l z) - Λ‖) := by ring
    _ ≤ 2 * (B * ((4 * (5 * h : ℕ) + C) * (o + ω * M))) := by gcongr
    _ = _ := by ring

end MultiscaleAverages

end CoreLean

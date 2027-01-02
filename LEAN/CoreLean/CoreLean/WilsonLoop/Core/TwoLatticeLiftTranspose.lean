module

public import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
public import CoreLean.WilsonLoop.Core.StraightLiftStar
public import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.TwoLatticeCurrentLift

/-!
# The transpose of the torus lift near the trivial gauge field

Supplement `lem:two-lattice-products` replaces the transpose `𝓛ᵀ` of the lift of
`lem:form-lift`(iv) at a gauge field near `1` by the one at the trivial field, which is given by
the weights `straightLiftWeight`. All the hypotheses are on the gauge field near one coarse site.

## Main statements

* `MultiscaleAverages.exists_norm_straightLiftT_le_of_plaqBoundHS_on_box`: the bound of `𝓛ᵀ`
  from unitarity and small plaquettes.
* `MultiscaleAverages.exists_straightLiftT_mem_on_box`: `𝓛ᵀ` preserves `𝔤` and `𝔤ᶜ`.
* `exists_norm_straightLiftT_sub_unitTranspose_le_of_plaqBoundHS`: the comparison with the
  weights for every `r ≥ 0`, without a separate bound on the face blocks.
* `exists_isNearTranspose_straightLiftT_of_plaqBoundHS_five` proves comparison and preservation
  of both Lie spaces on a set of coarse sites using the boxes of radius `5L`.
* `exists_isNearTranspose_straightLiftT_of_plaqBoundHS` gives the result for radius `6L`.

## Implementation notes

The gauge field is cut off by `Config.restrictOn` outside the box of radius `5L`, and
`straightLiftT_congr_config` takes the values back. The comparison has no upper bound on `r`: if
the links are not within the threshold of `exists_norm_straightLiftT_sub_le_on_box` of `1`, then
`r` is bounded below and the bounds of the two sides suffice.

## References

Supplement `lem:form-lift`(ii), (iv), `eq:lift-defect`, `lem:two-lattice-products`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa Blocks BlockHolonomies RegularAverages
open WilsonLoop (bondsIn siteBox mem_bondsIn mem_siteBox)

variable {N : ℕ}

/-! ### The gauge field cut off outside a box -/

section Cutoff

variable {n : ℕ} [NeZero n] {U : Config N n} {X : Finset (Site n)}

/-- A configuration with values in `G` on the bonds in `X`, continued by `1`, has values in `G`. -/
theorem LatticeKappa.IsGField.restrictOn {G : GaugeGroup N}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) : IsGField G (U.restrictOn X) := by
  intro ν z
  rw [Config.restrictOn]
  split_ifs with hb
  exacts [hU _ hb, G.carrier.one_mem]

/-- The plaquettes in `X` do not change if the configuration is cut off outside `X`. -/
theorem BlockHolonomies.PlaqBoundHS.restrictOn {c : ℝ} (hP : PlaqBoundHS U X c) :
    PlaqBoundHS (U.restrictOn X) X c := by
  rintro ρ σ z ⟨h₀, h₁, h₂, h₃⟩
  rw [WilsonLoop.plaq_congr_of_bondsIn (U.eqOnBondsIn_restrictOn X)
    (WilsonLoop.plaqCorners_subset_iff.2 ⟨h₀, h₁, h₂, h₃⟩)]
  exact hP ρ σ z ⟨h₀, h₁, h₂, h₃⟩

end Cutoff

/-! ### The transposed lift at a gauge field which is regular in a box -/

namespace MultiscaleAverages

/-- **The bound of the transposed lift at small plaquettes, from the gauge field near one site**
(Supplement `lem:form-lift`(ii), (iv)): `exists_norm_straightLiftT_le_of_plaqBoundHS` for the torus
lift, with the hypotheses on the links and the plaquettes only in the box of radius `5L` about the
first end of the coarse bond. The form is read within `3L` of it, the range of the source. -/
theorem exists_norm_straightLiftT_le_of_plaqBoundHS_on_box (N h : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))),
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (U b.1 b.2)) →
      PlaqBoundHS U (siteBox (up h m k j y) (5 * (2 * h + 1))) c →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ},
      (∀ ν s, dinf s (up h m k j y) ≤ 3 * (2 * h + 1) → ‖g ν s‖ ≤ M) →
      ∀ μ, ‖straightLiftT U hj ⊤ g μ y‖ ≤ C * M := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_straightLiftT_le_of_plaqBoundHS N h
  refine ⟨c, hc, C, hC, fun {m k j} hj hn {U} y hU hP {g M} hg μ ↦ ?_⟩
  rw [← straightLiftT_congr_config hj hn y (U.eqOnBondsIn_restrictOn _) μ]
  exact H hj hn _ ⊤ g μ y (LatticeKappa.IsGField.restrictOn (G := RetainedUnit.unitaryGauge) hU)
    (hP.restrictOn.mono (fun x hx ↦ mem_siteBox.2 (le_trans hx (by omega))) le_rfl) hg

/-- The box bound of Supplement `lem:form-lift`(ii), (iv) with the explicit face estimate
of (i). Small plaquettes in the box suffice for this bound. -/
theorem exists_norm_straightLiftT_le_on_box (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))),
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (U b.1 b.2)) →
      PlaqBoundHS U (siteBox (up h m k j y) (5 * (2 * h + 1))) c →
      (∀ ν z, dinf y z ≤ 1 → ‖((2 * h + 1 : ℕ) : ℂ) • faceN U ν z hj - 1‖ ≤ 1 / 8) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ},
      (∀ ν s, dinf s (up h m k j y) ≤ 3 * (2 * h + 1) → ‖g ν s‖ ≤ M) →
      ∀ μ, ‖straightLiftT U hj ⊤ g μ y‖ ≤ C * M := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_straightLiftT_le_of_plaqBoundHS_on_box N h
  exact ⟨c, C, hc, hC, fun {m k j} hj hn {U} y hU hP _ {g M} hg ↦ H hj hn y hU hP hg⟩

/-- **The transposed lift preserves `𝔤` and `𝔤ᶜ`, from the gauge field near one site** (Supplement
`lem:form-lift`(iv), `lem:two-lattice-products`): the links have values in `G` and the plaquettes
are small in the box of radius `5L` about the first end of the coarse bond. The threshold depends
on `N` and `h` only. -/
theorem exists_straightLiftT_mem_on_box (N h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput →
      ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))),
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), U b.1 b.2 ∈ G.carrier) →
      PlaqBoundHS U (siteBox (up h m k j y) (5 * (2 * h + 1))) c →
      ∀ {g : Form1 N (nn h m k j)} (μ : Fin 4),
        ((∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → g κ b ∈ G.lie) →
          straightLiftT U hj ⊤ g μ y ∈ G.lie) ∧
        ((∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → g κ b ∈ G.lieC) →
          straightLiftT U hj ⊤ g μ y ∈ G.lieC) := by
  obtain ⟨c, hc, H⟩ := exists_straightLiftT_mem_lie N h
  obtain ⟨d, hd, hd'⟩ := exists_liftRadius N h
  refine ⟨min c d, lt_min hc hd, fun {G} hG {m k j} hj hn {U} y hU hP {g} μ ↦ ?_⟩
  rw [← straightLiftT_congr_config hj hn y (U.eqOnBondsIn_restrictOn _) μ]
  have hV := LatticeKappa.IsGField.restrictOn hU
  refine ⟨fun hg ↦ H hG hj hn hV y (hP.restrictOn.mono subset_rfl (min_le_left _ _)) hg μ,
    fun hg ↦ straightLiftT_mem_lieC hG hj hV hd.le hd' ?_ hg μ⟩
  have h5 := WilsonLoop.boxR_subset_siteBox (up h m k j y) (5 * (2 * h + 1))
  push_cast at h5 ⊢
  exact hP.restrictOn.mono h5 (min_le_right _ _)

end MultiscaleAverages

/-! ### The comparison with the trivial gauge field -/

namespace WilsonLoop

open MultiscaleAverages

/-- **The transposed torus lift and its weights at the trivial field** (Supplement
`lem:two-lattice-products`, `lem:form-lift`(iv), `eq:lift-defect`). For unitary links within
`r / L` of `1` and small plaquettes in the box of radius `5L` about `Ly`, the error at `y` is at
most `K r M` for a form bounded by `M` within `9h + 3` of `Ly`. This holds for every `r ≥ 0`. -/
theorem exists_norm_straightLiftT_sub_unitTranspose_le_of_plaqBoundHS (N h : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {r : ℝ}, 0 ≤ r →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (U b.1 b.2) ∧
        ‖(U b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r / ((2 * h + 1 : ℕ) : ℝ)) →
      PlaqBoundHS U (siteBox (up h m k j y) (5 * (2 * h + 1))) c →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x‖ ≤ M) →
      ∀ μ, ‖straightLiftT U hj ⊤ g μ y - unitTranspose (straightLiftWeight hj) μ (g μ) y‖ ≤
        K * r * M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h₀ (A : Matrix (Fin 0) (Fin 0) ℂ) : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intros
    rw [h₀, zero_mul, zero_mul]
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  obtain ⟨c', hc', C, hC, H'⟩ := exists_norm_straightLiftT_le_of_plaqBoundHS_on_box N h
  refine ⟨c', max K ((C + K) / c), hc', hK.trans (le_max_left _ _), ?_⟩
  intro m k j hj hn U y r hr hU hP g M hM hg μ
  have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * h)
  have hrL : r / ((2 * h + 1 : ℕ) : ℝ) ≤ r := div_le_self hr hL
  have hone {ε : ℝ} (hε : 0 ≤ ε) :
      ‖((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε := by
    simpa using hε
  rw [← straightLiftT_one_apply hj hn]
  rcases le_or_gt (r / ((2 * h + 1 : ℕ) : ℝ)) c with hs | hl
  · -- the links are within the threshold: the perturbation bound
    have hr₀ : 0 ≤ r / ((2 * h + 1 : ℕ) : ℝ) := by positivity
    refine (H hj hn (W' := 1) y hr₀ hs hr₀ (fun b hb ↦ ?_) hM hg μ).2.trans ?_
    · exact ⟨(hU b hb).1, IsU.one, (hU b hb).2, hone hr₀, (hU b hb).2⟩
    · gcongr
      exact le_max_left _ _
  · -- otherwise `c ≤ r`: the bounds of the two values
    have h₁ : ‖straightLiftT (1 : Config N (nn h m k j)) hj ⊤ g μ y‖ ≤ K * M :=
      (H hj hn (W := 1) (W' := 1) y le_rfl hc.le le_rfl
        (fun b _ ↦ ⟨IsU.one, IsU.one, hone le_rfl, hone le_rfl, by simp⟩) hM hg μ).1
    have h₂ : ‖straightLiftT U hj ⊤ g μ y‖ ≤ C * M :=
      H' hj hn y (fun b hb ↦ (hU b hb).1) hP (fun ν s hs ↦ hg ν s (by omega)) μ
    have h₃ : C + K ≤ (C + K) / c * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hl.le.trans hrL) (by positivity)
    calc _ ≤ C * M + K * M := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
      _ = (C + K) * M := by rw [add_mul]
      _ ≤ (C + K) / c * r * M := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

/-- The comparison of Supplement `lem:two-lattice-products` with the explicit face estimate
of `lem:form-lift`(i) at the neighbouring coarse sites. -/
theorem exists_norm_straightLiftT_sub_unitTranspose_le (N h : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} (y : Site (nn h m k (j + 1))) {r : ℝ}, 0 ≤ r →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (U b.1 b.2) ∧
        ‖(U b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r / ((2 * h + 1 : ℕ) : ℝ)) →
      PlaqBoundHS U (siteBox (up h m k j y) (5 * (2 * h + 1))) c →
      (∀ ν z, dinf y z ≤ 1 → ‖((2 * h + 1 : ℕ) : ℂ) • faceN U ν z hj - 1‖ ≤ 1 / 8) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M → (∀ ν b, ‖g ν b‖ ≤ M) →
      ∀ μ, ‖straightLiftT U hj ⊤ g μ y - unitTranspose (straightLiftWeight hj) μ (g μ) y‖ ≤
        K * r * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_unitTranspose_le_of_plaqBoundHS N h
  exact ⟨c, K, hc, hK, fun {m k j} hj hn {U} y {r} hr hU hP _ {g M} hM hg ↦
    H hj hn y hr hU hP hM (fun κ x _ ↦ hg κ x)⟩

variable (h : ℕ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Ln" => (2 * h + 1 : ℕ)
local notation "Lr" => ((2 * h + 1 : ℕ) : ℝ)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-- The transpose estimate of Supplement `lem:two-lattice-products` on the smaller boxes
of radius `5L` used in `lem:moved-image`. Both Lie algebra membership and the comparison
with the trivial stencil use only links and plaquettes inside these boxes. -/
theorem exists_isNearTranspose_straightLiftT_of_plaqBoundHS_five (G : GaugeGroup N)
    (hGc : IsClosed G.mats) :
    ∃ c₄ K : ℝ, 0 < c₄ ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (U : Config N (nn h m k j)) (S : Set (Site (nn h m k (j + 1)))) {r : ℝ}, 0 ≤ r →
      (∀ y ∈ S, ∀ ν z, z ∈ siteBox (up h m k j y) (5 * Ln) →
        z + unit _ ν ∈ siteBox (up h m k j y) (5 * Ln) →
        U ν z ∈ G.carrier ∧ ‖(U ν z : Mat) - 1‖ ≤ r / Lr) →
      (∀ y ∈ S, ∀ ρ ν z, PlaqIn (siteBox (up h m k j y) (5 * Ln)) ρ ν z →
        hs ((plaq U ρ ν z : Mat) - 1) ≤ c₄) →
      ∀ V : Submodule ℝ Mat, V = G.lieSubmodule (GaugeGroup.lieInput_of_isClosed hGc) ∨
        V = (G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hGc)).restrictScalars ℝ →
        IsNearTranspose (straightLiftWeight hj) (straightLiftT U hj ⊤) V (fun _ ↦ S) K r := by
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨c, hc, Hmem⟩ := exists_straightLiftT_mem_on_box N h
  obtain ⟨c', K, hc', hK, Hnear⟩ :=
    exists_norm_straightLiftT_sub_unitTranspose_le_of_plaqBoundHS N h
  refine ⟨min c c', K, lt_min hc hc', hK, ?_⟩
  intro m k j hj hn U S r hr hU hP V hV μ y hy g M hM hgV hgM
  have hU' (b) (hb : b ∈ bondsIn (siteBox (up h m k j y) (5 * Ln))) :=
    hU y hy b.1 b.2 (mem_bondsIn.1 hb).1 (mem_bondsIn.1 hb).2
  have hP₅ : PlaqBoundHS U (siteBox (up h m k j y) (5 * Ln)) (min c c') := hP y hy
  have hP' {ε : ℝ} (hε : min c c' ≤ ε) : PlaqBoundHS U (siteBox (up h m k j y) (5 * Ln)) ε :=
    hP₅.mono Set.Subset.rfl hε
  constructor
  · have hmem := Hmem hG hj hn y (fun b hb ↦ (hU' b hb).1)
      (hP' (min_le_left _ _)) (g := g) μ
    rcases hV with rfl | rfl
    · exact hmem.1 fun κ b _ ↦ hgV κ b
    · exact hmem.2 fun κ b _ ↦ hgV κ b
  · exact Hnear hj hn y hr (fun b hb ↦ (hU' b hb).imp_left (G.unitary _))
      (hP' (min_le_right _ _)) hM (fun κ x _ ↦ hgM κ x) μ

/-- **The torus lift in Supplement `lem:two-lattice-products`**. Link and plaquette bounds
within `6L` of each `Ly` for `y ∈ S` suffice for the transpose comparison on `S`, both for
the real Lie algebra and its complexification. This gives the `IsNearTranspose` hypothesis
of `exists_localFormProduct_tensor` for the lift of `lem:form-lift`(iv). -/
theorem exists_isNearTranspose_straightLiftT_of_plaqBoundHS (G : GaugeGroup N)
    (hGc : IsClosed G.mats) :
    ∃ c₄ K : ℝ, 0 < c₄ ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (U : Config N (nn h m k j)) (S : Set (Site (nn h m k (j + 1)))) {r : ℝ}, 0 ≤ r →
      (∀ y ∈ S, ∀ ν z, z ∈ siteBox (up h m k j y) (6 * Ln) →
        z + unit _ ν ∈ siteBox (up h m k j y) (6 * Ln) →
        U ν z ∈ G.carrier ∧ ‖(U ν z : Mat) - 1‖ ≤ r / Lr) →
      (∀ y ∈ S, ∀ ρ ν z, PlaqIn (siteBox (up h m k j y) (6 * Ln)) ρ ν z →
        hs ((plaq U ρ ν z : Mat) - 1) ≤ c₄) →
      ∀ V : Submodule ℝ Mat, V = G.lieSubmodule (GaugeGroup.lieInput_of_isClosed hGc) ∨
        V = (G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hGc)).restrictScalars ℝ →
        IsNearTranspose (straightLiftWeight hj) (straightLiftT U hj ⊤) V (fun _ ↦ S) K r := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isNearTranspose_straightLiftT_of_plaqBoundHS_five h G hGc
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn U S r hr hU hP
  have hbox (y) : siteBox (up h m k j y) (5 * Ln) ⊆ siteBox (up h m k j y) (6 * Ln) :=
    siteBox_mono _ (by omega)
  exact H hj hn U S hr
    (fun y hy ν z hz hz' ↦ hU y hy ν z (hbox y hz) (hbox y hz'))
    (fun y hy ρ ν z hz ↦ hP y hy ρ ν z (hz.mono (Finset.coe_subset.2 (hbox y))))

/-- The transpose comparison of Supplement `lem:two-lattice-products` with the explicit face
estimate of `lem:form-lift`(i) within `3L` of the lifted sites of `S`. -/
theorem exists_isNearTranspose_straightLiftT (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c₄ K : ℝ, 0 < c₄ ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (U : Config N (nn h m k j)) (S : Set (Site (nn h m k (j + 1)))) {r : ℝ}, 0 ≤ r →
      (∀ y ∈ S, ∀ ν z, z ∈ siteBox (up h m k j y) (6 * Ln) →
        z + unit _ ν ∈ siteBox (up h m k j y) (6 * Ln) →
        U ν z ∈ G.carrier ∧ ‖(U ν z : Mat) - 1‖ ≤ r / Lr) →
      (∀ y ∈ S, ∀ ρ ν z, PlaqIn (siteBox (up h m k j y) (6 * Ln)) ρ ν z →
        hs ((plaq U ρ ν z : Mat) - 1) ≤ c₄) →
      (∀ y ∈ S, ∀ ν z, dinf (up h m k j z) (up h m k j y) ≤ 3 * Ln →
        ‖Lc • faceN U ν z hj - 1‖ ≤ 1 / 8) →
      ∀ V : Submodule ℝ Mat, V = G.lieSubmodule (GaugeGroup.lieInput_of_isClosed hGc) ∨
        V = (G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hGc)).restrictScalars ℝ →
        IsNearTranspose (straightLiftWeight hj) (straightLiftT U hj ⊤) V (fun _ ↦ S) K r := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_isNearTranspose_straightLiftT_of_plaqBoundHS h G hGc
  exact ⟨c, K, hc, hK, fun {m k j} hj hn U S {r} hr hU hP _ ↦ H hj hn U S hr hU hP⟩

end WilsonLoop

end CoreLean

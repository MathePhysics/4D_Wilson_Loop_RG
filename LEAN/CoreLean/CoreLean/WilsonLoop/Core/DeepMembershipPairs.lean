module

public import CoreLean.WilsonLoop.Core.EvaluationRoots
public import CoreLean.WilsonLoop.Core.InteriorReading
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# Pairs with fixed radii on a domain of a finer scale — `prop:deep-membership`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:deep-membership`) restricts the pairs of
the sets `𝔈°_m(X̂; ρ̄)` (`Core/InteriorEvaluationPairs.lean`) to the domains `X ⊆ X̂` of a finer
scale `j < m`: the restriction is a pair of `𝔈°_j(X; θρ̄)` when the radii satisfy
`eq:deep-restriction`, `L^{-(m-j)} ρ_{l,m} ≤ θ ρ_{l,j}` (`l = 0, 1`), as constant radii do.  The
analytic part is `lem:deep-restriction`: on an interior domain the explicit conditions with the
radii `ρ⁺` at the scale `m` give those with the radii `θρ` at the scale `j`.  This file proves both.

## Main statements

* `CoreLean.WilsonLoop.IsLayerPairRep.deepRestrict`: **`lem:deep-restriction`**, the explicit
  conditions at a finer scale on an interior domain; `HasExplicitConditions.deepRestrict`, with the
  restriction to a subset.
* `CoreLean.WilsonLoop.IsEvaluationPair.exists_restrict`: **`prop:deep-membership`** under
  `eq:deep-restriction` (constant radii have it, `EvaluationRadii.IsConstant.deepRestriction`), by
  induction on the formation, for `G ⊂ G^c` (e.g. a compact connected group, the Core's standing
  assumption; the moved pairs read the configurations in `G^c`).
* `CoreLean.WilsonLoop.CoverBox.exists_isSizedCube_superset`: a cube of the grid of side `σ` around
  a box of side at most `9σ`.
* `CoreLean.WilsonLoop.HasGaugeOn.of_scale_le`, `IsShiftOfSize.congr`, `IsFieldOfSize.congr`,
  `IsLayerPairRep.congr_pair`: the conditions at a smaller scale, and
  their reading of the configuration and of the second entry on the bonds of the set only.
* `CoreLean.WilsonLoop.EvaluationRoots.chainRestrict_restrict`: the roots of the third form
  restrict to roots.
* `CoreLean.WilsonLoop.HasExplicitConditions.memComplexified`: a pair with the explicit conditions
  is complex, for `G ⊂ G^c` (e.g. a compact connected group).
* `CoreLean.WilsonLoop.PairOn.IsMoveBy.restrict_of_subset`,
  `CoreLean.WilsonLoop.PairOn.IsFreeFieldPair.restrict_of_subset`: the stages of a formation
  restrict, the moved pair up to its second entry at the bonds which are not interior; with
  `IsEvaluationFamily.exists_restrict` (`Core/DeepMembershipFamilies.lean`) they give the
  proposition for the families of the pairs.

## Implementation notes

* **The same formations and scales.**  The Core lowers the scales of the moves and the free fields
  by `m - j`; the sets of `Core/InteriorEvaluationPairs.lean` admit every scale `i ≥ j` of a
  formation, so the restriction keeps them (`i ≥ m > j`) and keeps the pair over which it is
  formed.
* **The moved pairs** agree with the moved pairs over the restrictions at the interior bonds only
  (`PairOn.restrict_move_J`), where the Core defines their second entries; the statement is up to
  the second entry at the other bonds.
* **The cubes of `π_j` in `Ω_j`** of the condition (E2) meeting `X` lie in cubes of side `10 M a_m`
  which are unions of cubes of `π_m`, within `20 M a_m` of `X` and so in `Ω_m`; this needs
  `20 σ_j ≤ 9 σ_m`, which `L ≥ 3` gives.

## References

* Core `prop:deep-membership`, `lem:deep-restriction`, `eq:deep-restriction`,
  `def:evaluation-pairs`, `def:pair-space-layers`, `def:local-divergence-form`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Blocks LatticePaths

/-! ### Distances of the sites of the covering space -/

/-- **The distance of the projections of two sites of the covering space** is at most their
distance in each coordinate. -/
theorem dinf_ofs_le {n : ℕ} [NeZero n] {z w : Fin 4 → ℤ} {d : ℕ} (h : ∀ ν, |z ν - w ν| ≤ d) :
    dinf (ofs (0 : Site n) z) (ofs 0 w) ≤ d := by
  refine Finset.sup_le fun ν _ ↦ ?_
  have e : (ofs (0 : Site n) z) ν - (ofs 0 w) ν = ((z ν - w ν : ℤ) : ZMod n) := by
    simp [ofs]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  zify
  exact h ν

/-! ### A cube of the coarser grid around a box -/

namespace CoverBox

/-- **A cube of the grid of side `σ` around a box** (Core, the proof of `lem:deep-restriction`): a
box whose side is at most `9σ` lies in a cube of side `10σ` which is a union of cubes of the
preimage of the grid of side `σ`, and the sites of this cube are within `10σ` of those of the box
in every coordinate. -/
theorem exists_isSizedCube_superset (B : CoverBox) {σ : ℕ} (hσ : 0 < σ)
    (hB : B.side + σ ≤ 10 * σ) :
    ∃ B' : CoverBox, B'.IsSizedCube σ ∧ B'.side = 10 * σ ∧ B.sites ⊆ B'.sites ∧
      ∀ w ∈ B'.sites, ∀ z ∈ B.sites, ∀ ν, |w ν - z ν| < 10 * σ := by
  set h : ℤ := ((σ : ℤ) - 1) / 2
  have hσz : (0 : ℤ) < σ := by exact_mod_cast hσ
  let c : Fin 4 → ℤ := fun ν ↦ σ * ((B.corner ν + h) / σ) - h
  have hc₁ : ∀ ν, c ν ≤ B.corner ν := fun ν ↦ by
    have := Int.ediv_mul_le (B.corner ν + h) hσz.ne'
    simp only [c]
    linarith
  have hc₂ : ∀ ν, B.corner ν < c ν + σ := fun ν ↦ by
    have := Int.lt_ediv_add_one_mul_self (B.corner ν + h) hσz
    simp only [c]
    linarith
  have hl : ∀ ν, (B.len ν : ℤ) + σ ≤ 10 * σ := fun ν ↦ by
    have := B.len_le_side ν
    exact_mod_cast (by omega : B.len ν + σ ≤ 10 * σ)
  have hside : (univ.sup fun _ : Fin 4 ↦ 10 * σ) = 10 * σ := Finset.sup_const univ_nonempty _
  refine ⟨⟨c, fun _ ↦ 10 * σ⟩, ⟨fun _ _ ↦ rfl, fun ν ↦ ⟨⟨(B.corner ν + h) / σ, by
      simp only [c]; ring⟩, Dvd.intro_left _ rfl⟩, by simp [side, hside],
      by simp only [side, hside]; omega⟩,
    hside, fun z hz ν ↦ ?_, fun w hw z hz ν ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hz ν
    refine ⟨(hc₁ ν).trans h₁, ?_⟩
    push_cast
    linarith [hc₂ ν, hl ν]
  · obtain ⟨h₁, h₂⟩ := hz ν
    obtain ⟨h₃, h₄⟩ := hw ν
    push_cast at h₄
    rw [abs_lt]
    constructor <;> linarith [hc₁ ν, hc₂ ν, hl ν]

end CoverBox

/-! ### The layers of an interior domain -/

section Layers

variable {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {j m n : ℕ} {X : Finset (Site C.size)}

/-- The sites of an interior domain lie in the domain of the label. -/
theorem IsInteriorDomain.mem (h : IsInteriorDomain C Ω m X) {x : Site C.size} (hx : x ∈ X) :
    x ∈ Ω m :=
  h x hx x (by rw [Blocks.dinf_eq_zero.2 rfl]; exact Nat.zero_le _)

/-- **An interior domain is its own layer** at its scale. -/
theorem IsInteriorDomain.layerOf_self (h : IsInteriorDomain C Ω m X) : layerOf Ω m X m = X := by
  simp only [layerOf, lt_irrefl, ite_false]
  exact Finset.inter_eq_left.2 fun _ hx ↦ h.mem hx

/-- **An interior domain has no lower layers** at its scale, for a label whose domains decrease. -/
theorem IsInteriorDomain.layerOf_eq_empty (h : IsInteriorDomain C Ω j X) (hΩ : Antitone Ω)
    (hn : n < j) : layerOf Ω j X n = ∅ := by
  simp only [layerOf, hn, ↓reduceIte]
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and,
    not_not]
  exact fun hx _ ↦ hΩ (by omega : n + 1 ≤ j) (h.mem hx)

end Layers

/-! ### The conditions at a smaller scale -/

/-- **A gauge on a set at a smaller scale** (Core, the proof of `lem:deep-restriction`): a gauge
with the bound `r ≥ 0` in the units `s` is one with the bound `(s'/s) r` in the units
`0 ≤ s' ≤ s`. -/
theorem HasGaugeOn.of_scale_le {n : ℕ} {G : GaugeGroup N} {a s s' r : ℝ} {U : Config N n}
    {D : Set (Fin 4 → ℤ)} (h : HasGaugeOn G a U D s r) (hs : 0 < s) (hs' : 0 ≤ s')
    (hss : s' ≤ s) (hr : 0 ≤ r) : HasGaugeOn G a U D s' (s' / s * r) := by
  obtain ⟨v, A, h₁, h₂⟩ := h
  have ht0 : 0 ≤ s' / s := div_nonneg hs' hs.le
  have ht1 : s' / s ≤ 1 := (div_le_one hs).2 hss
  refine ⟨v, A, fun μ z hz hz' ↦ ?_, fun μ ν z h1 h2 h3 h4 ↦ ?_⟩
  · obtain ⟨hA, he, hle⟩ := h₁ μ z hz hz'
    refine ⟨hA, he, ?_⟩
    calc s' * ‖A μ z‖ = s' / s * (s * ‖A μ z‖) := by field_simp
      _ ≤ s' / s * r := mul_le_mul_of_nonneg_left hle ht0
  · have hle := h₂ μ ν z h1 h2 h3 h4
    calc s' ^ 2 * ‖((a : ℂ)⁻¹ • (A ν (z + Pi.single μ 1) - A ν z))‖
        = (s' / s) ^ 2 * (s ^ 2 * ‖((a : ℂ)⁻¹ • (A ν (z + Pi.single μ 1) - A ν z))‖) := by
          field_simp
      _ ≤ (s' / s) ^ 2 * r := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ s' / s * r := mul_le_mul_of_nonneg_right (pow_le_of_le_one ht0 ht1 two_ne_zero) hr

/-- **Every pair of forms is of every size on no sites.** -/
theorem SecondEntryForms.isOfSizeOn_empty {S : Scales} (F : SecondEntryForms N S.size)
    (U : Config N S.size) (X : Finset (Site S.size)) (j : ℕ) (β γ : ℝ) :
    F.IsOfSizeOn U X ∅ j β γ where
  K_le _ hx := absurd hx (Finset.notMem_empty _)
  K_holder _ _ _ _ hx := absurd hx (Finset.notMem_empty _)
  ψ_le _ hx := absurd hx (Finset.notMem_empty _)
  ψ_holder _ _ _ _ hx := absurd hx (Finset.notMem_empty _)
  p_le _ _ hT := absurd hT (Finset.notMem_empty _)

/-! ### The sizes read the configuration on the bonds of the set only -/


section CongrScales

variable {S : Scales} {U U' : Config N S.size} {X : Finset (Site S.size)} {j : ℕ} {β ρ : ℝ}
  {A : Form1 N S.size} {ψ : Form0 N S.size}

/-- **The size of a field reads the configuration on the bonds of `X` only.** -/
theorem IsFieldOfSize.congr (hU : EqOnBondsIn X U U') (h : IsFieldOfSize S U X j ρ A) :
    IsFieldOfSize S U' X j ρ A where
  A_le := h.A_le
  grad_le x μ ν hp := by
    obtain ⟨hx, hxμ, -, -⟩ := plaqCorners_subset_iff.1 hp
    rw [← Dfw_congr _ hU μ _ hx hxμ]
    exact h.grad_le x μ ν hp

/-- **The size of a shift reads the configuration on the bonds of `X` only**, at the scales
`j ≤ k`: the differences `∇_U 𝐀` at the plaquettes and in the Hölder pairs of `X`, and the
transports of the Hölder seminorms. -/
theorem IsShiftOfSize.congr (hU : EqOnBondsIn X U U') (hj : j ≤ S.k)
    (h : IsShiftOfSize S U X j β ρ A ψ) : IsShiftOfSize S U' X j β ρ A ψ :=
  ⟨h.A_le, (h.forms.congr hU hj).congr_K (K' := fun μ ν ↦ Dfw (S.spacing 0 : ℂ) U' μ (A ν))
    fun _ μ _ hp ↦
      let ⟨hx, hxμ, _, _⟩ := plaqCorners_subset_iff.1 hp
      (Dfw_congr _ hU μ _ hx hxμ).symm⟩

end CongrScales

/-! ### Restrictions of gauge fields -/

section Restrict

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {X Y : Finset (Site n)}

/-- The restriction of a restriction. -/
theorem SupportField.restrict_restrict_extend (hXY : X ⊆ Y) (W : GField G n) :
    SupportField.restrict X ((SupportField.restrict Y W).extend 1) = SupportField.restrict X W := by
  funext b
  simp only [SupportField.restrict, SupportField.extend_of_mem 1 _ (bondsIn_mono hXY b.2)]

/-- The restriction of a gauge transform is the gauge transform of the restriction. -/
theorem SupportField.restrict_gauge_extend (hXY : X ⊆ Y) (U : SupportField G Y)
    (u : Site n → G.carrier) :
    SupportField.restrict X ((U.gauge u).extend 1) =
      (SupportField.restrict X (U.extend 1)).gauge u := by
  funext b
  have hb := bondsIn_mono hXY b.2
  simp only [SupportField.restrict, SupportField.gauge, SupportField.extend_of_mem 1 _ hb]

end Restrict

/-! ### `lem:deep-restriction`: the explicit conditions at a finer scale -/

section Deep

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br β : ℝ} {Ω : ℕ → Finset (Site C.size)}
  {R : EvaluationRadii} {j m : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}

/-- The ratio `a_j / a_m = L^{-(m-j)}` of the spacings. -/
theorem CubeSystem.spacing_div_spacing_eq_inv_pow (C : CubeSystem) {j m : ℕ} (hjm : j ≤ m) :
    C.spacing j / C.spacing m = ((C.L : ℝ) ^ (m - j))⁻¹ := by
  rw [Scales.spacing_div_spacing, ← zpow_natCast, ← zpow_neg]
  congr 1
  push_cast [Nat.cast_sub hjm]
  ring

/-- `σ_i a₀ / a_i = M` for the side `σ_i = M L^i` of the cubes of `π_i` in the units `a₀`. -/
theorem CubeSystem.cast_pow_mul_spacing_div (C : CubeSystem) (i : ℕ) :
    (C.L : ℝ) ^ (C.eM + i) * (C.spacing 0 / C.spacing i) = (C.L : ℝ) ^ C.eM := by
  rw [Scales.spacing_div_spacing]
  have hL : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
  rw [pow_add, ← zpow_natCast, ← zpow_natCast, mul_assoc, ← zpow_add₀ hL]
  simp

/-- A bound at the scale `m` read at the scale `j`: `a (t² u) ≤ b u` from `t a ≤ b`, `0 ≤ t ≤ 1`. -/
private theorem deep_aux {a b t u : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u)
    (hab : t * a ≤ b) : a * (t ^ 2 * u) ≤ b * u := by
  have : a * (t ^ 2 * u) ≤ (t * a) * u := by
    have h1 : t ^ 2 ≤ t := pow_le_of_le_one ht0 ht1 two_ne_zero
    nlinarith [mul_nonneg ha hu]
  exact this.trans (mul_le_mul_of_nonneg_right hab hu)

/-- **`lem:deep-restriction`: the explicit conditions at a finer scale.**  On a domain `X` which is
interior at the scale `m` for a label whose domains decrease, the explicit conditions with the radii
`ρ⁺` at the scale `m` give those with the radii `θρ` at every scale `j < m` for which
`eq:deep-restriction` holds, `L^{-(m-j)} ρ_{l,m} ≤ θ ρ_{l,j}` (`l = 0, 1`), with the same
representative.  On the interior domain the conditions have the one layer `X` at both scales; the
bounds of (E1), (E3) and (E4) carry at least one factor `a_j/a_m = L^{-(m-j)}`, and
`c⁺_{m,m} ≤ 1`; the gauges of (E2) on the cubes of `π_j` are those on cubes of side `10 M a_m`
around them, which lie in `Ω_m`; the cubes of the classes of the indices `n < j` do not meet `X`. -/
theorem IsLayerPairRep.deepRestrict
    (h : IsLayerPairRep C G βd Br Ω m (R.plusBounds β m) q U A' F) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hβd : 0 ≤ βd) (hBr : 0 ≤ Br) (hΩ : Antitone Ω) (hjm : j < m)
    (hX : IsInteriorDomain C Ω m X) (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j) :
    IsLayerPairRep C G βd Br Ω j (R.scaledBounds β j) q U A' F := by
  have hXj := hX.anti hΩ hjm.le
  set t := C.spacing j / C.spacing m with ht
  have ht' : t = ((C.L : ℝ) ^ (m - j))⁻¹ := C.spacing_div_spacing_eq_inv_pow hjm.le
  have ht0 : 0 ≤ t := div_nonneg (C.spacing_pos j).le (C.spacing_pos m).le
  have ht1 : t ≤ 1 := (div_le_one (C.spacing_pos m)).2 (C.spacing_monotone hjm.le)
  rw [← ht'] at h₀ h₁
  have hc0 : 0 ≤ layerFactorPlus R.θ β m m :=
    layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le hβ₀ hβ₁ m m
  have hc1 : layerFactorPlus R.θ β m m ≤ 1 :=
    (layerFactorPlus_le_layerFactor hβ₀ hβ₁ R.θ_lt_one.le m m).trans (by simp)
  -- the bounds at the scale `m` and at the scale `j`
  have e₀ : t * (layerFactorPlus R.θ β m m * R.ρ₀ m) ≤ R.θ * layerFactor β j j * R.ρ₀ j := by
    rw [layerFactor_self, mul_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R.ρ₀_pos m).le hc1) ht0).trans h₀
  have e₁ : t * (layerFactorPlus R.θ β m m * R.ρ₁ m) ≤ R.θ * layerFactor β j j * R.ρ₁ j := by
    rw [layerFactor_self, mul_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R.ρ₁_pos m).le hc1) ht0).trans h₁
  have hρ₀ : 0 ≤ layerFactorPlus R.θ β m m * R.ρ₀ m := mul_nonneg hc0 (R.ρ₀_pos m).le
  have hρ₁ : 0 ≤ layerFactorPlus R.θ β m m * R.ρ₁ m := mul_nonneg hc0 (R.ρ₁_pos m).le
  -- the layers: only the top one, which is `X` at both scales
  have hlay : ∀ n ≤ j, ∀ x, x ∈ layerOf Ω j X n → n = j ∧ x ∈ layerOf Ω m X m := by
    intro n hn x hx
    rcases hn.lt_or_eq with hn | rfl
    · rw [hXj.layerOf_eq_empty hΩ hn] at hx
      exact absurd hx (Finset.notMem_empty _)
    · rw [hXj.layerOf_self] at hx
      exact ⟨rfl, by rw [hX.layerOf_self]; exact hx⟩
  have hsq : C.spacing 0 / C.spacing m = t * (C.spacing 0 / C.spacing j) := by
    rw [ht, div_mul_div_comm, mul_comm (C.spacing j), mul_div_mul_right _ _ (C.spacing_pos j).ne']
  refine
    { eq := h.eq
      forms := h.forms
      J_mem := h.J_mem
      plaq_le := fun n hn x μ ν hμν hp hx ↦ ?_
      plaq_pair_le := fun n hn x μ ν hμν hp hx ↦ ?_
      size := fun n hn ↦ ?_
      box_class := fun n hn B hB ↦ ?_
      box_top := fun B hB hΩB ↦ ?_
      form_mem := h.form_mem
      form_le := fun n hn b hb hx ↦ ?_
      grad_le := fun n hn x hx μ ν hp ↦ ?_ }
  · -- the cubes of the classes of the lower indices do not meet `X`
    refine HasGaugeOn.of_eq_empty (Set.eq_empty_of_forall_notMem fun z ⟨hz, hzX⟩ ↦ ?_)
    obtain ⟨⟨-, -, -, hside⟩, -, w, hw, hwΩ⟩ := hB
    have hpow : C.L ^ (C.eM + n) ≤ C.M * C.L ^ j := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn.le)
    have hwj : ofs 0 w ∈ Ω j := hXj (ofs 0 z) hzX (ofs 0 w) <| dinf_ofs_le fun ν ↦ by
      obtain ⟨h₁, h₂⟩ := hz ν
      obtain ⟨h₃, h₄⟩ := hw ν
      have hl := B.len_le_side ν
      have : ((B.len ν : ℕ) : ℤ) ≤ ((20 * C.M * C.L ^ j : ℕ) : ℤ) := by
        exact_mod_cast (hl.trans hside).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow)
      rw [abs_le]
      constructor <;> linarith
    exact (Finset.mem_sdiff.1 hwΩ).2 (hΩ (by omega : n + 1 ≤ j) hwj)
  · -- the gauges on the cubes of `π_j`: those on a cube of side `10 M a_m` around them
    by_cases hD : {z | z ∈ B.sites ∧ ofs 0 z ∈ X} = ∅
    · exact HasGaugeOn.of_eq_empty hD
    obtain ⟨z₀, hz₀B, hz₀X⟩ := Set.nonempty_iff_ne_empty.2 hD
    have hσ : 0 < C.L ^ (C.eM + m) := pow_pos C.L_pos _
    have h3 : 3 * C.L ^ (C.eM + j) ≤ C.L ^ (C.eM + m) := by
      calc 3 * C.L ^ (C.eM + j) ≤ C.L * C.L ^ (C.eM + j) :=
            Nat.mul_le_mul_right _ C.three_le_L
        _ = C.L ^ (C.eM + j + 1) := by ring
        _ ≤ C.L ^ (C.eM + m) := Nat.pow_le_pow_right C.L_pos (by omega)
    have hBs : B.side + C.L ^ (C.eM + m) ≤ 10 * C.L ^ (C.eM + m) := by
      have := hB.2.2.2
      omega
    obtain ⟨B', hB', hside', hsub, hdist⟩ := B.exists_isSizedCube_superset hσ hBs
    have hΩB' : ∀ w ∈ B'.sites, ofs 0 w ∈ Ω m := fun w hw ↦
      hX (ofs 0 z₀) hz₀X (ofs 0 w) <| dinf_ofs_le fun ν ↦ by
        have h1 := hdist w hw z₀ hz₀B ν
        have h2 : ((10 * C.L ^ (C.eM + m) : ℕ) : ℤ) ≤ ((20 * C.M * C.L ^ m : ℕ) : ℤ) := by
          have : C.L ^ (C.eM + m) = C.M * C.L ^ m := by rw [pow_add]; rfl
          exact_mod_cast (by rw [this]; ring_nf; omega)
        rw [abs_sub_comm]
        push_cast at h1 h2 ⊢
        linarith
    have hbox0 : 0 ≤ (B'.side : ℝ) * C.spacing 0 / C.spacing m * Br * (R.plusBounds β m).box m :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (C.spacing_pos 0).le)
        (C.spacing_pos m).le) hBr) (mul_nonneg zero_le_one (R.ρ₀_pos m).le)
    have hg := (h.box_top B' hB' hΩB').mono (D' := {z | z ∈ B.sites ∧ ofs 0 z ∈ X})
      fun z hz ↦ ⟨hsub hz.1, hz.2⟩
    refine (hg.of_scale_le (C.spacing_pos m) (C.spacing_pos j).le (C.spacing_monotone hjm.le)
      hbox0).mono_const ?_
    have key₁ : (B'.side : ℝ) * C.spacing 0 / C.spacing m = 10 * (C.L : ℝ) ^ C.eM := by
      rw [hside', mul_div_assoc]
      push_cast
      rw [mul_assoc, C.cast_pow_mul_spacing_div]
    have key₂ : 10 * (C.L : ℝ) ^ C.eM ≤ (B.side : ℝ) * C.spacing 0 / C.spacing j := by
      rw [mul_div_assoc, ← C.cast_pow_mul_spacing_div j, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB.2.2.1)
        (div_nonneg (C.spacing_pos 0).le (C.spacing_pos j).le)
    change t * ((B'.side : ℝ) * C.spacing 0 / C.spacing m * Br * (1 * R.ρ₀ m)) ≤
      (B.side : ℝ) * C.spacing 0 / C.spacing j * Br * (R.θ * R.ρ₀ j)
    rw [key₁]
    have hL : 0 ≤ 10 * (C.L : ℝ) ^ C.eM := by positivity
    calc t * (10 * (C.L : ℝ) ^ C.eM * Br * (1 * R.ρ₀ m))
        = 10 * (C.L : ℝ) ^ C.eM * Br * (t * R.ρ₀ m) := by ring
      _ ≤ 10 * (C.L : ℝ) ^ C.eM * Br * (R.θ * R.ρ₀ j) :=
          mul_le_mul_of_nonneg_left h₀ (mul_nonneg hL hBr)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key₂ hBr)
          (mul_nonneg R.θ_pos.le (R.ρ₀_pos j).le)
  · obtain ⟨rfl, hx'⟩ := hlay n hn x hx
    refine (h.plaq_le m le_rfl x μ ν hμν hp hx').trans ?_
    rw [hsq, mul_pow]
    exact deep_aux hρ₀ ht0 ht1 (sq_nonneg _) e₀
  · obtain ⟨rfl, hx'⟩ := hlay n hn x hx
    refine (h.plaq_pair_le m le_rfl x μ ν hμν hp hx').trans ?_
    rw [hsq, mul_pow]
    exact deep_aux hρ₀ ht0 ht1 (sq_nonneg _) e₀
  · rcases hn.lt_or_eq with hn | rfl
    · rw [hXj.layerOf_eq_empty hΩ hn]
      exact F.isOfSizeOn_empty _ _ _ _ _
    · have hs := (h.size m le_rfl).of_scale_le hjm.le
        (div_nonneg hρ₀ (zero_le_one.trans R.one_le_CJ)) hβd
      refine (hs.mono subset_rfl (by rw [hXj.layerOf_self, hX.layerOf_self])).mono_const ?_
      change t ^ 2 * (layerFactorPlus R.θ β m m * R.ρ₀ m / R.CJ) ≤
        R.θ * layerFactor β n n * R.ρ₀ n / R.CJ
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans R.one_le_CJ)
      have := deep_aux hρ₀ ht0 ht1 zero_le_one e₀
      simpa [mul_comm] using this
  · obtain ⟨rfl, hx'⟩ := hlay n hn b.2 hx
    change C.spacing n * ‖A' b.1 b.2‖ ≤ R.θ * layerFactor β n n * R.ρ₁ n
    calc C.spacing n * ‖A' b.1 b.2‖ = t * (C.spacing m * ‖A' b.1 b.2‖) := by
          rw [ht]; field_simp; rw [mul_div_cancel_right₀ _ (C.spacing_pos m).ne']
      _ ≤ t * (layerFactorPlus R.θ β m m * R.ρ₁ m) :=
          mul_le_mul_of_nonneg_left (h.form_le m le_rfl b hb hx') ht0
      _ ≤ _ := e₁
  · obtain ⟨rfl, hx'⟩ := hlay n hn x hx
    change C.spacing n ^ 2 * ‖_‖ ≤ R.θ * layerFactor β n n * R.ρ₁ n
    have hg := h.grad_le m le_rfl x hx' μ ν hp
    have e : C.spacing n ^ 2 = t ^ 2 * C.spacing m ^ 2 := by
      rw [ht, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (C.spacing_pos m).ne')]
    rw [e, mul_assoc]
    have := deep_aux hρ₁ ht0 ht1 zero_le_one e₁
    simp only [mul_one] at this
    calc t ^ 2 * (C.spacing m ^ 2 * ‖_‖) ≤ t ^ 2 * (layerFactorPlus R.θ β m m * R.ρ₁ m) :=
          mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ ≤ _ := by linarith

end Deep

/-! ### `prop:deep-membership` -/

section Membership

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The explicit conditions read the second entry at the interior bonds only**: a pair which
agrees with a pair with the explicit conditions in the first entry and in the second entry at the
interior bonds (`PairOn.EqOnInterior`), and whose second entry has its values in `𝔤^c`, satisfies
them with the same representative. -/
theorem IsLayerPairRep.congr_pair {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
    {bd : LayerBounds} {X : Finset (Site C.size)} {q q' : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hq : q'.EqOnInterior q)
    (hJm : ∀ b, q'.J b ∈ G.lieC) :
    IsLayerPairRep C G βd Br Ω j bd q' U A' F := by
  have hc : q'.toConfig = q.toConfig := by
    funext μ x
    simp only [PairOn.toConfig, hq.1]
  exact
    { h with
      eq := fun b ↦ (congrFun hq.1 b).trans (h.eq b)
      forms := { h.forms with eq := fun b hb ↦ (hq.2 _ hb).trans (h.forms.eq b hb) }
      J_mem := hJm
      plaq_pair_le := by rw [hc]; exact h.plaq_pair_le }

/-- **The configuration `𝐔 = e^{iaA'}U` has its values in `G^c`** (Core, `def:pair-space`,
`def:evaluation-pairs`), for `A'` with values in `𝔤^c` on the bonds of `X`, a gauge field `U`, and
`G ⊂ G^c`; it is `1` off the bonds of `X` (`PairOn.toConfig_mem`). -/
theorem PairOn.toConfig_mem_complexified_of_eq {n : ℕ} [NeZero n] {X : Finset (Site n)}
    {q : PairOn N X} {U : SupportField G X} {A' : Form1 N n} {a : ℝ} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified)
    (heq : ∀ b, q.U b = expU ((I * a) • A' b.1.1 b.1.2) * (U b : GLN))
    (hA : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    q.toConfig μ x ∈ G.complexified :=
  PairOn.toConfig_mem (fun b ↦ heq b ▸ G.complexified.mul_mem
    (expU_I_mul_smul_mem_complexified hG _ (hA _ b.2)) (hComplex (U b).2)) μ x

/-- **The configuration of a pair with the explicit conditions has its values in `G^c`**, for
`G ⊂ G^c` (`def:evaluation-pairs`: `𝐔 = e^{ia₀A'}U` with `A'` in `𝔤^c`), as for a compact connected
group (`GaugeGroup.carrier_le_complexified`). -/
theorem IsLayerPairRep.toConfig_mem_complexified {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)}
    {j : ℕ} {bd : LayerBounds} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} {F : SecondEntryForms N C.size} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    (μ : Fin 4) (x : Site C.size) : q.toConfig μ x ∈ G.complexified :=
  PairOn.toConfig_mem_complexified_of_eq hG hComplex h.eq h.form_mem μ x

/-- **The configuration of a complex pair has its values in `G^c`**, as it is continued by `1`. -/
theorem PairOn.MemComplexified.toConfig_mem {n : ℕ} [NeZero n] {X : Finset (Site n)}
    {q : PairOn N X} (hq : q.MemComplexified G) (μ : Fin 4) (x : Site n) :
    q.toConfig μ x ∈ G.complexified :=
  PairOn.toConfig_mem (fun b ↦ (hq b).1) μ x

/-- **A pair with the explicit conditions is complex**, for `G ⊂ G^c` (`def:evaluation-pairs`:
`𝐔 = e^{ia₀A'}U` with `A'` in `𝔤^c`, and `𝐉` in `𝔤^c`), as for a compact connected group
(`GaugeGroup.carrier_le_complexified`). -/
theorem HasExplicitConditions.memComplexified [NeZero N] {P : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {bd : LayerBounds} {j : ℕ} {X : Finset (Site C.size)}
    {q : PairOn N X} {U : SupportField G X} (h : HasExplicitConditions P Ω bd j q U)
    (hComplex : G.carrier ≤ G.complexified) : q.MemComplexified G :=
  let ⟨_, _, hA⟩ := h
  fun b ↦ ⟨PairOn.toConfig_of_mem q b.2 ▸
    hA.toConfig_mem_complexified P.setting.hG hComplex _ _, hA.J_mem _⟩

/-- **The roots of the third form restrict to roots** on the subsets at the lower scales: they are
restrictions of pairs of the sets `𝔈_{m'}(Y; ρ)`, `m' ≥ m ≥ j`. -/
theorem EvaluationRoots.chainRestrict_restrict (ρ : EvaluationRoots C G) :
    IsRestrictClosed ρ.chainRestrict := by
  intro j m X Y hXY p hjm hp
  obtain ⟨m', Y', hYY', q', U', hm', hq', rfl⟩ := hp
  exact ⟨m', Y', hXY.trans hYY', q', U', hjm.trans hm', hq',
    by rw [PairOn.restrict_restrict, SupportField.restrict_restrict_extend hXY]⟩

/-- **The restriction of the explicit conditions to a finer scale** (`lem:deep-restriction` with
the restriction to a subset): a pair with the explicit conditions with the radii `ρ⁺` at the scale
`m ≤ k` on an interior domain `Y` restricts to a pair with those with the radii `θρ` at every scale
`j < m` with `eq:deep-restriction`, on every `X ⊆ Y`, with the restricted gauge field. -/
theorem HasExplicitConditions.deepRestrict [NeZero N] {P : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {R : EvaluationRadii} {j m : ℕ} {X Y : Finset (Site C.size)}
    {q : PairOn N Y} {U : SupportField G Y}
    (h : HasExplicitConditions P Ω (R.plusBounds P.β m) m q U) (hXY : X ⊆ Y) (hm : m ≤ C.k)
    (hY : IsInteriorDomain C Ω m Y) (hΩ : Antitone Ω) (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j) :
    HasExplicitConditions P Ω (R.scaledBounds P.β j) j (q.restrict hXY)
      (SupportField.restrict X (U.extend 1)) :=
  let ⟨A', F, hA⟩ := h
  ⟨A', F, (hA.restrict hXY hm).deepRestrict P.β_pos.le P.β_lt_one.le P.βd_pos.le P.Br_nonneg hΩ
    hjm (hY.mono hXY) h₀ h₁⟩

/-- The configurations of the gauge field of a base restricted to `Y` and to `X ⊆ Y` agree on the
bonds of `X` (from `SupportField.eqOnBondsIn_toConfig_extend_restrict`). -/
theorem SupportField.eqOnBondsIn_toConfig_extend_restrict_of_subset
    {X Y Z : Finset (Site C.size)} (hXY : X ⊆ Y) (U : SupportField G Z) :
    EqOnBondsIn X ((SupportField.restrict Y (U.extend 1)).extend 1).toConfig
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig :=
  ((SupportField.eqOnBondsIn_toConfig_extend_restrict Y _ 1).mono hXY).trans
    (SupportField.eqOnBondsIn_toConfig_extend_restrict X _ 1).symm

/-- **The restriction of a pair with a free field is a pair with a free field** over the
restriction (Core, the proof of `prop:deep-membership`, "Pairs with a free field"): the field
and the second entry keep their sizes on a subset, with the restricted gauge field of the base. -/
theorem PairOn.IsFreeFieldPair.restrict_of_subset {βd ρ γ : ℝ} {i : ℕ}
    {X Y X' : Finset (Site C.size)} (hXY : X ⊆ Y) (hYX' : Y ⊆ X') {q' : PairOn N X'}
    {U' : SupportField G X'} {q : PairOn N Y} {A : Form1 N C.size}
    (hf : (q'.restrict hYX').IsFreeFieldPair C G βd ρ γ i (SupportField.restrict Y (U'.extend 1)) q
      A) (hik : i ≤ C.k) :
    (q'.restrict (hXY.trans hYX')).IsFreeFieldPair C G βd ρ γ i
      (SupportField.restrict X (U'.extend 1)) (q.restrict hXY) A :=
  have hU := SupportField.eqOnBondsIn_toConfig_extend_restrict_of_subset hXY U'
  ⟨fun b ↦ hf.U_eq ⟨b.1, bondsIn_mono hXY b.2⟩, fun b hb ↦ hf.A_mem b (bondsIn_mono hXY hb),
    (hf.field_size.mono hXY).congr hU, fun _ ↦ hf.J_mem _, (hf.size.restrict hXY).congr hU hik⟩

/-- **The moved pair over the restriction** (Core, the proof of `prop:deep-membership`, "Moved
pairs"): if `q` is the move of the restriction to `Y` of a complex pair `q'` by `𝐀` and `ψ'`,
then the move of its restriction to `X ⊆ Y` by the same field and function is a move with the
restricted gauge field of the base; it agrees with the restriction of `q` in the first entry, and
in the second entry at the interior bonds of `X` (`PairOn.EqOnInterior`), and satisfies the
explicit conditions which the restriction of `q` satisfies. -/
theorem PairOn.IsMoveBy.restrict_of_subset [NeZero N] {P : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {bd : LayerBounds} {ρ : ℝ} {i j : ℕ}
    {X Y X' : Finset (Site C.size)} (hXY : X ⊆ Y) (hYX' : Y ⊆ X') {q' : PairOn N X'}
    {U' : SupportField G X'} {q : PairOn N Y} {A : Form1 N C.size} {ψ : Form0 N C.size}
    (hmv : (q'.restrict hYX').IsMoveBy C P.setting.hG P.βd ρ i
      (SupportField.restrict Y (U'.extend 1)) q A ψ)
    (hq' : q'.MemComplexified G) (hik : i ≤ C.k)
    (E : HasExplicitConditions P Ω bd j (q.restrict hXY) (SupportField.restrict X (U'.extend 1))) :
    (q'.restrict (hXY.trans hYX')).IsMoveBy C P.setting.hG P.βd ρ i
        (SupportField.restrict X (U'.extend 1))
        ((q'.restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG A ψ) A ψ ∧
      HasExplicitConditions P Ω bd j
        ((q'.restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG A ψ)
        (SupportField.restrict X (U'.extend 1)) ∧
      ((q'.restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG A ψ).EqOnInterior
        (q.restrict hXY) := by
  set q'' := (q'.restrict (hXY.trans hYX')).move (C.spacing 0) P.setting.hG A ψ
  have hq : q''.EqOnInterior (q.restrict hXY) :=
    ⟨funext fun b ↦ by rw [hmv.eq, PairOn.restrict_move_U, PairOn.restrict_restrict],
      fun b hb ↦ by rw [hmv.eq, PairOn.restrict_move_J _ _ _ _ _ hb, PairOn.restrict_restrict]⟩
  have hr := hq'.restrict (hXY.trans hYX')
  have hJm : ∀ b, q''.J b ∈ G.lieC :=
    PairOn.move_J_mem P.setting.hG (fun b ↦ (hr b).2) hr.toConfig_mem hmv.A_mem hmv.ψ_mem
  obtain ⟨A₁, F₁, hE₁⟩ := E
  exact ⟨⟨hmv.A_mem, hmv.ψ_mem, (hmv.size.mono hXY).congr
    (SupportField.eqOnBondsIn_toConfig_extend_restrict_of_subset hXY U') hik, rfl⟩,
    ⟨A₁, F₁, hE₁.congr_pair hq hJm⟩, hq⟩

/-- **`prop:deep-membership`: the restriction of a pair of `𝔈°_m(X̂; ρ̄)` to a finer scale is a pair
of `𝔈°_j(X; θρ̄)`** (Core `prop:deep-membership`, with `lem:deep-restriction`), for radii with
`eq:deep-restriction` and `G ⊂ G^c`: the restriction to an admissible domain `X ⊆ X̂` of a
pair `q` of `𝔈°_m(X̂; ρ̄)` with the gauge field `U` of its base agrees with a pair of
`𝔈°_j(X; θρ̄)` with the restricted gauge field, in the first entry, and in the second entry at the
interior bonds of `X` (`PairOn.EqOnInterior`).

By induction on the formation, with the same formations and scales (`i ≥ m > j`): the explicit
conditions restrict (`HasExplicitConditions.deepRestrict`), the roots restrict to roots
(`EvaluationRoots.minimiser_restrict`, `EvaluationRoots.chainRestrict_restrict`), a pair with a free
field restricts to a pair with a free field over the restriction, a moved pair agrees with the
moved pair over the restriction at the interior bonds (`PairOn.restrict_move_J`), and the
restriction commutes with the `G`-transforms.

The hypothesis `G ⊂ G^c` holds for a compact connected group, the Core's standing assumption
(`G = SU(N)`; `GaugeGroup.carrier_le_complexified`), as in `exists_spaceStability_ii`: the second
entry of a moved pair over the restriction has its values in `𝔤^c` also at the bonds which are not
interior (`PairOn.move_J_mem`), since the configuration has its values in `G^c ⊇ G`.  The Core
does not need `1 ≤ j`. -/
theorem IsEvaluationPair.exists_restrict [NeZero N] {P : PairSpaceParams N C G}
    {Ω : ℕ → Finset (Site C.size)} {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii}
    {ρ : EvaluationRoots C G} (hComplex : G.carrier ≤ G.complexified) (hΩ : Antitone Ω) {j m : ℕ}
    (hjm : j < m)
    (h₀ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j)
    (h₁ : ((C.L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j)
    {X Y : Finset (Site C.size)} (hXY : X ⊆ Y) (hXD : X ∈ D j) {q : PairOn N Y}
    {U : SupportField G Y} (h : IsEvaluationPair P Ω D R ρ m Y q U) :
    ∃ q' : PairOn N X,
      IsEvaluationPair P Ω D R ρ j X q' (SupportField.restrict X (U.extend 1)) ∧
      HasExplicitConditions P Ω (R.scaledBounds P.β j) j q'
        (SupportField.restrict X (U.extend 1)) ∧
      q'.EqOnInterior (q.restrict hXY) := by
  have hXint : IsInteriorDomain C Ω j X := (h.isInteriorDomain.mono hXY).anti hΩ hjm.le
  have hjk : j ≤ C.k := hjm.le.trans h.le_k
  induction h with
  | trivial hYD hY hk =>
    refine ⟨PairOn.trivial, ?_, ?_, .refl _⟩ <;>
      rw [SupportField.restrict_extend_one]
    · exact .trivial hXD hXint hjk
    · exact ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
  | minimiser hYD hY hk hr hE =>
    have E := hE.deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .minimiser hXD hXint hjk (ρ.minimiser_restrict hXY hjm.le hr)
      E.plusBounds_of_scaledBounds, E, .refl _⟩
  | chainRoot hYD hY hk hr hE =>
    have E := hE.deepRestrict hXY hk hY hΩ hjm h₀ h₁
    exact ⟨_, .chainRoot hXD hXint hjk (ρ.chainRestrict_restrict hXY hjm.le hr)
      E.plusBounds_of_scaledBounds, E, .refl _⟩
  | @move m i Y X' q' U' q hij hYX' hYD hY h' hm hE _ =>
    have hik : i ≤ C.k := by have := h'.le_k; omega
    have E := hE.deepRestrict hXY (hij.trans hik) hY hΩ hjm h₀ h₁
    rw [SupportField.restrict_restrict_extend hXY] at E ⊢
    obtain ⟨A, ψ, hmv⟩ := hm
    obtain ⟨hmv', E'', hq⟩ :=
      hmv.restrict_of_subset hXY hYX'
        (h'.hasExplicitConditions.memComplexified hComplex) hik E
    exact ⟨_, .move (hjm.le.trans hij) (hXY.trans hYX') hXD hXint h' ⟨A, ψ, hmv'⟩
      E''.plusBounds_of_scaledBounds, E'', hq⟩
  | @freeField m i Y X' q' U' q A hij hYX' hYD hY h' hr hf hE _ =>
    have hik : i ≤ C.k := h'.le_k
    have E := hE.deepRestrict hXY (hij.trans hik) hY hΩ hjm h₀ h₁
    rw [SupportField.restrict_restrict_extend hXY] at E ⊢
    exact ⟨q.restrict hXY, .freeField A (hjm.le.trans hij) (hXY.trans hYX') hXD hXint h' hr
      (hf.restrict_of_subset hXY hYX' hik) E.plusBounds_of_scaledBounds, E, .refl _⟩
  | @gauge m Y q U h u ih =>
    obtain ⟨q₀, h₀', E, hq⟩ := ih hjm h₀ h₁ hXY
    rw [SupportField.restrict_gauge_extend hXY]
    exact ⟨q₀.gauge fun x ↦ (u x : GLN), h₀'.gauge u, E.gauge hjk u, hq.gauge _⟩

end Membership

end WilsonLoop

end CoreLean

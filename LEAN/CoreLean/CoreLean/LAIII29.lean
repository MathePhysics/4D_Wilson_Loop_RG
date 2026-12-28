module

public import CoreLean.LAKBounds
public import CoreLean.ScalePartitionIV
public import CoreLean.GridDG29
public import CoreLean.LAIII16
public import CoreLean.LAConsZero

@[expose] public section

/-! # `prop:localised-action`(iii): the bound of a constituent of the second kind at the background

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds", the action terms: "The
plaquettes of the configuration of `q` on `X'` are at most `α(a₀/a_j)²` with `α = L²B₃ε₁` at the background, by
`eq:plaquette-regular` for the index `j − 1`. An index `□` whose function does not vanish at a site of `X' ⊂ Ω_{j−1}`
has `s_□ ⩾ Ma_{max{j−3, 0}} ⩾ a_j`, by the argument of Lemma `lem:term-geometry`(v) and `M ⩾ L³`, so that
`|∂_μζ_□| ⩽ 120/s_□ ⩽ 2^{14}/a_j` by `eq:partition-lipschitz`. So the hypotheses of Lemma `lem:direct-action` hold with
these numbers, `h'` in the place of `h`, `w = φ_j`, and `c_ζ = 2^{14}`."

* `side_pair_le`: an index `□` with `ζ_□ ≠ 0` at a point of `Ω_{j−1}`, `j ⩾ 1`, has `a_j ⩽ s_□` when `M ⩾ L³`: by
  `scale_partition_iii`, the point lies outside `Ω_{m+3}` for the cube of `π_m` of the index (outside `Ω₂` for the
  index `∅`), so that `j ⩽ m + 3` and `a_j ⩽ L³a_m ⩽ Ma_m = s_□`.
* `KAction_bound_loc`: for an action term `(j, z)` of the old terms and a configuration `U` whose transports along the
  bonds of `X'` are at most `2` and whose plaquettes on `X'` are at most `L²α(a₀/a_j)²`, the bound below.
* `KAction_bound_bg`: for an action term `(j, z)` of the old terms, a configuration `U` regular with the constant `α`
  (`eq:plaquette-regular`), and a field `𝓗` with `a_j‖𝓗(y)‖, a_j²‖∇_U𝓗(y)‖ ⩽ h` at the sites `y` of `X'`,
  `|𝖪_{((j,z),□)}(𝓗)| ⩽ |β|·28800√N(2 + c_ζ)(L²α + (2 + c_ζ)h)h` (`KAction_bound`), with the constant `c_ζ` of
  `scale_partition_iv`: the sites of `X'` lie in `Ω_{j−1}` (`cubeX_sub_omega`), where the plaquettes are at most
  `α(a₀/a_{j−1})² = L²α(a₀/a_j)²`; the first differences of `ζ_□` are at most `c_ζa₀/s_□ ⩽ c_ζa₀/a_j` when `ζ_□` does
  not vanish on `X'` (`side_pair_le`), and `𝖪 = 0` otherwise (`KAction_eq_zero_of_zeta`). The constant `c_ζ` is that
  of the formalised partition, in the place of the core's `2^{14}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`a_j ⩽ s_□` for an index whose function does not vanish at a point of `Ω_{j−1}`** (see the module
documentation). -/
theorem side_pair_le {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hML : S.L ^ 3 ≤ S.L ^ S.mM) {j : ℕ} (hj1 : 1 ≤ j) (i : GIdx S n) {y : Tor (ellT S.L S.mT)}
    (hy : y ∈ S.Ω (j - 1)) (hζ : seqZeta S n i y ≠ 0) : sp S.L S.k j ≤ seqSide S n i := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := a0_pos S
  have hMr : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
  -- `a_j ⩽ L³a_m ⩽ Ma_m` for `j ⩽ m + 3`
  have key : ∀ m : ℕ, j ≤ m + 3 → sp S.L S.k j ≤ stepSide S m := fun m hjm => by
    unfold stepSide
    rw [WalkFamilies.sp_eq_a0 j, WalkFamilies.sp_eq_a0 m]
    have h1 : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ (3 + m) := pow_le_pow_right₀ hL1 (by omega)
    have h2 : (S.L : ℝ) ^ (3 + m) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ m := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hMr (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) ha0.le
    rw [mul_assoc] at h3
    exact h3
  rcases i with _ | ⟨m, k⟩
  · obtain ⟨-, hnot⟩ := scale_partition_iii_empty hn hR hΩ hζ
    have hj : j ≤ 0 + 3 := by
      by_contra hlt
      exact hnot (S.Ω_anti (by omega) hy)
    exact key 0 hj
  · obtain ⟨-, -, -, hnot⟩ := scale_partition_iii hn hR hΩ m k hζ
    have hj : j ≤ (m : ℕ) + 3 := by
      by_contra hlt
      exact hnot (S.Ω_anti (by omega) hy)
    exact key m hj

/-- **The bound of a constituent of the second kind from the transports and the plaquettes on `X'`**: for an action
term `(j, z)` of the old terms, a configuration `U` whose transports along the bonds of `X'` are at most `2` and whose
plaquettes on `X'` are at most `L²α(a₀/a_j)²`, and a field `𝓗` with `a_j‖𝓗(y)‖, a_j²‖∇_U𝓗(y)‖ ⩽ h` at the sites `y` of
`X'`, `|𝖪_{((j,z),□)}(𝓗)| ⩽ |β|·28800√N(2 + c_ζ)(L²α + (2 + c_ζ)h)h` (`KAction_bound`), with the constant `c_ζ` of
`scale_partition_iv` (see the module documentation). -/
theorem KAction_bound_loc : ∃ cζ : ℝ, 0 < cζ ∧
    ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 3 ≤ S.L ^ S.mM →
    ∀ (D : OldTermData S n) (j : ℕ) (z : Site (SequenceAverages.N0 S)), (OldTerm.pair j z).Mem D →
    ∀ (β : ℝ) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      (∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
        ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖) →
      (∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
        hs (((plaq U μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          (S.L : ℝ) ^ 2 * α * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2) → 0 ≤ α →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (h : ℝ), 0 ≤ h →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 → (2 + cζ) * h ≤ 1 / 512 →
      (∀ y ∈ DirectAction.cubeX S.L j z, sp S.L S.k j * ‖fun μ => H μ y‖ ≤ h ∧
        sp S.L S.k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (aC S) U ι.1 (H ι.2) y‖ ≤ h) →
      ‖KAction β (D.φ j) j z i U H‖ ≤
        |β| * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * h) * h) := by
  obtain ⟨cζ, hcζ, hIV⟩ := scale_partition_iv
  refine ⟨cζ, hcζ, fun S n hn hR hΩ hML D j z hτ β i U α hAdX hPX hα H h hh hsm hρ hH => ?_⟩
  have hj1 : 1 ≤ j := hτ.1
  have ha0 := a0_pos S
  have hML2 : S.L ^ 2 ≤ S.L ^ S.mM :=
    le_trans (Nat.pow_le_pow_right S.Lpos (by norm_num)) hML
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hsub : ∀ y ∈ DirectAction.cubeX S.L j z, S.ef y ∈ S.Ω (j - 1) := fun y hy =>
    cubeX_sub_omega S hn hR hML2 D hτ hy
  have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have hR0 : 0 ≤ |β| * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * h) * h) := by
    have : 0 ≤ (S.L : ℝ) ^ 2 * α := mul_nonneg (by positivity) hα
    have : 0 ≤ (2 + cζ) * h := mul_nonneg (by linarith only [hcζ]) hh
    have : 0 ≤ 2 + cζ := by linarith only [hcζ]
    positivity
  -- `𝖪 = 0` when `ζ_□` vanishes on `X'`
  by_cases hlive : ∃ y ∈ DirectAction.cubeX S.L j z, zetaSite i y ≠ 0
  swap
  · push Not at hlive
    rw [KAction_eq_zero_of_zeta β (D.φ j) j z i U hlive H, norm_zero]
    exact hR0
  obtain ⟨y₀, hy₀, hζ₀⟩ := hlive
  have hside : sp S.L S.k j ≤ seqSide S n i := side_pair_le hn hR hΩ hML hj1 i (hsub y₀ hy₀) hζ₀
  have hspos := Lattices.sp_pos (k := S.k) S.Lpos j
  have h6 : 6 ≤ S.L ^ 2 := by
    have h3 := S.three_le_L
    calc 6 ≤ 3 * 3 := by norm_num
      _ ≤ S.L * S.L := Nat.mul_le_mul h3 h3
      _ = S.L ^ 2 := (sq S.L).symm
  obtain ⟨-, b2, -⟩ := hIV S n (by omega) (h6.trans hML2) i
  refine KAction_bound hN1 β z (fun y _ => D.φ_mem j y) i U H hh (le_of_lt hcζ) (mul_nonneg (by positivity) hα)
    hsm hρ hAdX hPX (fun μ y hy _ => ?_) (fun μ ν y hP => ?_)
    (fun y _ => (scale_partition_i (S := S) (by omega) (S.ef y)).2.1 i) (fun μ y _ _ => ?_)
  · -- the values of `𝓗` on the bonds of `X'`
    have h1 := (hH y hy).1
    rw [hspj] at h1
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => H μ y) μ) (by positivity)).trans h1
  · -- the covariant differences of `𝓗` on the plaquettes of `X'`
    have h2 := (hH y hP.1).2
    rw [hspj] at h2
    have e : MovedPlaquette.Dcov U H (a0 S) μ ν y = Dfw (aC S) U μ (H ν) y := rfl
    rw [e]
    exact (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun ι : Fin 4 × Fin 4 => Dfw (aC S) U ι.1 (H ι.2) y) (μ, ν)) (by positivity)).trans h2
  · -- the first differences of `ζ_□`: `|Δ_μζ_□| ⩽ c_ζa₀/s_□ ⩽ c_ζa₀/a_j`
    have hb := b2 y μ
    rw [abs_mul, abs_inv, abs_of_pos ha0, inv_mul_le_iff₀ ha0] at hb
    have hs0 : 0 < seqSide S n i := hspos.trans_le hside
    have hle : cζ / seqSide S n i ≤ cζ / sp S.L S.k j := div_le_div_of_nonneg_left hcζ.le hspos hside
    calc |zetaSite i (y + unit _ μ) - zetaSite i y| ≤ a0 S * (cζ / seqSide S n i) := hb
      _ ≤ a0 S * (cζ / sp S.L S.k j) := mul_le_mul_of_nonneg_left hle ha0.le
      _ = cζ * a0 S / ((S.L : ℝ) ^ j * a0 S) := by rw [hspj]; ring

/-- **The bound of a constituent of the second kind at the background** (see the module documentation). -/
theorem KAction_bound_bg {G : GaugeGroup N} (hG : G.LieInput) : ∃ cζ : ℝ, 0 < cζ ∧
    ∀ (S : SeqDom) (n : ℕ), n + 1 ≤ S.k → 27 ≤ S.R → S.Ω (n + 2) = ∅ → S.L ^ 3 ≤ S.L ^ S.mM →
    ∀ (D : OldTermData S n) (j : ℕ) (z : Site (SequenceAverages.N0 S)), (OldTerm.pair j z).Mem D →
    ∀ (β : ℝ) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) (α : ℝ) {W : Set (Site (SequenceAverages.N0 S))},
      SupportNear S W → RegularOn S hG W U α → 0 ≤ α →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (h : ℝ), 0 ≤ h →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 → (2 + cζ) * h ≤ 1 / 512 →
      (∀ y ∈ DirectAction.cubeX S.L j z, sp S.L S.k j * ‖fun μ => H μ y‖ ≤ h ∧
        sp S.L S.k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (aC S) U ι.1 (H ι.2) y‖ ≤ h) →
      ‖KAction β (D.φ j) j z i U H‖ ≤
        |β| * (28800 * Real.sqrt N * (2 + cζ) * ((S.L : ℝ) ^ 2 * α + (2 + cζ) * h) * h) := by
  obtain ⟨cζ, hcζ, hloc⟩ := KAction_bound_loc (N := N)
  refine ⟨cζ, hcζ, fun S n hn hR hΩ hML D j z hτ β i U α W hW hreg hα H h hh hsm hρ hH => ?_⟩
  have hj1 : 1 ≤ j := hτ.1
  have hjk : j ≤ S.k := by obtain ⟨-, h2, -⟩ := hτ; omega
  have hML2 : S.L ^ 2 ≤ S.L ^ S.mM :=
    le_trans (Nat.pow_le_pow_right S.Lpos (by norm_num)) hML
  have hsub : ∀ y ∈ DirectAction.cubeX S.L j z, S.ef y ∈ S.Ω (j - 1) := fun y hy =>
    cubeX_sub_omega S hn hR hML2 D hτ hy
  have hsubW : ∀ y ∈ DirectAction.cubeX S.L j z, y ∈ W := fun y hy => cubeX_sub_support S hn hR hML2 hW D hτ hy
  refine hloc S n hn hR hΩ hML D j z hτ β i U α (fun μ y _ _ Z => ?_) (fun μ ν y hμν hP => ?_) hα H h hh hsm hρ hH
  · -- the transports of a configuration with values in `G`
    rw [SmallPlaquettes.norm_Ad_unitary G (hreg.1 μ y)]
    linarith only [norm_nonneg Z]
  · -- `eq:plaquette-regular` for the index `j − 1`
    have hP' : PlaqIn (W ∩ S.toDomSeq.Ω (j - 1)) μ ν y :=
      ⟨⟨hsubW _ hP.1, hsub _ hP.1⟩, ⟨hsubW _ hP.2.1, hsub _ hP.2.1⟩, ⟨hsubW _ hP.2.2.1, hsub _ hP.2.2.1⟩,
        ⟨hsubW _ hP.2.2.2, hsub _ hP.2.2.2⟩⟩
    refine ((hreg.2 (j - 1) (by omega)).1 μ ν y hP').trans (le_of_eq ?_)
    rw [WalkFamilies.sp_eq_a0 (j - 1)]
    have e : (S.L : ℝ) ^ j = (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj1]
    rw [e]
    have hL0 : (S.L : ℝ) ≠ 0 := by have := S.Lpos; positivity
    field_simp

end RetainedSmallField
end CoreLean

module

public import CoreLean.CubeSmallField
public import CoreLean.NearLocal
public import CoreLean.RetainedAdmissiblePairComplete
public import CoreLean.RetainedAdmissiblePairLocal
public import CoreLean.WilsonLoop.Core.MovedAverageBond

/-!
# The boundary field along a move, for the configurations of a sequence

`lem:boundary-transport` (Core, `BALABAN_CORE.tex`) in the setting of `lem:admissible-pair`: `𝐔 = e^{ia₀A}U₀`, a form `𝐇`,
the transformation `u_𝐇` (`pairTransformation`), and a bond `b = (μ, y)` of `T^{(n)}` whose two blocks `Bⁿ(b_±)` lie in blocks
`Δ(p_±)` of the order `n + 1` (the index `i` of the core is `n + 1`).

* `fieldTransport`: the matrix `eq:boundary-transport`.
* `exists_fieldTransport`: part (i), with constants which depend on `L` and `G` only: the logarithm is defined,
  `‖𝒯_𝐇(h) - h‖ ≤ C t`, and `𝒯` is holomorphic in `(A, 𝐇, h)`. For `𝐇 = 0` on the two blocks the bound with `t = 0` is `𝒯_0(h) = h`.
* `fieldTransport_congr`: part (i), the locality.
* `fieldTransport_gauge`: part (ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- **The boundary field along a move** (`eq:boundary-transport`) at the bond `(μ, y)` of `T^{(n)}`, for `𝐔 = e^{ia₀A}U₀`. -/
def fieldTransport (S : SeqDom) (U₀ : Cfg[S]) (A H : Forms[S]) (n : ℕ) (μ : Fin 4) (y : Level[S, n]) (h : Mat) : Mat :=
  boundaryTransport (averaged S (moveC (moveC U₀ (aC S • A)) (aC S • H)) n μ y) (averaged S (moveC U₀ (aC S • A)) n μ y)
    (pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n y))
    (pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ))) h

/-- Two moves are one move with the form `Ψ(H, A)`. -/
theorem moveC_moveC {n : ℕ} [NeZero n] (U₀ : Config N n) (A H : Form1 N n)
    (hs : ∀ μ x, ‖H μ x‖ + ‖A μ x‖ < Real.log 2) :
    moveC (moveC U₀ A) H = moveC U₀ fun μ x => psi (H μ x) (A μ x) := by
  funext μ x
  refine Units.ext ?_
  simp only [moveC, Units.val_mul, expU_val]
  rw [exp_I_psi (hs μ x), mul_assoc]

/-- The size of a form on a block is at most a bound of its scaled values on the bonds of the block. -/
theorem admissibleBlockFieldSize_le {S : SeqDom} {p : BPt S} {H : Forms[S]} {t : ℝ} (ht : 0 ≤ t)
    (hH : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖H μ x‖ ≤ t) :
    admissibleBlockFieldSize S p H ≤ t := by
  have ha : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  unfold admissibleBlockFieldSize
  rw [mul_comm, ← le_div_iff₀ ha]
  refine Real.sSup_le ?_ (div_nonneg ht ha.le)
  rintro r ⟨μ, x, hx, hx', rfl⟩
  rw [le_div_iff₀ ha, mul_comm]
  exact hH μ x hx hx'

/-- The fine points of the two blocks. -/
def twoBlocks (S : SeqDom) (p₁ p₂ : BPt S) : Set Fine[S] := {x | S.ef x ∈ S.Δy p₁.val ∨ S.ef x ∈ S.Δy p₂.val}

/-- The site of a point of `T^{(n)}` lies in its block. -/
theorem ups_mem_blockN (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Level[S, n]) :
    SFCov.ups (hS S) S.mT S.k n y ∈ blockN S n y := by
  have e : S.ef (SFCov.ups (hS S) S.mT S.k n y) = levelPoint S n y := levelPoint_ups S hn y
  show dist _ _ ≤ _
  rw [e, dist_self]
  exact (half_pos (Lattices.sp_pos S.Lpos _)).le

/-- **The setting of `lem:admissible-pair`** with the number `c` for the sizes: the gauge field `U₀`, which on each determining block agrees with a gauge field
with small plaquettes there, and the forms `A` and `𝐇` with values in `𝔤ᶜ` and small numbers in the units of the layers. -/
structure GlobalMove (G : GaugeGroup N) (S : SeqDom) (c : ℝ) (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  le : (S.L : ℝ) ^ 2 * α ≤ c
  gauge : LatticeKappa.IsGField G U₀
  chart : ∀ p : BPt S, 1 ≤ p.val.1 → ∃ V : Cfg[S], LatticeKappa.IsGField G V ∧ AgreesOnDeterminingBlock S p 0 V U₀ ∧ DeterminingBlockPlaquetteChart S p V α
  mem : ∀ μ x, A μ x ∈ G.lieC ∧ H μ x ∈ G.lieC
  size : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ c ∧ vectorBlockSpacing S x * ‖H μ x‖ ≤ c

/-- The two blocks `Bⁿ(b_±)` of a bond `b = (μ, y)` of `T^{(n)}` lie in the blocks `Δ(p₁)`, `Δ(p₂)`, each of the order `n + 1` or `n`: a bond of `𝖻^*(Ω_{n+1})` can have one end
outside `Ω_{n+1}`, a point of `Γ_n` (`FINDINGS.md`, F641). -/
structure BondBlocks (S : SeqDom) (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]) : Prop where
  le : n + 1 ≤ S.k
  order₁ : p₁.val.1 = n + 1 ∨ p₁.val.1 = n
  order₂ : p₂.val.1 = n + 1 ∨ p₂.val.1 = n
  subset₁ : ∀ x ∈ blockN S n y, S.ef x ∈ S.Δy p₁.val
  subset₂ : ∀ x ∈ blockN S n (y + unit _ μ), S.ef x ∈ S.Δy p₂.val

/-- The two blocks of a bond at which the boundary field is transported: they belong to the set `𝔅` of blocks, and the plaquettes of `U₀` with corners in the two blocks are small, also those which
meet both blocks. -/
structure MoveBlocks (S : SeqDom) (U₀ : Cfg[S]) (α : ℝ) (𝔅 : Set (BPt S)) (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]) : Prop extends BondBlocks S n p₁ p₂ μ y where
  mem₁ : p₁ ∈ 𝔅
  mem₂ : p₂ ∈ 𝔅
  plaq : ∀ ρ ν x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → x + unit _ ν ∈ twoBlocks S p₁ p₂ →
    x + unit _ ρ + unit _ ν ∈ twoBlocks S p₁ p₂ → hs (((CoreLean.plaq U₀ ρ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n

/-- The plaquettes on the two blocks of a bond are small, if those on a set `Z` which contains them are small in
the units of the domain `Ω_n`. -/
theorem BondBlocks.move {S : SeqDom} {U₀ : Cfg[S]} {α : ℝ} (hα : 0 ≤ α) {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (hb : BondBlocks S n p₁ p₂ μ y) {𝔅 : Set (BPt S)} (h₁ : p₁ ∈ 𝔅) (h₂ : p₂ ∈ 𝔅) {Z : Set Fine[S]} (hZ : twoBlocks S p₁ p₂ ⊆ Z)
    (hP : ∀ ρ ν x, ρ ≠ ν → PlaqIn (Z ∩ S.ef ⁻¹' S.Ω n) ρ ν x →
      hs (((CoreLean.plaq U₀ ρ ν x : GLN) : Mat) - 1) ≤ α * (a0 S / sp S.L S.k n) ^ 2) : MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y := by
  refine ⟨hb, h₁, h₂, fun ρ ν x h0 h1 h2 h3 => ?_⟩
  have ha0 : 0 < a0 S := a0_pos S
  have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * a0 S := by simp [sp, a0]
  have hΩ : ∀ p : BPt S, p.val.1 = n + 1 ∨ p.val.1 = n → S.Δy p.val ⊆ S.Ω n := fun p hp =>
    (RetainedSmallField.Δy_subset_Ω_of_det S p).trans (S.Ω_anti (by omega))
  have hQΩ : ∀ x ∈ twoBlocks S p₁ p₂, S.ef x ∈ S.Ω n := by
    rintro x (hx | hx)
    · exact hΩ p₁ hb.order₁ hx
    · exact hΩ p₂ hb.order₂ hx
  by_cases hρν : ρ = ν
  · subst hρν
    rw [LatticePaths.plaq_self, Units.val_one, sub_self, show CoreLean.hs (0 : Mat) = 0 from SupportCont.hs_zero]
    positivity
  · refine (hP ρ ν x hρν ⟨⟨hZ h0, hQΩ _ h0⟩, ⟨hZ h1, hQΩ _ h1⟩, ⟨hZ h2, hQΩ _ h2⟩, ⟨hZ h3, hQΩ _ h3⟩⟩).trans (mul_le_mul_of_nonneg_left ?_ hα)
    have e : a0 S / sp S.L S.k n = ((S.L : ℝ) ^ n)⁻¹ := by
      rw [hsp, mul_comm, div_mul_eq_div_div, div_self ha0.ne', one_div]
    rw [e, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n 2]

/-- **The admissible transformations of small fields**, for a configuration with small plaquettes on the determining blocks of the positive
orders only: outside a support the configuration is not regular. -/
theorem exists_admissiblePair_of_charts [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₄ c₄' cSmall C₁ C₂ : ℝ, 0 < c₄ ∧ 0 < c₄' ∧ 0 < cSmall ∧ 0 < C₁ ∧ 0 < C₂ ∧
      cSmall ≤ c₄' / Lr h ∧ cSmall ≤ 1 / 64 ∧ cSmall ≤ (4 * Lr h * C₂)⁻¹ ∧
      ∀ (S : SeqDom), hS S = h → ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ cSmall →
        LatticeKappa.IsGField G U₀ → (∀ p : BPt S, 1 ≤ p.val.1 → ∃ V : Cfg[S], LatticeKappa.IsGField G V ∧ AgreesOnDeterminingBlock S p 0 V U₀ ∧ DeterminingBlockPlaquetteChart S p V α) →
        (∀ μ x, A μ x ∈ G.lieC ∧ H μ x ∈ G.lieC) →
        (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall / 4 ∧ vectorBlockSpacing S x * ‖H μ x‖ ≤ cSmall / 4) →
        AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧ ∀ x : Fine[S], pairTransformation S U₀ A H x ∈ G.complexified := by
  obtain ⟨r, hr, -, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G hGc
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hc, hC₁, hC₂, h₁, h₂, h₃, hField⟩ :=
    retained_admissible_pair_small_fields_of_local_charts G hGc h hh hr
  refine ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hc, hC₁, hC₂, h₁, h₂, h₃, fun S hS U₀ A H α hα hαc hU₀ hCh hLie hNorm => ?_⟩
  obtain ⟨D, hOpen, hConvex, hZero, hMem⟩ := exists_pair_weighted_open_chart (N := N) S (cSmall / 2) (by positivity)
  have hD : (A, H) ∈ D := (hMem (A, H)).2 fun μ x =>
    ⟨(hNorm μ x).1.trans_lt (by linarith only [hc]), (hNorm μ x).2.trans_lt (by linarith only [hc])⟩
  have hFields := fun (p : Forms[S] × Forms[S]) (hp : p ∈ D) =>
    hField S hS U₀ p.1 p.2 α hα hαc hU₀ hCh fun μ x => ⟨((hMem p).1 hp μ x).1.le, ((hMem p).1 hp μ x).2.le⟩
  exact ⟨(hFields (A, H) hD).1, fun x => hComplex S U₀ D hOpen hConvex hZero x (fun p hp => (hFields p hp).1.holomorphic x)
    (fun p hp => (hFields p hp).2 x) (fun p hp hA hH => (hFields p hp).1.real hA hH x) (A, H) hD (fun μ y => (hLie μ y).1)
    fun μ y => (hLie μ y).2⟩

/-- **`lem:boundary-transport`(i)**: the logarithm is defined, the bound `eq:boundary-transport-bound`, and the holomorphy, with
constants which depend on `L` and `G` only. -/
theorem exists_fieldTransport [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C c₄ C₁ C₂ : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → 11 ≤ S.L →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), GlobalMove G S c U₀ A H α →
      AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧
      ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), MoveBlocks S U₀ α Set.univ n p₁ p₂ μ y →
      ∀ (t : ℝ), 0 ≤ t → t ≤ c →
      (∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → vectorBlockSpacing S x * ‖H ρ x‖ ≤ t) →
      (∀ x ∈ twoBlocks S p₁ p₂, ‖(pairTransformation S U₀ A H x : Mat) - 1‖ ≤ C * t ∧
        ‖(((pairTransformation S U₀ A H x)⁻¹ : GLN) : Mat) - 1‖ ≤ C * t) ∧
      ∀ (b : Mat), ‖b‖ ≤ 1 / 16 →
        ‖((averaged S (moveC (moveC U₀ (aC S • A)) (aC S • H)) n μ y *
            (pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ *
            (averaged S (moveC U₀ (aC S • A)) n μ y)⁻¹ * expU (Complex.I • b) *
            pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n y) : GLN) : Mat) - 1‖ ≤ 1 / 4 ∧
        ‖fieldTransport S U₀ A H n μ y b - b‖ ≤ C * t ∧
        AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat => fieldTransport S U₀ z.1 z.2.1 n μ y z.2.2) (A, H, b) := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hPair⟩ := exists_admissiblePair_of_charts G hGc h hh
  obtain ⟨c₁, K, hc₁, hK, hMove⟩ := exists_averaged_move G hGc h hh
  obtain ⟨c₂, hc₂, hGood⟩ := exists_qgood_move G hGc h hh
  set P := pairSizeConstant c₄ C₁ C₂ with hPdef
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity : 0 < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  set D := K + 24 * C₁ with hD
  have hD0 : 0 < D := by positivity
  set c := min (min (cSmall / 4) c₁) (min (min (c₂ / 10) (1 / P)) (min (1 / 64) (1 / (32 * D)))) with hc
  have k1 : c ≤ cSmall / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : c ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : c ≤ c₂ / 10 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k4 : c ≤ 1 / P := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k5 : c ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k6 : c ≤ 1 / (32 * D) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc0 : 0 < c := by
    refine lt_min (lt_min ?_ hc₁) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> positivity
  refine ⟨c, 48 * D, c₄, C₁, C₂, hc0, by positivity, ?_⟩
  rintro S hSh hL hRM U₀ A H α ⟨hα, hαc, hU₀, hCh, hLie, hNorm⟩
  have hPA := (hPair S hSh U₀ A H α hα (hαc.trans (by linarith only [k1, hcS])) hU₀ hCh hLie
    fun μ x => ⟨(hNorm μ x).1.trans k1, (hNorm μ x).2.trans k1⟩).1
  refine ⟨hPA, ?_⟩
  rintro n p₁ p₂ μ y ⟨⟨hn, hp₁, hp₂, hy, hy'⟩, -, -, hQP⟩ t ht htc hHt
  have hn' : n ≤ S.k := (Nat.le_succ n).trans hn
  set Q := twoBlocks S p₁ p₂ with hQ
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 : 0 < a0 S := a0_pos S
  have hsp : ∀ j : ℕ, sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := fun j => by simp [sp, a0]
  have hpn : ∀ p : BPt S, p.val.1 = n + 1 ∨ p.val.1 = n → ∀ x, S.ef x ∈ S.Δy p.val → vectorBlockSpacing S x = sp S.L S.k p.val.1 ∧ (S.L : ℝ) ^ n * a0 S ≤ vectorBlockSpacing S x := by
    intro p hp x hx
    have h1 := determiningBlock_local_spacing S p x hx
    refine ⟨h1, ?_⟩
    rw [h1, hsp]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0.le
  have hvb : ∀ x ∈ Q, (S.L : ℝ) ^ n * a0 S ≤ vectorBlockSpacing S x := by
    rintro x (hx | hx)
    · exact (hpn p₁ hp₁ x hx).2
    · exact (hpn p₂ hp₂ x hx).2
  have hnormC : ∀ (E : Forms[S]) (ρ : Fin 4) (x : Fine[S]), ‖(aC S • E) ρ x‖ = a0 S * ‖E ρ x‖ := fun E ρ x => by
    show ‖aC S • E ρ x‖ = _
    rw [norm_smul]
    congr 1
    simp [aC, abs_of_pos ha0]
  have hscale : ∀ (E : Forms[S]) (ρ : Fin 4) (x : Fine[S]) (s : ℝ), x ∈ Q → vectorBlockSpacing S x * ‖E ρ x‖ ≤ s →
      (S.L : ℝ) ^ n * ‖(aC S • E) ρ x‖ ≤ s := fun E ρ x s hx hs => by
    rw [hnormC, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hvb x hx) (norm_nonneg _)).trans hs
  have hαc' : α ≤ c := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL1
    exact (le_mul_of_one_le_left hα h1).trans hαc
  have hbl : blockN S n y ⊆ Q := fun x hx => Or.inl (hy x hx)
  have hbl' : blockN S n (y + unit _ μ) ⊆ Q := fun x hx => Or.inr (hy' x hx)
  obtain ⟨hm, hAd⟩ := hMove S hSh n hn' Q U₀ hU₀ (aC S • A) (aC S • H) α c t hα (hαc'.trans k2) hc0.le k2 ht
    (htc.trans k2) hQP (fun ρ x hx _ => hscale A ρ x _ hx (hNorm ρ x).1) (fun ρ x hx hx' => hscale H ρ x _ hx (hHt ρ x hx hx'))
    μ y hbl hbl'
  have hPc : ∀ s : ℝ, s ≤ c → P * s ≤ 1 := fun s hs => by
    have := (le_div_iff₀ hP0).1 (hs.trans k4); linarith only [this]
  -- the transformation at the two ends
  have hu : ∀ (p : BPt S), p.val.1 = n + 1 ∨ p.val.1 = n → (∀ x, S.ef x ∈ S.Δy p.val → x ∈ Q) → ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
      ‖(pairTransformation S U₀ A H x : Mat) - 1‖ ≤ 12 * C₁ * t ∧
      ‖(((pairTransformation S U₀ A H x)⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * t := by
    intro p hp hpQ x hx
    rcases Nat.eq_zero_or_pos p.val.1 with hp0 | hp0
    · rw [pairTransformation_scale_zero S U₀ A H p hp0 x hx, _root_.inv_one, Units.val_one, sub_self, norm_zero]
      exact ⟨by positivity, by positivity⟩
    have s1 : admissibleBlockFieldSize S p H ≤ t := admissibleBlockFieldSize_le ht fun ρ z h0 h1 => by
      rw [← (hpn p hp z h0).1]; exact hHt ρ z (hpQ _ h0) (hpQ _ h1)
    have s2 : admissibleBlockFieldSize S p A ≤ c := admissibleBlockFieldSize_le hc0.le fun ρ z h0 _ => by
      rw [← (hpn p hp z h0).1]; exact (hNorm ρ z).1
    obtain ⟨h1, h2, -⟩ := hPA.size p hp0 (hPc _ (s1.trans htc)) (hPc _ s2) x hx
    have h3 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 12 * C₁)
    exact ⟨h1.trans h3, h2.trans h3⟩
  have hC₁t : 0 ≤ C₁ * t := by positivity
  have hKt : 0 ≤ K * t := by positivity
  refine ⟨?_, fun b hb => ?_⟩
  · have h1 : 12 * C₁ * t ≤ 48 * D * t := by rw [hD]; linarith only [hC₁t, hKt]
    rintro x (hx | hx)
    · obtain ⟨h2, h3⟩ := hu p₁ hp₁ (fun x hx => Or.inl hx) x hx
      exact ⟨h2.trans h1, h3.trans h1⟩
    · obtain ⟨h2, h3⟩ := hu p₂ hp₂ (fun x hx => Or.inr hx) x hx
      exact ⟨h2.trans h1, h3.trans h1⟩
  have hu₁ := hu p₁ hp₁ (fun x hx => Or.inl hx) _ (hy _ (ups_mem_blockN S hn' y))
  have hu₂ := hu p₂ hp₂ (fun x hx => Or.inr hx) _ (hy' _ (ups_mem_blockN S hn' (y + unit _ μ)))
  have hDt : D * t ≤ 1 / 32 := by
    have := (le_div_iff₀ (by positivity : 0 < 32 * D)).1 (htc.trans k6); linarith only [this]
  have hconj : ‖((averaged S (moveC U₀ (aC S • A)) n μ y *
      (pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ *
        (averaged S (moveC U₀ (aC S • A)) n μ y)⁻¹ : GLN) : Mat) - 1‖ ≤ D * t := by
    have e := Ad_sub_one (averaged S (moveC U₀ (aC S • A)) n μ y)
      (((pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ : GLN) : Mat)
    have e1 := hAd ((((pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ : GLN) : Mat) - 1)
    rw [← e] at e1
    refine e1.trans ?_
    rw [hD]
    linarith only [hu₂.2, hKt]
  obtain ⟨hlog, hbd⟩ := norm_boundaryTransport_sub_le (h := b) hDt (hm.trans (by rw [hD]; linarith only [hC₁t])) hconj
    (hu₁.1.trans (by rw [hD]; linarith only [hC₁t, hKt])) hb
  refine ⟨hlog, hbd.trans (by linarith only), ?_⟩
  -- the holomorphy
  have hsize : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := fun l hl => four_h_le_nn S hl
  have hglob : ∀ (E : Forms[S]), (∀ ρ x, vectorBlockSpacing S x * ‖E ρ x‖ ≤ c) → ∀ ρ x, ‖(aC S • E) ρ x‖ ≤ c := by
    intro E hE ρ x
    rw [hnormC]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hE ρ x)
    exact le_mul_of_one_le_right ha0.le (one_le_pow₀ hL1)
  have gA := hglob A fun ρ x => (hNorm ρ x).1
  have gH := hglob H fun ρ x => (hNorm ρ x).2
  have hWeq := moveC_moveC U₀ (aC S • A) (aC S • H) fun ρ x => by
    have h1 := Real.log_two_gt_d9
    linarith only [gA ρ x, gH ρ x, k5, h1]
  have q1 := hGood S hSh n hn' Q U₀ hU₀ (aC S • A) α c hα (hαc'.trans (by linarith only [k3, hc₂])) hc0.le
    (by linarith only [k3, hc₂]) hQP (fun ρ x hx _ => hscale A ρ x _ hx (hNorm ρ x).1) μ y hbl hbl'
  have q2 : SFCov.QGood1 (hS S) S.mT S.k (moveC (moveC U₀ (aC S • A)) (aC S • H)) n μ y := by
    rw [hWeq]
    refine hGood S hSh n hn' Q U₀ hU₀ _ α (10 * c) hα (hαc'.trans (by linarith only [k3, hc₂])) (by positivity)
      (by linarith only [k3]) hQP (fun ρ x hx _ => ?_) μ y hbl hbl'
    have h1 := CubeSmallField.norm_psi_le9 (X' := (aC S • H) ρ x) (Y' := (aC S • A) ρ x) (by linarith only [gH ρ x, k5])
      (by linarith only [gA ρ x, k5])
    have h2 := hscale A ρ x _ hx (hNorm ρ x).1
    have h3 := hscale H ρ x _ hx (hNorm ρ x).2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (S.L : ℝ) ^ n)
    linarith only [h2, h3, h4]
  have aU : ∀ ν x, AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat =>
      ((moveC U₀ (aC S • z.1) ν x : GLN) : Mat)) (A, H, b) := fun ν x =>
    (RelativeAverage.moveC_analyticAt U₀ (aC S • A) ν x).comp_of_eq (analyticAt_fst.fun_const_smul (c := aC S)) rfl
  have aW : ∀ ν x, AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat =>
      ((moveC (moveC U₀ (aC S • z.1)) (aC S • z.2.1) ν x : GLN) : Mat)) (A, H, b) := by
    intro ν x
    have h1 : AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat =>
        ((moveC (fun _ _ => (1 : GLN)) (aC S • z.2.1) ν x : GLN) : Mat)) (A, H, b) :=
      (RelativeAverage.moveC_analyticAt (fun _ _ => (1 : GLN)) (aC S • H) ν x).comp_of_eq
        ((analyticAt_fst.comp analyticAt_snd).fun_const_smul (c := aC S)) rfl
    refine (h1.mul (aU ν x)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, moveC, Units.val_mul, Units.val_one, mul_one]
  have am := SFAnalytic.Mpow_analyticAt_active (fun z : Forms[S] × Forms[S] × Mat => moveC U₀ (aC S • z.1)) aU hsize n hn'
    μ y q1
  have am' := SFAnalytic.Mpow_analyticAt_active
    (fun z : Forms[S] × Forms[S] × Mat => moveC (moveC U₀ (aC S • z.1)) (aC S • z.2.1)) aW hsize n hn' μ y q2
  have au : ∀ x, AnalyticAt ℂ (fun z : Forms[S] × Forms[S] × Mat => (pairTransformation S U₀ z.1 z.2.1 x : Mat)) (A, H, b) :=
    fun x => (hPA.holomorphic x).comp_of_eq (g := fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat))
      (f := fun z : Forms[S] × Forms[S] × Mat => (z.1, z.2.1))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
  exact analyticAt_boundaryTransport am' (inv_analyticAt am) (au _) (inv_analyticAt (au _))
    (analyticAt_snd.comp analyticAt_snd) (hlog.trans_lt (by norm_num))

/-- The average of the order `n` at a bond reads the configuration on the two blocks which contain the blocks of its ends. -/
theorem averaged_congr_of_bondBlocks [NeZero N] {S : SeqDom} (hmT : 2 ≤ S.mT) {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (hb : BondBlocks S n p₁ p₂ μ y) {F F' : Cfg[S]}
    (hF : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → F ρ x = F' ρ x) : averaged S F n μ y = averaged S F' n μ y := by
  have hn : n ≤ S.k := (Nat.le_succ n).trans hb.le
  have hbl : blockN S n y ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inl (hb.subset₁ x hx)
  have hbl' : blockN S n (y + unit _ μ) ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inr (hb.subset₂ x hx)
  cases n with
  | zero => exact hF μ y (hbl (ups_mem_blockN S hn y)) (hbl' (ups_mem_blockN S hn (y + unit _ μ)))
  | succ d =>
    refine RetainedSmallField.averaged_region_congr S hmT hn μ y F F' fun ρ x h0 h1 => ?_
    have e := img_mem_of_blocks S hn hbl hbl' h1
    rw [img_add_single'] at e
    exact hF ρ _ (img_mem_of_blocks S hn hbl hbl' h0) e

/-- **`lem:boundary-transport`(i), the locality**: the transported field reads `U₀`, `A`, and `𝐇` on the bonds of the two blocks
only. -/
theorem fieldTransport_congr [NeZero N] {S : SeqDom} (hmT : 2 ≤ S.mT) {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4}
    {y : Level[S, n]} (hb : BondBlocks S n p₁ p₂ μ y) {U₀ U₀' : Cfg[S]} {A A' H H' : Forms[S]}
    (hU : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → U₀ ρ x = U₀' ρ x)
    (hA : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → A ρ x = A' ρ x)
    (hH : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → H ρ x = H' ρ x) (b : Mat) :
    fieldTransport S U₀ A H n μ y b = fieldTransport S U₀' A' H' n μ y b := by
  have hn : n ≤ S.k := (Nat.le_succ n).trans hb.le
  have hy := hb.subset₁
  have hy' := hb.subset₂
  have hbl : blockN S n y ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inl (hy x hx)
  have hbl' : blockN S n (y + unit _ μ) ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inr (hy' x hx)
  have key : ∀ F F' : Cfg[S], (∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ → F ρ x = F' ρ x) →
      averaged S F n μ y = averaged S F' n μ y := fun F F' hF => averaged_congr_of_bondBlocks hmT hb hF
  have e1 : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ →
      moveC U₀ (aC S • A) ρ x = moveC U₀' (aC S • A') ρ x := fun ρ x h0 h1 => by
    simp only [moveC, Pi.smul_apply, hU ρ x h0 h1, hA ρ x h0 h1]
  have e2 : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ →
      moveC (moveC U₀ (aC S • A)) (aC S • H) ρ x = moveC (moveC U₀' (aC S • A')) (aC S • H') ρ x := fun ρ x h0 h1 => by
    have h2 := e1 ρ x h0 h1
    show expU (Complex.I • (aC S • H) ρ x) * moveC U₀ (aC S • A) ρ x = expU (Complex.I • (aC S • H') ρ x) * _
    rw [h2, show (aC S • H) ρ x = (aC S • H') ρ x from congrArg (aC S • ·) (hH ρ x h0 h1)]
  unfold fieldTransport
  rw [key _ _ e1, key _ _ e2,
    pairTransformation_local S U₀ U₀' A H A' H' p₁ (fun ρ x h0 h1 => hU ρ x (Or.inl h0) (Or.inl h1))
      (fun ρ x h0 h1 => hA ρ x (Or.inl h0) (Or.inl h1)) (fun ρ x h0 h1 => hH ρ x (Or.inl h0) (Or.inl h1)) _
      (hy _ (ups_mem_blockN S hn y)),
    pairTransformation_local S U₀ U₀' A H A' H' p₂ (fun ρ x h0 h1 => hU ρ x (Or.inr h0) (Or.inr h1))
      (fun ρ x h0 h1 => hA ρ x (Or.inr h0) (Or.inr h1)) (fun ρ x h0 h1 => hH ρ x (Or.inr h0) (Or.inr h1)) _
      (hy' _ (ups_mem_blockN S hn (y + unit _ μ)))]

/-- **`lem:boundary-transport`(ii)**: the covariance under a gauge transformation with values in `G`. -/
theorem fieldTransport_gauge {G : GaugeGroup N} {S : SeqDom} {U₀ : Cfg[S]} {A H : Forms[S]} {c₄ C₁ C₂ : ℝ}
    (hP : AdmissiblePairAt G S U₀ A H c₄ C₁ C₂) {n : ℕ} (hn : n ≤ S.k) (μ : Fin 4) (y : Level[S, n]) (h : Mat)
    (v : Fine[S] → GLN) (hv : ∀ x, v x ∈ G.carrier) :
    fieldTransport S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v H) n μ y (Ad (v (SFCov.ups (hS S) S.mT S.k n y)) h) =
      Ad (v (SFCov.ups (hS S) S.mT S.k n y)) (fieldTransport S U₀ A H n μ y h) := by
  obtain ⟨h1, h2⟩ := hP.covariant v hv
  have h3 : moveC ((moveC U₀ (aC S • A)).gauge v) (aC S • gaugeForm S v H) =
      (moveC (moveC U₀ (aC S • A)) (aC S • H)).gauge v := by
    refine Eq.trans ?_ (moveC_gauge (moveC U₀ (aC S • A)) v (aC S • H))
    congr 1
    funext ν x
    exact (Ad_smul _ _ _).symm
  have h4 : ∀ U : Cfg[S], averaged S (U.gauge v) n μ y =
      v (SFCov.ups (hS S) S.mT S.k n y) * averaged S U n μ y * (v (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ :=
    fun U => congrFun (congrFun (SFCov.Mpow_gauge (hS S) S.mT S.k U v n hn) μ) y
  unfold fieldTransport
  rw [← h1, h3, h4, h4, h2, h2]
  exact boundaryTransport_conj _ _ _ _ _ _ _

end CoreLean.WilsonLoop

end

module

public import CoreLean.UnitLatticeStatements
public import CoreLean.RetainedAdmissiblePairLevels
public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.RetainedUnitCircCompare
public import CoreLean.SFCovDischarge
public import CoreLean.SFAnalytic

@[expose] public section

/-! # The proof of `lem:unit-local-field`

BALABAN_CORE.tex (`2c432bb53cdf`), l. 10556–10566. The statement is `RetainedUnit.UnitLocalFieldStatement`.

The geometry first: the region of the bond `(μ, y)` of `T^{(n)}` at the level `0`, the sites
`img (baseOf (cOf y) n 0) 0 x` with `x` in `Rg h n μ 0`, lies in the union of the blocks `Bⁿ(y)` and
`Bⁿ(y + e_μ)` (`blockN`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge

variable {N : ℕ}

/-- The fine site at the offset `x` from `Lⁿy` sits at `levelPoint y + xa₀`. -/
lemma ef_img_base (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) (x : Fin 4 → ℤ) :
    S.ef (img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x) =
      levelPoint S n y + fun ν => ((((x ν : ℤ) : ℝ) * sp S.L S.k 0 : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hn0 : (0 : ℕ) ≤ S.k := Nat.zero_le _
  have himg : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x =
      fun ν => ((Lz (hS S) ^ n * ((y ν).val : ℤ) + x ν : ℤ) : ZMod (nn (hS S) S.mT S.k 0)) := by
    funext ν
    simp [img, qt, ofs, LevelsBridge.baseOf, cOf]
  rw [himg]
  change levelPoint S 0 _ = _
  rw [levelPoint_intCast S hn0]
  funext ν
  rw [Pi.add_apply, levelPoint_apply S hn, ← AddCircle.coe_add]
  have hL : ((Lz (hS S) : ℤ) : ℝ) = (S.L : ℝ) := by
    rw [Lz, L_eq S]; push_cast; ring
  congr 1
  simp only [sp, pow_zero, one_mul]
  push_cast
  rw [hL]
  ring

/-- A fine site at the offset `x` from `Lⁿy` with `|x - Lⁿd|_∞ ≤ H = (Lⁿ - 1)/2` lies in the block
`Bⁿ(y + d)`. -/
lemma img_mem_blockN (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n))
    (d x : Fin 4 → ℤ) (hx : ∀ σ, |x σ - Lz (hS S) ^ n * d σ| ≤ Hw (hS S) n 0) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈
      blockN S n (ofs y d) := by
  have hL : ((Lz (hS S) : ℤ) : ℝ) = (S.L : ℝ) := by
    rw [Lz, L_eq S]; push_cast; ring
  have ha : 0 < sp S.L S.k 0 := Lattices.sp_pos S.Lpos 0
  have hspn : sp S.L S.k n = (S.L : ℝ) ^ n * sp S.L S.k 0 := by simp [sp]
  have hH : 2 * ((Hw (hS S) n 0 : ℤ) : ℝ) = (S.L : ℝ) ^ n - 1 := by
    have e := two_Hw (hS S) n 0
    rw [pow_zero] at e
    have e' : ((2 * Hw (hS S) n 0 : ℤ) : ℝ) = ((Lz (hS S) ^ n - 1 : ℤ) : ℝ) := by rw [e]
    push_cast at e'
    rw [e', hL]
  show dist (S.ef _) (levelPoint S n (ofs y d)) ≤ sp S.L S.k n / 2
  rw [dist_eq_norm, ef_img_base S hn, levelPoint_ofs S hn, add_sub_add_left_eq_sub]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (Lattices.sp_pos S.Lpos n).le (by norm_num))).2 fun ν => ?_
  rw [Pi.sub_apply, ← AddCircle.coe_sub]
  refine (norm_coe_le _).trans ?_
  have hxν : |((x ν : ℤ) : ℝ) - (S.L : ℝ) ^ n * ((d ν : ℤ) : ℝ)| ≤ ((Hw (hS S) n 0 : ℤ) : ℝ) := by
    have := hx ν
    rw [← hL]
    exact_mod_cast this
  rw [hspn, show ((x ν : ℤ) : ℝ) * sp S.L S.k 0 - ((d ν : ℤ) : ℝ) * ((S.L : ℝ) ^ n * sp S.L S.k 0) =
    (((x ν : ℤ) : ℝ) - (S.L : ℝ) ^ n * ((d ν : ℤ) : ℝ)) * sp S.L S.k 0 by ring, abs_mul, abs_of_pos ha]
  nlinarith

/-- **The region of a bond lies in its two blocks**: a site `x` of `Rg h n μ 0` lies, as a fine site, in
`Bⁿ(y) ∪ Bⁿ(y + e_μ)`. -/
lemma img_mem_blocks (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4)
    (x : Fin 4 → ℤ) (hx : Rg (hS S) n μ 0 x) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈
      blockN S n y ∪ blockN S n (y + unit _ μ) := by
  have hH := two_Hw (hS S) n 0
  rw [pow_zero] at hH
  by_cases hμ : x μ ≤ Hw (hS S) n 0
  · left
    have h := img_mem_blockN S hn y 0 x fun σ => by
      obtain ⟨h1, h2⟩ := hx σ
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      rw [abs_le]
      by_cases hσ : σ = μ
      · subst hσ; exact ⟨h1, hμ⟩
      · simp only [hσ, or_self, ite_false, zero_add] at h2; exact ⟨h1, h2⟩
    rwa [ofs_zero] at h
  · right
    have h := img_mem_blockN S hn y (Pi.single μ 1) x fun σ => by
      obtain ⟨h1, h2⟩ := hx σ
      rw [abs_le]
      by_cases hσ : σ = μ
      · subst hσ
        simp only [or_self, ite_true, Pi.single_eq_same, mul_one] at h2 ⊢
        constructor <;> omega
      · simp only [hσ, or_self, ite_false, zero_add] at h2
        simp only [Pi.single_eq_of_ne hσ, mul_zero, sub_zero]
        exact ⟨h1, h2⟩
    have e : ofs y (Pi.single μ 1) = y + unit _ μ := by
      have := ofs_add_single y 0 μ 1
      rwa [zero_add, ofs_zero, one_smul] at this
    rwa [e] at h

/-- The site `x + e_ρ` of the region is the neighbour `img x + e_ρ`. -/
lemma img_add_single (S : SeqDom) {n : ℕ} (y : Site (nn (hS S) S.mT S.k n)) (x : Fin 4 → ℤ) (ρ : Fin 4) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
        (x + Lz (hS S) ^ 0 • Pi.single ρ 1) =
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x + unit _ ρ := by
  have hq : ∀ z : Fin 4 → ℤ, qt (hS S) 0 z = z := fun z => by funext σ; simp [qt]
  simp only [img, hq, pow_zero, one_smul]
  have := ofs_add_single (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) x ρ 1
  rwa [one_smul] at this

lemma img_add_single' (S : SeqDom) {n : ℕ} (y : Site (nn (hS S) S.mT S.k n)) (x : Fin 4 → ℤ) (ρ : Fin 4) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 (x + Pi.single ρ 1) =
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x + unit _ ρ := by
  have := img_add_single S y x ρ
  rwa [pow_zero, one_smul] at this

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The plaquettes of `U₀` on `Q`** (`cor:moved-plaquette` at the trivial gauge field, after the gauge
transformation `v`): a plaquette with its four corners in `Q` has `|U₀(∂p) - 1| ≤ 10α(a₀/a_n)²`. -/
lemma smallWith_plaq (G : GaugeGroup N) (hN : 1 ≤ N) {S : SeqDom} {n : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
    {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hS : SmallWith G S n Q U0 A'' α α₁)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S))
    (h0 : x ∈ Q) (h1 : x + unit _ μ ∈ Q) (h2 : x + unit _ ν ∈ Q) (h3 : x + unit _ μ + unit _ ν ∈ Q) :
    hs (((plaq U0 μ ν x : GLN) : Mat) - 1) ≤ 10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
  obtain ⟨A, v, hv, -, -, hgauge, hval, hdiff⟩ := hS
  have h3' : x + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  -- the plaquette of `U₀^v` is that of `e^{iA}`
  have hP : plaq (U0.gauge v) μ ν x = plaq (MovedPlaquette.move (oneC (N := N)) A 1) μ ν x := by
    apply plaq_congr
    intro ρ z hz
    have e : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q →
        U0.gauge v ρ z = MovedPlaquette.move (oneC (N := N)) A 1 ρ z := fun ρ z hz hz' => by
      rw [hgauge ρ z hz hz']
      simp [MovedPlaquette.move, oneC]
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e _ _ h0 h1
    · exact e _ _ h1 h3
    · exact e _ _ h2 h3'
    · exact e _ _ h0 h2
  have hone : LatticeKappa.IsGField G (oneC (N := N) (n := SequenceAverages.N0 S)) := fun _ _ => G.carrier.one_mem
  have hD : ∀ μ' ν' : Fin 4, x + unit _ μ' ∈ Q → x + unit _ ν' ∈ Q → x + unit _ μ' + unit _ ν' ∈ Q →
      ((S.L : ℝ) ^ n) ^ 2 * ‖MovedPlaquette.Dcov (oneC (N := N)) A 1 μ' ν' x‖ ≤ α := by
    intro μ' ν' hμ' hν' hμν'
    have := (hdiff μ' μ' ν' x h0 hμ' hν' hμ' hμν').1
    have hD' : MovedPlaquette.Dcov (oneC (N := N)) A 1 μ' ν' x = A ν' (x + unit _ μ') - A ν' x := by
      simp [MovedPlaquette.Dcov, oneC]
    rw [hD']
    nlinarith [norm_nonneg (A μ' x), pow_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ)) n]
  have hM := (MovedPlaquette.moved_plaquette G hN (oneC (N := N)) hone A μ ν x (η := 1) (a := (S.L : ℝ) ^ n)
    (ρ := α) (α₀ := 0) one_pos hL1 le_rfl hα (by simp [LevelsBridge.plaq_oneC, hs, hs2, ntr])
    (hval μ x h0 h1).1 (hval ν _ h1 h3).1 (hval μ _ h2 h3').1 (hval ν x h0 h2).1
    (hD μ ν h1 h2 h3) (hD ν μ h2 h1 h3') (by simp) hα')
  rw [LevelsBridge.plaq_oneC, Units.val_one] at hM
  have hconj : plaq U0 μ ν x = (v x)⁻¹ * plaq (U0.gauge v) μ ν x * v x := by
    rw [plaq_gauge]; group
  have hvU : ((v x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hv x)
  rw [hconj, BlockHolonomies.hs_conj_sub_one hvU, hP]
  refine hM.1.trans (hM.2.trans (le_of_eq ?_))
  rw [one_div, inv_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm n 2]

/-- **What the proof uses of `SmallWith`**: the plaquettes of `U₀` with corners in `Q` are at most `10α(a₀/a_n)²`, and
`A''` has values in `𝔤^c` with `a_n‖A''‖ ≤ α₁` and `a_n‖A''‖ + a_n²‖∇_{U₀}A''‖ ≤ α₁` on the bonds of `Q`. It follows
from `SmallWith` (`smallWith_plaqWith`) and, for a regular field, from its plaquette bound directly. -/
def PlaqWith (G : GaugeGroup N) (S : SeqDom) (n : ℕ) (Q : Set (Site (SequenceAverages.N0 S)))
    (U0 : Config N (SequenceAverages.N0 S)) (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ) : Prop :=
  (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
    hs (((plaq U0 μ ν x : GLN) : Mat) - 1) ≤ 10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) ∧
  (∀ μ x, A'' μ x ∈ G.lieC) ∧
  (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A'' μ x‖ ≤ α₁) ∧
  (∀ μ μ' ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ' ∈ Q →
    x + unit _ μ' + unit _ ν ∈ Q →
    (S.L : ℝ) ^ n * ‖A'' μ x‖ + ((S.L : ℝ) ^ n) ^ 2 * ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ ≤ α₁)

lemma smallWith_plaqWith (G : GaugeGroup N) (hN : 1 ≤ N) {S : SeqDom} {n : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
    {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hS : SmallWith G S n Q U0 A'' α α₁)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) : PlaqWith G S n Q U0 A'' α α₁ := by
  refine ⟨fun μ ν x h0 h1 h2 h3 => smallWith_plaq G hN hS hα hα' μ ν x h0 h1 h2 h3, ?_⟩
  obtain ⟨A, v, -, -, hA''l, -, hval, hdiff⟩ := hS
  exact ⟨hA''l, fun μ x h0 h1 => (hval μ x h0 h1).2,
    fun μ μ' ν x h0 h1 h2 h3 h4 => (hdiff μ μ' ν x h0 h1 h2 h3 h4).2⟩

/-- **The exponent of `lem:unit-local-field`**, defined for every `A''`:
`X(c) = (1/i)Log(Mⁿ(𝐔)(c)Mⁿ(U₀)(c)⁻¹)`, `𝐔 = e^{iA''}U₀`. -/
def ulfX [NeZero N] (S : SeqDom) (n : ℕ) (U0 : Config N (SequenceAverages.N0 S))
    (A'' : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)) : Mat :=
  RetainedAdmissiblePair.unitRatioExponent (Vq (hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y)
    (Vq (hS S) S.mT S.k U0 n μ y)

/-- **The region of a plaquette lies in its four corner blocks**: a site `x` of `InR h n μ ν 0` lies, as a fine
site, in `Bⁿ(y + d)` for one of `d = 0, e_μ, e_ν, e_μ + e_ν`. -/
lemma img_mem_plaq_blocks (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n))
    (μ ν : Fin 4) (hμν : μ ≠ ν) (x : Fin 4 → ℤ) (hx : InR (hS S) n μ ν 0 x) :
    ∃ a b : ℤ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈
        blockN S n (ofs y (Pi.single μ a + Pi.single ν b)) := by
  have hH := two_Hw (hS S) n 0
  rw [pow_zero] at hH
  let a : ℤ := if x μ ≤ Hw (hS S) n 0 then 0 else 1
  let b : ℤ := if x ν ≤ Hw (hS S) n 0 then 0 else 1
  refine ⟨a, b, by dsimp only [a]; split_ifs <;> simp, by dsimp only [b]; split_ifs <;> simp, ?_⟩
  refine img_mem_blockN S hn y _ x fun σ => ?_
  obtain ⟨h1, h2⟩ := hx σ
  rw [abs_le]
  by_cases hσμ : σ = μ
  · subst hσμ
    simp only [true_or, ite_true] at h2
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero]
    dsimp only [a]
    split_ifs with hc
    · constructor <;> omega
    · constructor <;> omega
  · by_cases hσν : σ = ν
    · subst hσν
      simp only [or_true, ite_true] at h2
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hσμ, zero_add]
      dsimp only [b]
      split_ifs with hc
      · constructor <;> omega
      · constructor <;> omega
    · simp only [hσμ, hσν, or_self, ite_false, zero_add] at h2
      simp only [Pi.add_apply, Pi.single_eq_of_ne hσμ, Pi.single_eq_of_ne hσν, add_zero, mul_zero, sub_zero]
      exact ⟨h1, h2⟩

/-- The four corners `y + d`, `d ∈ {0, e_μ, e_ν, e_μ + e_ν}`, as offsets. -/
lemma ofs_corner (S : SeqDom) {n : ℕ} (y : Site (nn (hS S) S.mT S.k n)) (μ ν : Fin 4) (a b : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ofs y (Pi.single μ a + Pi.single ν b) = y ∨ ofs y (Pi.single μ a + Pi.single ν b) = y + unit _ μ ∨
      ofs y (Pi.single μ a + Pi.single ν b) = y + unit _ ν ∨
      ofs y (Pi.single μ a + Pi.single ν b) = y + unit _ μ + unit _ ν := by
  have e : ofs y (Pi.single μ a + Pi.single ν b) = y + a • unit _ μ + b • unit _ ν := by
    have h0 := ofs_add_single y 0 μ a
    rw [zero_add, ofs_zero] at h0
    rw [ofs_add_single, h0]
  rw [e]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The sites of the region of the bond `(μ, y)` lie in `Q` when the two blocks do. -/
lemma img_mem_of_blocks (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {Q : Set (Site (SequenceAverages.N0 S))}
    {y : Site (nn (hS S) S.mT S.k n)} {μ : Fin 4} (hy : blockN S n y ⊆ Q)
    (hy' : blockN S n (y + unit _ μ) ⊆ Q) {x : Fin 4 → ℤ} (hx : Rg (hS S) n μ 0 x) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
  (img_mem_blocks S hn y μ x hx).elim (fun h => hy h) (fun h => hy' h)

/-- **The decomposition `Mⁿ(𝐔)(c) = e^{iX(c)}Mⁿ(U₀)(c)` with `‖X(c)‖ ≤ C_avα₁`** at a bond `c = (μ, y)` of
`T^{(n)}` whose two blocks lie in `Q`, for `𝐔 = e^{iA''}U₀` small on `Q`. The relative averages over the
gauge field `U₀` (`admissiblePair_order_levels`, with the moved transports `A''` and no second move) give
`Mⁿ(𝐔)(c) = e^{iX'}V(c)` with the chart levels `V`, which agree with `Mⁿ(U₀)` on the region, and
`‖X'‖ ≤ 4(2C₂ + 5)α₁`; `X'` is `ulfX` by its definition as a ratio exponent. -/
theorem ulf_decomp [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (_hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        Vq (hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y =
          expU (Complex.I • ulfX S n U0 A'' μ y) * Vq (hS S) S.mT S.k U0 n μ y ∧
        ‖ulfX S n U0 A'' μ y‖ ≤ C * α₁ ∧
        Vq (hS S) S.mT S.k U0 n μ y = SFBounds.VBchain (hS S) S.mT S.k G U0 n μ y := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := RetainedAdmissiblePair.admissiblePair_order_levels G hGc h hh
  refine ⟨min (δ / 10) (1 / 5120), 4 * (2 * C₂ + 5), lt_min (by positivity) (by norm_num), by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have hc1 : α + α₁ ≤ δ / 10 := hsmall.le.trans (min_le_left _ _)
  have hc2 : α + α₁ ≤ 1 / 5120 := hsmall.le.trans (min_le_right _ _)
  have hα10 : 10 * α ≤ δ := by linarith
  have hα512 : α ≤ 1 / 512 := by linarith
  have hα₁δ : α₁ ≤ δ := by linarith
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hLpos : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  obtain ⟨hPq, -, hval, -⟩ := hSW
  have hQ : ∀ x, Rg (hS S) n μ 0 x →
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
    fun x hx => img_mem_of_blocks S hn hy hy' hx
  have hO := hOrd S hSh U0 hU0 n hn μ (cOf (hS S) S.mT S.k y) (10 * α) α₁ 0
    (fun l hl => four_h_le_nn S (lt_of_lt_of_le hl hn)) (by positivity) hα10 hα₁ hα₁δ le_rfl hδ.le
    (fun μ' ν' x _ h0 h1 h2 h3 => by
      have e1 := img_add_single' S y x μ'
      have e2 := img_add_single' S y x ν'
      have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
          (x + Pi.single μ' 1 + Pi.single ν' 1) =
          img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
            unit _ μ' + unit _ ν' := by
        rw [img_add_single', img_add_single']
      have hp := hPq μ' ν' _ (hQ x h0) (e1 ▸ hQ _ h1) (e2 ▸ hQ _ h2) (e3 ▸ hQ _ h3)
      rw [hLr]
      exact hp)
    A'' 0
    (fun ρ x hx => by
      have hb := hval ρ _ (hQ x hx.2.1) (by rw [← img_add_single]; exact hQ _ hx.2.2)
      rw [hLr, ← div_eq_mul_inv, le_div_iff₀ hLpos, mul_comm]
      exact hb)
    (fun ρ x _ => by simp)
  have hrb := rb_top (hS S) n μ
  obtain ⟨hV0, -⟩ := hO.1.1 n le_rfl μ 0 hrb
  obtain ⟨hW, hWn, -, -⟩ := hO.2.2.1 n le_rfl μ 0 hrb
  simp only [img_zero', baseOf_top] at hV0 hW hWn
  have hX : ulfX S n U0 A'' μ y = RetainedAdmissiblePair.rawBaseLevelForm S G U0 A'' n μ y := by
    unfold ulfX RetainedAdmissiblePair.rawBaseLevelForm
    rw [← hV0]
    rfl
  refine ⟨?_, ?_, hV0⟩
  · change RetainedGauge.averaged S (AverageHolo.moveC U0 A'') n μ y = _
    rw [hW, hX]
    unfold AverageHolo.moveC
    rw [← hV0]
    rfl
  · rw [hX]
    simpa using hWn

/-- The sites of the region of a plaquette lie in `Q` when the four corner blocks do. -/
lemma img_mem_of_plaq_blocks (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {Q : Set (Site (SequenceAverages.N0 S))}
    {y : Site (nn (hS S) S.mT S.k n)} {μ ν : Fin 4} (hμν : μ ≠ ν) (h0 : blockN S n y ⊆ Q)
    (h1 : blockN S n (y + unit _ μ) ⊆ Q) (h2 : blockN S n (y + unit _ ν) ⊆ Q)
    (h3 : blockN S n (y + unit _ μ + unit _ ν) ⊆ Q) {x : Fin 4 → ℤ} (hx : InR (hS S) n μ ν 0 x) :
    img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q := by
  obtain ⟨a, b, ha, hb, hmem⟩ := img_mem_plaq_blocks S hn y μ ν hμν x hx
  rcases ofs_corner S y μ ν a b ha hb with e | e | e | e <;> rw [e] at hmem
  · exact h0 hmem
  · exact h1 hmem
  · exact h2 hmem
  · exact h3 hmem

/-- **The plaquettes of `V = Mⁿ(U₀)`** (`prop:regular-averages`(ii)): a plaquette of `T^{(n)}` the blocks of whose
corners lie in `Q` has `|V(∂p) - 1| ≤ 20α`. On its four bonds `Mⁿ(U₀)` agrees with the chart levels
(`ulf_decomp`), which have values in `G`; their plaquettes at the level `n` are at most twice the bound
`10α(a₀/a_n)²` of the plaquettes of `U₀` in the region (`smallWith_plaq`). -/
theorem ulf_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ ν : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        blockN S n (y + unit _ ν) ⊆ Q → blockN S n (y + unit _ μ + unit _ ν) ⊆ Q →
        hs (((plaq (Vq (hS S) S.mT S.k U0 n) μ ν y : GLN) : Mat) - 1) ≤ 20 * α := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨c₂, hc₂, hRA⟩ := BlockPaths.regular_averages_ii_G G hGc hN
  refine ⟨min c₁ (min (c₂ / 10) (1 / 5120)), lt_min hc₁ (lt_min (by positivity) (by norm_num)), ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ ν y h0 h1 h2 h3
  have hs1 : α + α₁ < c₁ := hsmall.trans_le (min_le_left _ _)
  have hs2 : α + α₁ ≤ c₂ / 10 := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : α + α₁ ≤ 1 / 5120 := hsmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hμν : μ = ν
  · subst hμν
    have e : plaq (Vq (hS S) S.mT S.k U0 n) μ μ y = 1 := by rw [plaq_eq]; group
    rw [e, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    linarith
  have h3' : blockN S n (y + unit _ ν + unit _ μ) ⊆ Q := by rwa [add_right_comm]
  -- on the four bonds, `Mⁿ(U₀)` is the chart level `V_n`
  have hBond := fun κ z hz hz' => (hDec S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hs1 hSW κ z hz hz').2.2
  have hP : plaq (Vq (hS S) S.mT S.k U0 n) μ ν y = plaq (SFBounds.VBchain (hS S) S.mT S.k G U0 n) μ ν y := by
    apply plaq_congr
    intro ρ z hz
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hBond _ _ h0 h1
    · exact hBond _ _ h1 h3
    · exact hBond _ _ h2 h3'
    · exact hBond _ _ h0 h2
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hQ := fun x (hx : InR (hS S) n μ ν 0 x) => img_mem_of_plaq_blocks S hn hμν h0 h1 h2 h3 hx
  have hR := hRA (hS S) (by rw [hSh]; exact hh) n μ ν hμν (nn (hS S) S.mT S.k)
    (fun l hl => four_h_le_nn S (lt_of_lt_of_le hl hn))
    (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n)
    (SFBounds.VBchain (hS S) S.mT S.k G U0) (fun l _ => SFBounds.VBchain_mem _ _ _ G hGc U0 hU0 l)
    (fun l hl ρ x hx _ _ => by
      have hlk : l < S.k := lt_of_lt_of_le hl hn
      show SFBounds.VBchain (hS S) S.mT S.k G U0 (l + 1) ρ _ = _
      simp only [SFBounds.VBchain]
      rw [LevelsBridge.up_img (hS S) S.mT S.k _ l hlk (LevelsBridge.base_up (hS S) S.mT S.k _ n l hl hlk) x hx])
    (10 * α) (by positivity) (by linarith)
    (fun μ' ν' x hx => by
      obtain ⟨-, q0, q1, q2, q3⟩ := hx
      have e1 := img_add_single S y x μ'
      have e2 := img_add_single S y x ν'
      have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
          (x + Lz (hS S) ^ 0 • Pi.single μ' 1 + Lz (hS S) ^ 0 • Pi.single ν' 1) =
          img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
            unit _ μ' + unit _ ν' := by
        rw [img_add_single, img_add_single]
      have hp := hSW.1 μ' ν' _ (hQ x q0) (e1 ▸ hQ _ q1) (e2 ▸ hQ _ q2) (e3 ▸ hQ _ q3)
      rw [hLr]
      exact hp)
  rw [hP, ← baseOf_top (hS S) S.mT S.k n y]
  linarith [hR.1, hR.2]

section Cone

open SFBounds BoxGeometry BlockPaths AxialReference AverageHolo SFCov

/-- **The averaging conditions on the cone of a bond over moved levels**: if, on the region of the bond
`(κ₀, base_n)` of `T^{(n)}`, the levels of `W` are moves `e^{iB_l}V_l` of gauge fields `V_l` with `‖B_l‖ ≤ t`, and
the plaquettes of `V_l` in the averaging boxes are at most `α₀`, then the logarithm conditions `QGood1` of the cone
hold for small `α₀, t` (`core_good` at every box, `goodAt_local` and `loopsGood_local` to pass to the levels of
`W`). This is the argument of `QGood1_of_region_active` with the levels `V_l` in place of the trivial field. -/
theorem qgood1_of_levels [NeZero N] (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k : ℕ), (∀ l, l < k → 4 * h + 4 ≤ nn h m k l) →
      ∀ (n : ℕ), n ≤ k → ∀ (κ0 : Fin 4) (c0 : Fin 4 → ℤ) (W : Config N (nn h m k 0))
      (V : ∀ l, Config N (nn h m k l)) (B : ∀ l, Fin 4 → Site (nn h m k l) → Mat) (α₀ t : ℝ),
      (∀ l, (V l).IsGaugeField) → 0 ≤ α₀ → 0 ≤ t → α₀ ≤ c → t ≤ c →
      (∀ l < n, ∀ ρ x, RB h n κ0 (l + 1) x ρ → ∀ μ' ν' z,
        PlaqIn (boxR (img h (LevelsBridge.baseOf h m k c0 n l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
        hs (((plaq (V l) μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
      (∀ l ≤ n, ∀ ρ x, RB h n κ0 l x ρ →
        Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) W l ρ
            (img h (LevelsBridge.baseOf h m k c0 n l) l x) =
          moveC (V l) (B l) ρ (img h (LevelsBridge.baseOf h m k c0 n l) l x) ∧
        ‖B l ρ (img h (LevelsBridge.baseOf h m k c0 n l) l x)‖ ≤ t) →
      QGood1 h m k W n κ0 (LevelsBridge.baseOf h m k c0 n n) := by
  classical
  have hcg : ∀ μ : Fin 4, ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
          GoodAt (moveC U A') y h ∧ GoodAt (moveC U A') (cPlus y μ h) h ∧ LoopsGood (moveC U A') y μ h ∧
          ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → B ρ z = 0) →
            Qlin (moveC U A') y μ h B = 0 := fun μ => core_good (N := N) h μ
  choose c2f hc2f hcgf using hcg
  set c2 := min (min (c2f 0) (c2f 1)) (min (c2f 2) (c2f 3))
  have hc2 : 0 < c2 := lt_min (lt_min (hc2f 0) (hc2f 1)) (lt_min (hc2f 2) (hc2f 3))
  have hc2le : ∀ μ, c2 ≤ c2f μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c2, hc2, ?_⟩
  intro m k hn n hnk κ0 c0 W V B α₀ t hV hα₀ ht hα₀c htc hPl hAg
  set base : ∀ l, Site (nn h m k l) := LevelsBridge.baseOf h m k c0 n
  have himg : ∀ l x' (w : Site (nn h m k l)), Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), Lat (Lz h) l x' → Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l, l < k → ∀ x' (w : Site (nn h m k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hlk x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l hlk) hw ν, smul_add, add_assoc]
  -- the bonds of an averaging box are bonds of the region of the level below
  have hbox : ∀ l, l < n → ∀ κ x', Lat (Lz h) (l + 1) x' → Rg h n κ0 (l + 1) x' →
      Rg h n κ0 (l + 1) (x' + Lz h ^ (l + 1) • Pi.single κ 1) →
      ∀ ν z, BoxBond (img h (base l) l x') h κ ν z →
        Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) W l ν z = moveC (V l) (B l) ν z ∧
        ‖B l ν z‖ ≤ t := by
    intro l hl κ x' hx' h1 h2 ν z hb
    have hlk : l < k := lt_of_lt_of_le hl hnk
    have hx'l : Lat (Lz h) l x' := fun σ => (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
    rw [himg l x' z hx'l]
    refine hAg l hl.le ν _ ⟨hlatv l x' _ hx'l, rg_box h1 h2 hb.1, ?_⟩
    rw [hsucc l hlk x' z κ ν hb.1]
    exact rg_box h1 h2 hb.2
  have key : ∀ l, l ≤ n → ∀ κ x', Lat (Lz h) l x' → Rg h n κ0 l x' →
      Rg h n κ0 l (x' + Lz h ^ l • Pi.single κ 1) → QGood1 h m k W l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _ _; trivial
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hln : l < n := by omega
        have hlk : l < k := lt_of_lt_of_le hln hnk
        have hup := LevelsBridge.up_img h m k base l hlk
          (LevelsBridge.base_up h m k c0 n l hln hlk) x' hx'
        have hx'l : Lat (Lz h) l x' := fun σ => (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        have h42 : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l hlk)
        have hcore := hcgf κ (V l) (hV l) (hn l hlk) (img h (base l) l x') α₀ t hα₀ ht
          (hα₀c.trans (hc2le κ)) (htc.trans (hc2le κ)) (hPl l hln κ x' ⟨hx', h1, h2⟩) (B l)
          (fun ρ z hz => (hbox l hln κ x' hx' h1 h2 ρ z hz).2)
        have hEq : ∀ ν z, BoxBond (img h (base l) l x') h κ ν z →
            Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) W l ν z = moveC (V l) (B l) ν z :=
          fun ν z hz => (hbox l hln κ x' hx' h1 h2 ν z hz).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hup]
          exact (goodAt_local h42 fun ν z hz hz' => hEq ν z ⟨Or.inl hz, Or.inl hz'⟩).2 hcore.1
        · rw [hup]
          exact (goodAt_local h42 fun ν z hz hz' =>
            hEq ν z ⟨Or.inr (bp_of_bm_plus h42 hz), Or.inr (bp_of_bm_plus h42 hz')⟩).2 hcore.2.1
        · rw [hup]
          exact (loopsGood_local h42 fun ν z hz hz' => hEq ν z ⟨hz, hz'⟩).2 hcore.2.2.1
        · intro ρ z hb
          rw [hup] at hb
          rw [himg l x' z hx'l]
          refine ih hln.le ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
          rw [hsucc l hlk x' z κ ρ hb.1]
          exact rg_box h1 h2 hb.2
  have h0 := key n le_rfl κ0 0 (fun σ => dvd_zero _) (rg_top0 h n κ0) (rg_top1 h n κ0)
  rwa [img_zero'] at h0

end Cone

/-- **The levels of the moved configuration over `U₀`** at a bond whose blocks lie in `Q`
(`admissiblePair_order_levels` with the numbers `10α`, `α₁` and no second move), for `𝐔 = e^{iA''}U₀` small on
`Q`: only the plaquettes of `U₀` and the bound on `A''` enter. -/
theorem ulf_order [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (_hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₂ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → 10 * α ≤ δ → α ≤ 1 / 512 →
      α₁ ≤ δ → PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        RetainedAdmissiblePair.AdmissiblePairOrderLevels G S U0 A'' 0 n μ (cOf (hS S) S.mT S.k y)
          (10 * α) α₁ 0 C₂ := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := RetainedAdmissiblePair.admissiblePair_order_levels G hGc h hh
  refine ⟨δ, C₂, hδ, hC₂, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hα10 hα512 hα₁δ hSW μ y hy hy'
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hLpos : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hQ : ∀ x, Rg (hS S) n μ 0 x →
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
    fun x hx => img_mem_of_blocks S hn hy hy' hx
  have hval := hSW.2.2.1
  exact hOrd S hSh U0 hU0 n hn μ (cOf (hS S) S.mT S.k y) (10 * α) α₁ 0
    (fun l hl => four_h_le_nn S (lt_of_lt_of_le hl hn)) (by positivity) hα10 hα₁ hα₁δ le_rfl hδ.le
    (fun μ' ν' x _ h0 h1 h2 h3 => by
      have e1 := img_add_single' S y x μ'
      have e2 := img_add_single' S y x ν'
      have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
          (x + Pi.single μ' 1 + Pi.single ν' 1) =
          img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
            unit _ μ' + unit _ ν' := by
        rw [img_add_single', img_add_single']
      have hp := hSW.1 μ' ν' _ (hQ x h0) (e1 ▸ hQ _ h1) (e2 ▸ hQ _ h2) (e3 ▸ hQ _ h3)
      rw [hLr]
      exact hp)
    A'' 0
    (fun ρ x hx => by
      have hb := hval ρ _ (hQ x hx.2.1) (by rw [← img_add_single]; exact hQ _ hx.2.2)
      rw [hLr, ← div_eq_mul_inv, le_div_iff₀ hLpos, mul_comm]
      exact hb)
    (fun ρ x _ => by simp)

/-- **The logarithm conditions of the cone** of a bond whose blocks lie in `Q`, at `𝐔 = e^{iA''}U₀` small on `Q`
(`qgood1_of_levels` over the chart levels, with the bounds of `ulf_order`). -/
theorem ulf_qgood [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        SFCov.QGood1 (hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := ulf_order G hGc hN h hh
  obtain ⟨cq, hcq, hQG⟩ := qgood1_of_levels (N := N) h
  set K : ℝ := 4 * (2 * C₂ + 5) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (δ / 10) (min (1 / 5120) (min (cq / 20) (cq / K))),
    lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have s1 : α + α₁ ≤ δ / 10 := hsmall.le.trans (min_le_left _ _)
  have s2 : α + α₁ ≤ 1 / 5120 := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : α + α₁ ≤ cq / 20 :=
    hsmall.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s4 : α + α₁ ≤ cq / K :=
    hsmall.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hO := hOrd S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ (by linarith) (by linarith) (by linarith) hSW μ y hy hy'
  subst hSh
  have hL1 : (1 : ℝ) ≤ (((2 * hS S + 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
  have hinv : ∀ j : ℕ, ((((2 * hS S + 1 : ℕ) : ℝ)) ^ j)⁻¹ ≤ 1 := fun j =>
    inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hinv2 : ∀ j : ℕ, (((((2 * hS S + 1 : ℕ) : ℝ)) ^ 2)⁻¹) ^ j ≤ 1 := fun j =>
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hα₁K : K * α₁ ≤ cq := by
    have := (le_div_iff₀ hK0).1 (show α₁ ≤ cq / K by linarith)
    linarith
  have hq := hQG S.mT S.k (fun l hl => four_h_le_nn S hl) n hn μ (cOf (hS S) S.mT S.k y) (AverageHolo.moveC U0 A'')
    (SFBounds.VBchain (hS S) S.mT S.k G U0) (RetainedAdmissiblePair.rawBaseLevelForm S G U0 A'')
    (20 * α) (K * α₁) (fun l => (SFBounds.VBchain_mem _ _ _ G hGc U0 hU0 l).gauge) (by positivity)
    (by positivity) (by linarith) hα₁K
    (fun l hl ρ x hx μ' ν' z hz => by
      have hb := hO.1.2.1 l hl ρ x hx μ' ν' z hz
      have := hinv2 (n - l)
      nlinarith)
    (fun l hl ρ x hx => by
      obtain ⟨he, hb, -, -⟩ := hO.2.2.1 l hl ρ x hx
      refine ⟨he, hb.trans ?_⟩
      have := hinv (n - l)
      have : 0 ≤ K * α₁ := by positivity
      calc 4 * (2 * C₂ + 5) * α₁ * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ (n - l))⁻¹ ≤ 4 * (2 * C₂ + 5) * α₁ * 1 := by
            gcongr
        _ = K * α₁ := by rw [hK, mul_one])
  rwa [baseOf_top] at hq

/-- **`X(c)` is holomorphic in `A''`** for the fixed gauge field `U₀`: `B ↦ Mⁿ(e^{iB}U₀)(c)` is holomorphic at
`A''` (`Mpow_analyticAt_active` under `ulf_qgood`), and `Log` is holomorphic at the ratio
`Mⁿ(𝐔)(c)Mⁿ(U₀)(c)⁻¹ = e^{iX(c)}`, which is within `1` of `id` (`ulf_decomp`). -/
theorem ulf_analytic [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        AnalyticAt ℂ (fun B => ulfX S n U0 B μ y) A'' := by
  obtain ⟨cq, hcq, hQG⟩ := ulf_qgood G hGc hN h hh
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  refine ⟨min cq (min c₁ (1 / (2 * (C + 1)))), lt_min hcq (lt_min hc₁ (by positivity)), ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have s1 : α + α₁ < cq := hsmall.trans_le (min_le_left _ _)
  have s2 : α + α₁ < c₁ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : α + α₁ ≤ 1 / (2 * (C + 1)) := hsmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hW, hXn, -⟩ := hDec S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ s2 hSW μ y hy hy'
  have hM := SFAnalytic.Mpow_analyticAt_active (fun B => AverageHolo.moveC U0 B)
    (fun ν z => RelativeAverage.moveC_analyticAt U0 A'' ν z) (fun l hl => four_h_le_nn S hl) n hn μ y
    (hQG S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ s1 hSW μ y hy hy')
  have hXs : ‖ulfX S n U0 A'' μ y‖ < Real.log 2 := by
    have h2 : C * α₁ ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 s3
      nlinarith [mul_nonneg hα hC]
    linarith [Real.log_two_gt_d9]
  have hratio : (((Vq (hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y : GLN) : Mat) *
      (((Vq (hS S) S.mT S.k U0 n μ y)⁻¹ : GLN) : Mat)) = NormedSpace.exp (Complex.I • ulfX S n U0 A'' μ y) := by
    rw [← Units.val_mul, hW, mul_assoc, mul_inv_cancel, mul_one, expU_val]
  have hlog : AnalyticAt ℂ (LogM (N := N))
      ((((Vq (hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y : GLN) : Mat) *
        (((Vq (hS S) S.mT S.k U0 n μ y)⁻¹ : GLN) : Mat))) := by
    refine analyticOnNhd_LogM _ ?_
    rw [Set.mem_ofPred_eq, hratio]
    exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; exact hXs)
  have hF : AnalyticAt ℂ (fun B : Form1 N (SequenceAverages.N0 S) =>
      (((Vq (hS S) S.mT S.k (AverageHolo.moveC U0 B) n μ y : GLN) : Mat) *
        (((Vq (hS S) S.mT S.k U0 n μ y)⁻¹ : GLN) : Mat))) A'' := hM.mul analyticAt_const
  have e : (fun B => ulfX S n U0 B μ y) = fun B : Form1 N (SequenceAverages.N0 S) =>
      (1 / Complex.I) • LogM ((((Vq (hS S) S.mT S.k (AverageHolo.moveC U0 B) n μ y : GLN) : Mat) *
        (((Vq (hS S) S.mT S.k U0 n μ y)⁻¹ : GLN) : Mat))) := by
    funext B
    simp only [ulfX, RetainedAdmissiblePair.unitRatioExponent, Units.val_mul]
  rw [e]
  exact (hlog.comp_of_eq hF rfl).fun_const_smul (c := (1 / Complex.I : ℂ))

/-- **The plaquettes of `𝐔 = e^{iA''}U₀` on `Q`** (`cor:moved-plaquette` at the gauge field `U₀`, with the
plaquettes of `U₀` from `smallWith_plaq`): `|𝐔(∂p) - 1| ≤ 10(α + α₁)(a₀/a_n)²` for a plaquette with its corners
in `Q`. -/
lemma smallWith_plaq_moved (G : GaugeGroup N) (hN : 1 ≤ N) {S : SeqDom} {n : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
    (hU0 : LatticeKappa.IsGField G U0) {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hS : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁)
    (hαN : Real.sqrt N * (10 * α) ≤ 1 / 512) (hα₁' : α₁ ≤ 1 / 512)
    (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S))
    (h0 : x ∈ Q) (h1 : x + unit _ μ ∈ Q) (h2 : x + unit _ ν ∈ Q) (h3 : x + unit _ μ + unit _ ν ∈ Q) :
    hs (((plaq (AverageHolo.moveC U0 A'') μ ν x : GLN) : Mat) - 1) ≤
      10 * (α + α₁) * (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
  have hP0 := hS.1 μ ν x h0 h1 h2 h3
  obtain ⟨-, -, hval, hdiff⟩ := hS
  have h3' : x + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsq : (((S.L : ℝ) ^ 2)⁻¹) ^ n = (1 / (S.L : ℝ) ^ n) ^ 2 := by
    rw [one_div, inv_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm n 2]
  have hD : ∀ μ' ν' : Fin 4, x + unit _ μ' ∈ Q → x + unit _ ν' ∈ Q → x + unit _ μ' + unit _ ν' ∈ Q →
      ((S.L : ℝ) ^ n) ^ 2 * ‖MovedPlaquette.Dcov U0 A'' 1 μ' ν' x‖ ≤ α₁ := by
    intro μ' ν' hμ' hν' hμν'
    have := hdiff μ' μ' ν' x h0 hμ' hν' hμ' hμν'
    have hD' : MovedPlaquette.Dcov U0 A'' 1 μ' ν' x = Ad (U0 μ' x) (A'' ν' (x + unit _ μ')) - A'' ν' x := by
      simp [MovedPlaquette.Dcov]
    rw [hD']
    nlinarith [norm_nonneg (A'' μ' x), pow_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ)) n]
  have hM := MovedPlaquette.moved_plaquette G hN U0 hU0 A'' μ ν x (η := 1) (a := (S.L : ℝ) ^ n)
    (ρ := α₁) (α₀ := 10 * α) one_pos hL1 (by positivity) hα₁ (by rw [← hsq]; exact hP0)
    (hval μ x h0 h1) (hval ν _ h1 h3) (hval μ _ h2 h3') (hval ν x h0 h2)
    (hD μ ν h1 h2 h3) (hD ν μ h2 h1 h3') hαN hα₁'
  have hmove : MovedPlaquette.move U0 A'' 1 = AverageHolo.moveC U0 A'' := by
    funext ρ z; simp [MovedPlaquette.move, AverageHolo.moveC]
  rw [hmove] at hM
  have htri := hs_add_le (((plaq (AverageHolo.moveC U0 A'') μ ν x : GLN) : Mat) - ((plaq U0 μ ν x : GLN) : Mat))
    (((plaq U0 μ ν x : GLN) : Mat) - 1)
  rw [sub_add_sub_cancel] at htri
  rw [hsq] at hP0 ⊢
  nlinarith [hM.1, hM.2]

/-- **The real case**: for `B` with values in `𝔤` and `e^{iB}U₀` small on `Q`, `X(c) ∈ 𝔤`. The configuration
`e^{iB}U₀` has values in `G`, so its levels agree on the region with its chart levels (`admissiblePair_order_levels`
over the gauge field `e^{iB}U₀` itself, with the plaquettes of `smallWith_plaq_moved`), which have values in `G`;
the same holds for `U₀` (`ulf_decomp`). The ratio `Mⁿ(e^{iB}U₀)(c)Mⁿ(U₀)(c)⁻¹ = e^{iX(c)}` is an element of `G`
near `id`, and its logarithm lies in `i𝔤` (`log_mem_lie`). -/
theorem ulf_real [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (B : Form1 N (SequenceAverages.N0 S)) (α ρ : ℝ), 0 ≤ α → 0 ≤ ρ → α + ρ < c →
      PlaqWith G S n Q U0 B α ρ → (∀ ν x, B ν x ∈ G.lie) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        ulfX S n U0 B μ y ∈ G.lie := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := RetainedAdmissiblePair.admissiblePair_order_levels G hGc h hh
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨r, hr, hr4, hLog⟩ := RelativeAverage.log_mem_lie G hGc
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨min (δ / 10) (min (1 / (5120 * (Real.sqrt N + 1))) (min c₁ (r / (2 * (C + 1))))),
    lt_min (by positivity) (lt_min (by positivity) (lt_min hc₁ (by positivity))), ?_⟩
  intro S hSh n hn Q U0 hU0 B α ρ hα hρ hsmall hSW hBl μ y hy hy'
  have s1 : α + ρ ≤ δ / 10 := hsmall.le.trans (min_le_left _ _)
  have s2 : α + ρ ≤ 1 / (5120 * (Real.sqrt N + 1)) :=
    hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : α + ρ < c₁ := hsmall.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s4 : α + ρ ≤ r / (2 * (C + 1)) :=
    hsmall.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs2' : (α + ρ) * (5120 * (Real.sqrt N + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 s2
  have hα512 : α ≤ 1 / 512 := by nlinarith
  have hρ512 : ρ ≤ 1 / 512 := by nlinarith
  have hαN : Real.sqrt N * (10 * α) ≤ 1 / 512 := by nlinarith
  -- the moved configuration has values in `G`
  have hW : LatticeKappa.IsGField G (AverageHolo.moveC U0 B) := fun ν z =>
    G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hBl ν z)) (hU0 ν z)
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hQ : ∀ x, Rg (hS S) n μ 0 x →
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
    fun x hx => img_mem_of_blocks S hn hy hy' hx
  have hO := hOrd S hSh (AverageHolo.moveC U0 B) hW n hn μ (cOf (hS S) S.mT S.k y) (10 * (α + ρ)) 0 0
    (fun l hl => four_h_le_nn S (lt_of_lt_of_le hl hn)) (by positivity) (by linarith) le_rfl hδ.le le_rfl hδ.le
    (fun μ' ν' x _ h0 h1 h2 h3 => by
      have e1 := img_add_single' S y x μ'
      have e2 := img_add_single' S y x ν'
      have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
          (x + Pi.single μ' 1 + Pi.single ν' 1) =
          img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
            unit _ μ' + unit _ ν' := by
        rw [img_add_single', img_add_single']
      have hp := smallWith_plaq_moved G hN hU0 hSW hα hρ hαN hρ512 μ' ν' _
        (hQ x h0) (e1 ▸ hQ _ h1) (e2 ▸ hQ _ h2) (e3 ▸ hQ _ h3)
      rw [hLr]
      exact hp)
    0 0 (fun ρ x _ => by simp) (fun ρ x _ => by simp)
  have hrb := rb_top (hS S) n μ
  obtain ⟨hVW, -⟩ := hO.1.1 n le_rfl μ 0 hrb
  simp only [img_zero', baseOf_top] at hVW
  have hWG : Vq (hS S) S.mT S.k (AverageHolo.moveC U0 B) n μ y ∈ G.carrier := by
    change RetainedGauge.averaged S (AverageHolo.moveC U0 B) n μ y ∈ G.carrier
    rw [hVW]
    exact SFBounds.VBchain_mem _ _ _ G hGc _ hW n μ y
  obtain ⟨hdec, hXn, hV0⟩ := hDec S hSh n hn Q U0 hU0 B α ρ hα hρ s3 hSW μ y hy hy'
  have hVG : Vq (hS S) S.mT S.k U0 n μ y ∈ G.carrier := by
    rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hU0 n μ y
  -- the ratio is an element of `G` near `id`
  set R : GLN := Vq (hS S) S.mT S.k (AverageHolo.moveC U0 B) n μ y * (Vq (hS S) S.mT S.k U0 n μ y)⁻¹ with hR
  have hRG : R ∈ G.carrier := G.carrier.mul_mem hWG (G.carrier.inv_mem hVG)
  have hRexp : (R : Mat) = NormedSpace.exp (Complex.I • ulfX S n U0 B μ y) := by
    rw [hR, hdec, mul_assoc, mul_inv_cancel, mul_one, expU_val]
  have hs4 : (α + ρ) * (2 * (C + 1)) ≤ r := (le_div_iff₀ (by positivity)).1 s4
  have hCρ : 2 * (C * ρ) ≤ r := by nlinarith [mul_nonneg hα hC]
  set Z : Mat := Complex.I • ulfX S n U0 B μ y with hZ
  have hZn : ‖Z‖ ≤ C * ρ := by rw [hZ, CoreLean.norm_I_smul]; exact hXn
  have hZ1 : ‖Z‖ ≤ 1 := by linarith
  have hRn : ‖(R : Mat) - 1‖ ≤ r := by
    rw [hRexp]
    have hq := norm_exp_sub_one_sub_le Z hZ1
    have hsq : ‖Z‖ ^ 2 ≤ ‖Z‖ := by nlinarith [norm_nonneg Z]
    have := norm_add_le (NormedSpace.exp Z - 1 - Z) Z
    rw [sub_add_cancel] at this
    linarith
  exact (hLog R hRG r hRn le_rfl).1

open scoped Matrix in
/-- The Hermitian parts of `A + iB` (`A`, `B` Hermitian) have norms at most `‖A + iB‖`. -/
lemma herm_parts_le {A B : Mat} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ‖A‖ ≤ ‖A + Complex.I • B‖ ∧ ‖B‖ ≤ ‖A + Complex.I • B‖ := by
  have hH : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA, hB, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hn : ‖(A + Complex.I • B)ᴴ‖ = ‖A + Complex.I • B‖ := Matrix.l2_opNorm_conjTranspose _
  have eA : A = (1 / 2 : ℂ) • ((A + Complex.I • B) + (A + Complex.I • B)ᴴ) := by
    rw [hH]; module
  have eB : B = (1 / (2 * Complex.I) : ℂ) • ((A + Complex.I • B) - (A + Complex.I • B)ᴴ) := by
    rw [hH, add_sub_sub_cancel, ← two_smul ℂ (Complex.I • B), smul_smul, smul_smul]
    field_simp
    rw [one_smul]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [eA]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [hn]; norm_num; linarith
  · conv_lhs => rw [eB]
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    rw [hn, norm_div, norm_mul, Complex.norm_I]; norm_num; linarith

open scoped Matrix in
/-- **The complex line through the real parts**: if `A'' = A₁ + iA₂` with `A₁, A₂` with values in `𝔤` and
`e^{iA''}U₀` is small on `Q` with `(α, α₁)`, then `e^{i(A₁ + tA₂)}U₀` is small on `Q` with `(α, 3α₁)` for
`|t| ≤ 2`: the values and the covariant differences of `A₁ + tA₂` are combinations of the Hermitian parts of those
of `A''` (`herm_parts_le`). -/
lemma smallWith_line (G : GaugeGroup N) (hGc : IsClosed G.mats) {S : SeqDom} {n : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
    (hU0 : LatticeKappa.IsGField G U0) {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hSW : PlaqWith G S n Q U0 A'' α α₁) (A₁ A₂ : Form1 N (SequenceAverages.N0 S))
    (hA₁ : ∀ ν x, A₁ ν x ∈ G.lie) (hA₂ : ∀ ν x, A₂ ν x ∈ G.lie)
    (hAe : ∀ ν x, A'' ν x = A₁ ν x + Complex.I • A₂ ν x) (t : ℂ) (ht : ‖t‖ ≤ 2) :
    PlaqWith G S n Q U0 (A₁ + t • A₂) α (3 * α₁) := by
  have hLI := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨hPq, -, hval, hdiff⟩ := hSW
  have hLn : (0 : ℝ) ≤ (S.L : ℝ) ^ n := by positivity
  -- the value at a bond
  have hP : ∀ ν x, ‖(A₁ + t • A₂) ν x‖ ≤ 3 * ‖A'' ν x‖ := fun ν x => by
    obtain ⟨h1, h2⟩ := herm_parts_le (hA₁ ν x).1 (hA₂ ν x).1
    rw [← hAe] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply]
    calc ‖A₁ ν x + t • A₂ ν x‖ ≤ ‖A₁ ν x‖ + ‖t‖ * ‖A₂ ν x‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖A'' ν x‖ + 2 * ‖A'' ν x‖ := by gcongr
      _ = 3 * ‖A'' ν x‖ := by ring
  -- the covariant difference
  have hDf : ∀ μ' ν x, ‖Ad (U0 μ' x) ((A₁ + t • A₂) ν (x + unit _ μ')) - (A₁ + t • A₂) ν x‖ ≤
      3 * ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ := fun μ' ν x => by
    set D₁ := Ad (U0 μ' x) (A₁ ν (x + unit _ μ')) - A₁ ν x
    set D₂ := Ad (U0 μ' x) (A₂ ν (x + unit _ μ')) - A₂ ν x
    have hH₁ : D₁ᴴ = D₁ := by
      rw [Matrix.conjTranspose_sub, (G.Ad_mem_lie (hU0 μ' x) (hA₁ ν _)).1, (hA₁ ν x).1]
    have hH₂ : D₂ᴴ = D₂ := by
      rw [Matrix.conjTranspose_sub, (G.Ad_mem_lie (hU0 μ' x) (hA₂ ν _)).1, (hA₂ ν x).1]
    have eD : Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x = D₁ + Complex.I • D₂ := by
      rw [hAe, hAe, Ad_add, Ad_smul]; simp only [D₁, D₂]; module
    have eP : Ad (U0 μ' x) ((A₁ + t • A₂) ν (x + unit _ μ')) - (A₁ + t • A₂) ν x = D₁ + t • D₂ := by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [Ad_add, Ad_smul]; simp only [D₁, D₂]; module
    obtain ⟨h1, h2⟩ := herm_parts_le hH₁ hH₂
    rw [← eD] at h1 h2
    rw [eP]
    calc ‖D₁ + t • D₂‖ ≤ ‖D₁‖ + ‖t‖ * ‖D₂‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ +
          2 * ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ := by gcongr
      _ = _ := by ring
  refine ⟨hPq, fun ν x => ?_, fun μ x h0 h1 => ?_, fun μ μ' ν x h0 h1 h2 h3 h4 => ?_⟩
  · show A₁ ν x + t • A₂ ν x ∈ G.lieC
    exact (GaugeGroup.lieCSubmodule hLI).add_mem (GaugeGroup.lie_subset_lieC (hA₁ ν x))
      ((GaugeGroup.lieCSubmodule hLI).smul_mem t (GaugeGroup.lie_subset_lieC (hA₂ ν x)))
  · have := hval μ x h0 h1
    nlinarith [hP μ x]
  · have := hdiff μ μ' ν x h0 h1 h2 h3 h4
    have hL2 : (0 : ℝ) ≤ ((S.L : ℝ) ^ n) ^ 2 := by positivity
    nlinarith [hP μ x, hDf μ' ν x, mul_le_mul_of_nonneg_left (hDf μ' ν x) hL2,
      mul_le_mul_of_nonneg_left (hP μ x) hLn]

open scoped Topology in
/-- **`X(c) ∈ 𝔤^c`** (`prop:relative-average`(vi) in the form used here): on the complex line
`t ↦ A₁ + tA₂` through the Hermitian parts of `A'' = A₁ + iA₂`, the function `(1 - π)X(c)` is holomorphic for
`|t| < 2` (`ulf_analytic`, `smallWith_line`) and vanishes at real `t` (`ulf_real`), hence at `t = i`. -/
theorem ulf_lieC [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        ulfX S n U0 A'' μ y ∈ G.lieC := by
  have hLI := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨ca, hca, hAn⟩ := ulf_analytic G hGc hN h hh
  obtain ⟨cr, hcr, hRe⟩ := ulf_real G hGc hN h hh
  refine ⟨min (ca / 3) (cr / 3), lt_min (by positivity) (by positivity), ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have s1 : α + 3 * α₁ < ca := by
    have := hsmall.trans_le (min_le_left _ _); linarith
  have s2 : α + 3 * α₁ < cr := by
    have := hsmall.trans_le (min_le_right _ _); linarith
  have hA''l : ∀ ν x, A'' ν x ∈ G.lieC := hSW.2.1
  choose A₁ hA₁ A₂ hA₂ hAe using fun ν x => hA''l ν x
  set PA : Form1 N (SequenceAverages.N0 S) := fun ν x => A₁ ν x with hPA
  set PB : Form1 N (SequenceAverages.N0 S) := fun ν x => A₂ ν x with hPB
  set p : ℂ → Form1 N (SequenceAverages.N0 S) := fun t => PA + t • PB with hp
  have hline : ∀ t : ℂ, ‖t‖ ≤ 2 → PlaqWith G S n Q U0 (p t) α (3 * α₁) := fun t ht =>
    smallWith_line G hGc hU0 hSW PA PB (fun ν x => hA₁ ν x) (fun ν x => hA₂ ν x) (fun ν x => hAe ν x) t ht
  set g : ℂ → Mat := fun t => ulfX S n U0 (p t) μ y - piL hLI (ulfX S n U0 (p t) μ y) with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 2) := fun t ht => by
    have ht2 : ‖t‖ ≤ 2 := (mem_ball_zero_iff.1 ht).le
    have hA := hAn S hSh n hn Q U0 hU0 (p t) α (3 * α₁) hα (by positivity) s1 (hline t ht2) μ y hy hy'
    have hpd : DifferentiableAt ℂ p t := (differentiableAt_const PA).add (differentiableAt_id.smul_const PB)
    have hF : DifferentiableAt ℂ (fun s => ulfX S n U0 (p s) μ y) t := hA.differentiableAt.comp t hpd
    exact (hF.sub ((piL hLI).differentiableAt.comp t hF)).differentiableWithinAt
  -- `g` vanishes at the real points of the segment
  have hg_real : ∀ s : ℝ, |s| < 1 → g s = 0 := fun s hs => by
    have hmem : ∀ ν x, p s ν x ∈ G.lie := fun ν x =>
      GaugeGroup.add_mem_lie hGc (hA₁ ν x) (G.smul_mem_lie (hA₂ ν x) s)
    have hsn : ‖(s : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hR := hRe S hSh n hn Q U0 hU0 (p s) α (3 * α₁) hα (by positivity) s2 (hline s hsn) hmem μ y hy hy'
    show ulfX S n U0 (p s) μ y - piL hLI (ulfX S n U0 (p s) μ y) = 0
    rw [show piL hLI (ulfX S n U0 (p s) μ y) = ulfX S n U0 (p s) μ y from
      piProj_self hLI (GaugeGroup.lie_subset_lieC hR), sub_self]
  -- the identity theorem on the disc
  have han := hgd.analyticOnNhd Metric.isOpen_ball
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), g t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set s : ℝ := min (ε / 2) (1 / 2)
    have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
    refine ⟨(s : ℂ), hεU ⟨?_, ?_⟩, hg_real s ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact hs0.ne'
    · rw [abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 2).isPreconnected
    (Metric.mem_ball_self (by norm_num)) hfreq
  have hI : g Complex.I = 0 := hzero (by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num)
  have hpI : p Complex.I = A'' := by
    funext ν x
    simp only [hp, hPA, hPB, Pi.add_apply, Pi.smul_apply]
    exact (hAe ν x).symm
  rw [hg] at hI
  simp only [hpI] at hI
  have : ulfX S n U0 A'' μ y = piL hLI (ulfX S n U0 A'' μ y) := sub_eq_zero.1 hI
  rw [this]
  exact proj_mem hLI _

/-- **`lem:unit-local-field`** (core l. 10556), for a closed gauge group `G ⊆ U(N)`: the decomposition
`Mⁿ(𝐔)(c') = e^{iX(c')}Mⁿ(U₀)(c')` with `X(c') ∈ 𝔤^c`, `‖X(c')‖ ≤ C_avα₁`, `X(c')` holomorphic in `A''`
(`ulf_decomp`, `ulf_lieC`, `ulf_analytic`), and `|Mⁿ(U₀)(∂p) - 1| ≤ 20α` (`ulf_plaq`). The exponent is the one
function `X(A'')(c') = (1/i)Log(Mⁿ(e^{iA''}U₀)(c')Mⁿ(U₀)(c')⁻¹)` (`ulfX`). -/
theorem unitLocalField (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) : UnitLocalFieldStatement G := by
  have : NeZero N := ⟨by omega⟩
  intro L₀ hL₀
  have hh : 1 ≤ (L₀ - 1) / 2 := by omega
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN ((L₀ - 1) / 2) hh
  obtain ⟨c₂, hc₂, hPl⟩ := ulf_plaq G hGc hN ((L₀ - 1) / 2) hh
  obtain ⟨c₃, hc₃, hAn⟩ := ulf_analytic G hGc hN ((L₀ - 1) / 2) hh
  obtain ⟨c₄, hc₄, hLie⟩ := ulf_lieC G hGc hN ((L₀ - 1) / 2) hh
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄)) (1 / 512), C,
    lt_min (lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)) (by norm_num), hC, ?_⟩
  intro S n hSL hn c U0 hU0
  have hSh : hS S = (L₀ - 1) / 2 := by simp only [hS, hSL]
  refine ⟨ulfX S n U0, fun A'' α α₁ hα hα₁ hsmall' hSW' => ?_⟩
  have hsmall : α + α₁ < min (min c₁ c₂) (min c₃ c₄) := hsmall'.trans_le (min_le_left _ _)
  have hSW := smallWith_plaqWith G hN hSW' hα (by linarith [hsmall'.trans_le (min_le_right _ _)])
  refine ⟨fun μ y hy hy' => ?_, fun μ ν y h0 h1 h2 h3 => ?_⟩
  · have s1 : α + α₁ < c₁ := hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have s3 : α + α₁ < c₃ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have s4 : α + α₁ < c₄ := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hdec, hXn, -⟩ := hDec S hSh n hn _ U0 hU0 A'' α α₁ hα hα₁ s1 hSW μ y hy hy'
    exact ⟨hdec, hLie S hSh n hn _ U0 hU0 A'' α α₁ hα hα₁ s4 hSW μ y hy hy', hXn,
      hAn S hSh n hn _ U0 hU0 A'' α α₁ hα hα₁ s3 hSW μ y hy hy'⟩
  · have s2 : α + α₁ < c₂ := hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact hPl S hSh n hn _ U0 hU0 A'' α α₁ hα hα₁ s2 hSW μ ν y h0 h1 h2 h3

end RetainedUnit
end CoreLean

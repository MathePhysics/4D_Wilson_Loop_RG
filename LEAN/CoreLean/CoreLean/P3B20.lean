module

public import CoreLean.P3B19
public import CoreLean.P3B16

@[expose] public section

/-! # `lem:layer-pair`(i), P3B20: the bound `eq:layer-pair-field` of the form `𝓗`

For every chart `d`, at the deviation `B` (with `‖B‖_∞ < C_dε₁` and values in `𝔤^c`) the chart's `move`
(`lem:support-moved-minimiser`) gives `‖𝓗‖_{∞,*} + ‖D𝓗‖ ≤ C_mm‖B‖_∞`, the norms weighted by the units `ℓ(x)` of the
layers of `𝖲_Y` (`landauFieldNorm` with the weight `1`). At the sites of `Y^{∼-1}` these units are those of `S`
(`sc_eq_of_tildeNeg`): `ℓ(x)‖𝓗(x)‖ + ℓ(x)²‖∇𝓗(x)‖ ≤ 2C_mm‖B‖_∞`.
* `sc_eq_of_iff`, `sc_eq_of_tildeNeg`, `le_landauValueNorm`, `landauValueNorm_nonneg`, `layerPair_field`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem sc_eq_of_iff {M : ℕ} [NeZero M] (D₁ D₂ : Blocks.DomSeq M) (hk : D₁.k = D₂.k) (x : Site M)
    (h : ∀ j, x ∈ D₁.Ω j ↔ x ∈ D₂.Ω j) : D₁.sc x = D₂.sc x := by
  apply le_antisymm
  · exact (D₂.mem_iff x _).1 ((h _).1 (D₁.mem_sc x))
  · exact (D₁.mem_iff x _).1 ((h _).2 (D₂.mem_sc x))

/-- At the sites of `Y^{∼-1}` the scales of `𝖲_Y` are those of `S`. -/
theorem sc_eq_of_tildeNeg {G : GaugeGroup N} {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y →
      TY.toDomSeq.sc x = S.toDomSeq.sc x := by
  intro SY TY x hx
  refine sc_eq_of_iff TY.toDomSeq S.toDomSeq rfl x fun j => ?_
  change TY.ef x ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y j ↔ S.ef x ∈ S.Ω j
  constructor
  · exact fun h => localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y j h
  · intro h
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; unfold localisedDomain; simp only [if_true]; exact mem_univ _
    · by_cases hj : j ≤ n + 1
      · exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hx hpos hj h
      · exfalso
        have h2 : S.Ω j ⊆ S.Ω (n + 2) := S.Ω_anti (by omega)
        rw [hS2] at h2
        exact h2 h

theorem le_landauValueNorm {S : SeqDom} {ι : Type*} [Fintype ι] (w : Bp S → ℝ) (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (i : ι) (x : Site (SequenceAverages.N0 S)) :
    landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖ ≤ landauValueNorm w σ f := by
  have hset : {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖} =
      Set.range (fun p : ι × Site (SequenceAverages.N0 S) =>
        landauSiteWeight w p.2 * vectorBlockSpacing S p.2 ^ (-σ) * ‖f p.1 p.2‖) := by
    ext t
    constructor
    · rintro ⟨i, x, rfl⟩; exact ⟨(i, x), rfl⟩
    · rintro ⟨⟨i, x⟩, rfl⟩; exact ⟨i, x, rfl⟩
  unfold landauValueNorm
  rw [hset]
  exact le_csSup (Set.finite_range _).bddAbove ⟨(i, x), rfl⟩

theorem landauValueNorm_nonneg {S : SeqDom} {ι : Type*} [Fintype ι] [Nonempty ι] (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) :
    0 ≤ landauValueNorm (S := S) (fun _ => 1) σ f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_trans ?_ (le_landauValueNorm (fun _ => 1) σ f i 0)
  have := vectorBlockSpacing_pos S 0
  unfold landauSiteWeight
  positivity

/-- **The bound `eq:layer-pair-field`** (see the module documentation). -/
theorem layerPair_field (G : GaugeGroup N) (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (Q : PairSetting hG S) (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Y U V),
      (∀ c, supportDeviation hG SY Q.P Q.m₁_le Y U V c ∈ G.lieC) →
      let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
      ∀ x ∈ Ym1, ∀ μ ν, vectorBlockSpacing S x * ‖d.field μ x‖ + vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (d.field μ (x + unit _ ν)) - d.field μ x)‖ ≤
        2 * Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Y U V‖ := by
  intro SY TY Yf Ym1 U V d hBlie U₀ x hx μ ν
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, hBound, -⟩ := hAll (supportDeviation hG SY Q.P Q.m₁_le Y U V) d.small hBlie
  have hsc : TY.toDomSeq.sc x = S.toDomSeq.sc x := sc_eq_of_tildeNeg S n Q hn hS2 h27 hmc hM Y x hx
  have hvb : vectorBlockSpacing TY x = vectorBlockSpacing S x := by
    unfold vectorBlockSpacing; rw [hsc]; rfl
  set A := retainedSupportMovedForm hG Yf (retainedSupportInner SY Q.P.m₁ Q.P.R₁ Y) d.hΩ
    (supportedConfigValue TY Yf d.U₀) (supportData hG SY Q.P Q.m₁_le Y U) d.D d.F₀
    (supportDeviation hG SY Q.P Q.m₁_le Y U V) with hA
  have hfield : d.field = A := rfl
  have h1 := le_landauValueNorm (S := TY) (fun _ => 1) (-1) A μ x
  have h2 := le_landauValueNorm (S := TY) (fun _ => 1) (-2)
    (fun i : Fin 4 × Fin 4 => Dfw (aC TY) (supportedConfigValue TY Yf d.U₀) i.1 (A i.2)) (ν, μ) x
  have hw : landauSiteWeight (S := TY) (fun _ => 1) x = 1 := rfl
  rw [hw, one_mul, neg_neg, Real.rpow_one] at h1
  rw [hw, one_mul, neg_neg, Real.rpow_two] at h2
  have hn₁ := landauValueNorm_nonneg (S := TY) (-3)
    (Ds2 (aC TY) (supportedConfigValue TY Yf d.U₀) (D1 (aC TY) (supportedConfigValue TY Yf d.U₀) A))
  have hn₂ := landauValueNorm_nonneg (S := TY) (-3)
    (fun i => Lap (aC TY) (supportedConfigValue TY Yf d.U₀) (A i))
  have hF1 : landauValueNorm (S := TY) (fun _ => 1) (-1) A ≤
      landauFieldNorm (supportedConfigValue TY Yf d.U₀) (fun _ => 1) A := le_max_left _ _
  have hF2 : landauValueNorm (S := TY) (fun _ => 1) (-2)
      (fun i : Fin 4 × Fin 4 => Dfw (aC TY) (supportedConfigValue TY Yf d.U₀) i.1 (A i.2)) ≤
      landauFieldNorm (supportedConfigValue TY Yf d.U₀) (fun _ => 1) A := le_max_right _ _
  have hL : landauFieldNorm (supportedConfigValue TY Yf d.U₀) (fun _ => 1) A ≤
      Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Y U V‖ := by linarith
  rw [hvb] at h1 h2
  simp only at h2
  rw [hfield]
  change vectorBlockSpacing S x * ‖A μ x‖ + vectorBlockSpacing S x ^ 2 *
    ‖Dfw (aC TY) (supportedConfigValue TY Yf d.U₀) ν (A μ) x‖ ≤ _
  linarith

end CoreLean.RetainedSmallField

end

module

public import CoreLean.RegMem2
public import CoreLean.DomainPair2

@[expose] public section

/-! # `lem:regular-membership`(iv): the condition (iv) of `def:pair-space`

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`, the condition (iv): "Let `1 ⩽ m ⩽ j`, and let
`Z ⊂ X` be a union of cubes of `π_{m−1}`. We apply Lemma `lem:layer-pair` … with the numbers `α^Z₀ ≔ (a_m/a_j)²t` and
`α^Z₁ ≔ (a_m/a_j)n'` … Its hypotheses hold: `M(α^Z₀ + α^Z₁) ⩽ M(t + n') ⩽ c_dl`; for `i ⩽ m` the plaquettes of `U` on
`Z` are at most `t(a₀/a_j)² = α^Z₀(a₀/a_m)² ⩽ α^Z₀(a₀/a_i)²`; and `a_i‖A'(b)‖ ⩽ a_m‖A'(b)‖ ⩽ α^Z₁` at the bonds of
`Z` … This is `eq:regular-membership-derived`. Its right sides are at most `(a_m/a_j)·2C_dl(t + n') ⩽ (a_m/a_j)α₀` …;
so `eq:pair-space-derived` holds."

For a pair on the bonds of `X` with the real part `U` (with values in `G`), the form `A'` (with values in `𝔤^c`,
`a_j‖A'‖_∞ ⩽ n'` on `X`), `𝐔 = e^{ia₀A'}U`, and the plaquettes of `U` on `X` at most `t(a₀/a_j)²`: the condition (iv) of
`def:pair-space` at the scale `j` holds with every `α₀ ⩾ 2C_dl(t + n')` (`regular_derived`), by `layer_derived_bounds`
with `n = m − 1` for each `m ⩽ j`, and the precise bounds `eq:regular-membership-derived` (`RegularDerivedBounds`,
on `Z^{∼−2}`).
* `RegularDerivedBounds`, `regular_derived`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`eq:regular-membership-derived`**: for `1 ⩽ m ⩽ j` and the unions `Z ⊂ X` of cubes of `π_{m−1}` the derived
configurations `U_{m,Z}(V; U)` and `U_{m,Z}(U; U)` are defined, and their plaquettes and currents on `Z^{∼−2}` are at
most `2C_dl((a_m/a_j)²t + (a_m/a_j)n')` times `(a₀/a_m)²` and `a_m^{−3}`. -/
def RegularDerivedBounds {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) (Cdl t n' : ℝ) (U V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
    DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U V ∧
    DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U ∧
    ∀ W : Config N (SequenceAverages.N0 S), (W = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U V ∨
        W = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq W μ ν x : Mat) - 1) ≤ 2 * Cdl * ((sp S.L S.k m / sp S.L S.k j) ^ 2 * t +
          sp S.L S.k m / sp S.L S.k j * n') * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG W μ x‖ ≤
          2 * Cdl * ((sp S.L S.k m / sp S.L S.k j) ^ 2 * t + sp S.L S.k m / sp S.L S.k j * n'))

/-- **The condition (iv) of `def:pair-space` for a regular pair** (see the module documentation). -/
theorem regular_derived (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdl Cdl : ℝ, 0 < cdl ∧ 0 < Cdl ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))) {t n' : ℝ}, 0 < t → 0 < n' →
      (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
    ∀ (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → (∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ t * (a0 S / sp S.L S.k j) ^ 2) →
      sp S.L S.k j * sup1On S X (formValue S X A') ≤ n' →
      RegularDerivedBounds S Q j X Cdl t n' (supportedConfigValue S (fineSet S X) U) (pairConfig S q) ∧
      ∀ α₀ : ℝ, 2 * Cdl * (t + n') ≤ α₀ →
        DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ (supportedConfigValue S (fineSet S X) U) (pairConfig S q) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLD⟩ := layer_derived_bounds G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, Cdl, hcdl, hCdl, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hM j hjk X t n' ht hn' hsm q U A' hUG hA'l hrep hPl hA'
  have hPre : RegularDerivedBounds S Q j X Cdl t n' (supportedConfigValue S (fineSet S X) U) (pairConfig S q) := by
    intro m hm1 hmj hmk Z hZX hZ
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hZ
    have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hspm := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
    set r := sp S.L S.k (n + 1) / sp S.L S.k j with hrdef
    have hr0 : 0 < r := div_pos hspm hspj
    have hr1 : r ≤ 1 := (div_le_one hspj).2 (Lattices.SeqDom.sp_mono S hmj)
    have hrsp : sp S.L S.k (n + 1) = r * sp S.L S.k j := by rw [hrdef]; field_simp
    set αZ₀ := r ^ 2 * t with hαZ₀
    set αZ₁ := r * n' with hαZ₁
    have hαZ₀p : 0 < αZ₀ := by positivity
    have hαZ₁p : 0 < αZ₁ := by positivity
    have hsmZ : (S.L : ℝ) ^ S.mM * (αZ₀ + αZ₁) ≤ cdl := by
      have h1 : αZ₀ + αZ₁ ≤ t + n' := by
        have : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
        nlinarith only [this, ht, hn', hr1]
      have hL : 0 ≤ (S.L : ℝ) ^ S.mM := by positivity
      exact (mul_le_mul_of_nonneg_left h1 hL).trans hsm
    -- the pair on `Z`
    set SY := localisedSeq (univSeq S n hmk) Q.P.m₁ Q.mc (n + 1) Z hmk hmc h27 with hSYdef
    set TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le) with hTYdef
    set Zf := SeqDom.ef TY ⁻¹' Z with hZfdef
    have hbX : ∀ b : supportBondSet TY Zf, (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S X) := fun b =>
      ⟨hZX b.2.1, hZX b.2.2⟩
    set AZ : supportBondSet TY Zf → Mat := fun b => formValue S X A' b.val.1 b.val.2 with hAZdef
    have hAZ : ∀ b : supportBondSet TY Zf, AZ b = A' ⟨(b.val.1, b.val.2), hbX b⟩ := fun b => by
      show formValue S X A' b.val.1 b.val.2 = _
      unfold formValue
      exact dite_eq_left (hbX b)
    have hUZ : ∀ b : supportBondSet TY Zf,
        restrictSupport TY Zf (supportedConfigValue S (fineSet S X) U) b = U ⟨(b.val.1, b.val.2), hbX b⟩ :=
      fun b => dite_eq_left (hbX b)
    have hUG' : ∀ b, restrictSupport TY Zf (supportedConfigValue S (fineSet S X) U) b ∈ G.carrier := fun b => by
      rw [hUZ]; exact hUG _
    have hAl' : ∀ b, AZ b ∈ G.lieC := fun b => by rw [hAZ]; exact hA'l _
    have hVeq : restrictSupport TY Zf (pairConfig S q) =
        supportMove (restrictSupport TY Zf (supportedConfigValue S (fineSet S X) U)) AZ := by
      funext b
      have e1 : pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), hbX b⟩ := dite_eq_left (hbX b)
      show pairConfig S q b.val.1 b.val.2 = expU ((Complex.I * aC TY) • AZ b) *
        restrictSupport TY Zf (supportedConfigValue S (fineSet S X) U) b
      rw [e1, hrep, hAZ, hUZ]
      rfl
    have hPlZ : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Z ∩ (univSeq S n hmk).Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Zf (restrictSupport TY Zf (supportedConfigValue S (fineSet S X) U)))
          μ ν x : Mat) - 1) ≤ αZ₀ * (a0 S / sp S.L S.k i) ^ 2 := fun i hi μ ν x hμν hP => by
      have hPZ : PlaqIn Zf μ ν x := ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩
      have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hZX hPZ.1, hZX hPZ.2.1, hZX hPZ.2.2.1, hZX hPZ.2.2.2⟩
      rw [plaq_restrict_eq' TY Zf (supportedConfigValue S (fineSet S X) U) hPZ]
      refine (hPl μ ν x hμν hPX).trans ?_
      have ha := a0_pos S
      have hspi := Lattices.sp_pos (k := S.k) S.Lpos i
      have h1 : t * (a0 S / sp S.L S.k j) ^ 2 = αZ₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by
        rw [hαZ₀, hrsp]; field_simp
      have h2 : (a0 S / sp S.L S.k (n + 1)) ^ 2 ≤ (a0 S / sp S.L S.k i) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha.le hspm.le)
          (div_le_div_of_nonneg_left ha.le hspi (Lattices.SeqDom.sp_mono S hi)) 2
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 hαZ₀p.le
    have hAbZ : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Zf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Z ∩ (univSeq S n hmk).Ω i)) →
        sp S.L S.k i * ‖AZ b‖ ≤ αZ₁ := fun i hi b _ => by
      rw [hAZ]
      have h1 : ‖A' ⟨(b.val.1, b.val.2), hbX b⟩‖ ≤ sup1On S X (formValue S X A') := by
        have := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
          (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (b.val.1, b.val.2)) (hbX b)
        have e : formValue S X A' b.val.1 b.val.2 = A' ⟨(b.val.1, b.val.2), hbX b⟩ := by
          unfold formValue; exact dite_eq_left (hbX b)
        simp only at this
        rw [e] at this
        exact this
      have h2 := Lattices.SeqDom.sp_mono S hi
      have h3 : sp S.L S.k j * ‖A' ⟨(b.val.1, b.val.2), hbX b⟩‖ ≤ n' :=
        (mul_le_mul_of_nonneg_left h1 hspj.le).trans hA'
      have hnn := norm_nonneg (A' ⟨(b.val.1, b.val.2), hbX b⟩)
      calc sp S.L S.k i * ‖A' ⟨(b.val.1, b.val.2), hbX b⟩‖ ≤ sp S.L S.k (n + 1) * ‖A' ⟨(b.val.1, b.val.2), hbX b⟩‖ :=
            mul_le_mul_of_nonneg_right h2 hnn
        _ = r * (sp S.L S.k j * ‖A' ⟨(b.val.1, b.val.2), hbX b⟩‖) := by rw [hrsp]; ring
        _ ≤ r * n' := mul_le_mul_of_nonneg_left h3 hr0.le
    obtain ⟨hDH, hDH₀, hW⟩ := hLD S n Q hSL hSame hϱ hmk h27 hmc hM Z hZ αZ₀ αZ₁ hαZ₀p hαZ₁p hsmZ
      (supportedConfigValue S (fineSet S X) U) (pairConfig S q) AZ hUG' hAl' hVeq hPlZ hAbZ
    exact ⟨hDH, hDH₀, hW⟩
  refine ⟨hPre, fun α₀ hα₀ m hm1 hmj hmk Z hZX hZ => ?_⟩
  obtain ⟨hDH, hDH₀, hW⟩ := hPre m hm1 hmj hmk Z hZX hZ
  refine ⟨hDH, hDH₀, fun W hWW => ?_⟩
  obtain ⟨hP, hJ⟩ := hW W hWW
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspm := Lattices.sp_pos (k := S.k) S.Lpos m
  set r := sp S.L S.k m / sp S.L S.k j with hrdef
  have hr0 : 0 < r := div_pos hspm hspj
  have hr1 : r ≤ 1 := (div_le_one hspj).2 (Lattices.SeqDom.sp_mono S hmj)
  -- `2C_dl((a_m/a_j)²t + (a_m/a_j)n') ⩽ (a_m/a_j)α₀`
  have hkey : 2 * Cdl * (r ^ 2 * t + r * n') ≤ r * α₀ := by
    have h1 : r ^ 2 * t + r * n' ≤ r * (t + n') := by
      have hp := mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hr1)) ht.le
      nlinarith only [hp]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Cdl)
    have h3 := mul_le_mul_of_nonneg_left hα₀ hr0.le
    nlinarith only [h2, h3]
  refine ⟨fun μ ν x hμν hPl' => ?_, fun μ x hx => ?_⟩
  · refine (hP μ ν x hμν hPl').trans ?_
    have hsq : 0 ≤ (a0 S / sp S.L S.k m) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right hkey hsq
  · exact (hJ μ x hx).trans hkey

end RetainedSmallField
end CoreLean

end

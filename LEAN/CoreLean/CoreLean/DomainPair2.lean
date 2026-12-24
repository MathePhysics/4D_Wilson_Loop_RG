module

public import CoreLean.DomainPair1
public import CoreLean.LP4i

@[expose] public section

/-! # `lem:domain-pair`: a representative restricted to `Y` satisfies the hypotheses of `lem:layer-pair`

BALABAN_CORE.tex (`959793639893`), `lem:domain-pair`: "let `(𝐔, 𝐉)` be the restriction to `Y` of a representative of
`𝔘^c_{n+1}(X; α₀, α₁)` with the real part `U`", and the proof of (i): "The plaquettes of `U` are at most
`α₀(a₀/a_{n+1})² ⩽ α₀(a₀/a_i)²` in the blocks of a layer `i` of `𝖲` … for which `a_i‖A'‖_∞ ⩽ α₁`".

A representative `(q, U, A')` of `𝔘^c_{n+1}(X; α₀, α₁, γ₀)` (`PairSpaceRep`), restricted to the bonds of `Y ⊂ X` of the
minimal sequence of `Y` (the localised sequence of `univSeq S n`), satisfies the hypotheses of `lem:layer-pair` for every
layer `i ⩽ n + 1`: `U` is a gauge field, `A'` has its values in `𝔤^c`, the plaquettes of `U` are at most
`α₀(a₀/a_{n+1})² ⩽ α₀(a₀/a_i)²` (conditions (i) of `def:pair-space`, `plaq_restrict_eq'`), `a_i‖A'‖ ⩽ a_{n+1}‖A'‖ ⩽ α₁`
(condition (ii)), and `e^{ia₀A'}U` is the configuration of the pair on the bonds of `Y` (the representation).
* `rep_layer_hyps`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The restriction of a representative satisfies the hypotheses of `lem:layer-pair`** at the minimal sequence of `Y`
(see the module documentation). -/
theorem rep_layer_hyps {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (hmc : Q.mc ≤ S.mM) (h27 : 27 ≤ S.R) {X Y : Set (Tor (ellT S.L S.mT))} (hYX : Y ⊆ X) {α₀ α₁ γ₀ : ℝ} (hα₀ : 0 ≤ α₀)
    {q : PairOn (N := N) S X} {Ux : SupportedConfig S (fineSet S X) N} {A'X : XBonds S X → Mat}
    (hR : PairSpaceRep Q (n + 1) X α₀ α₁ γ₀ q Ux A'X) :
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let U : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (fineSet S X) Ux)
    let A' : supportBondSet TY Yf → Mat := fun b => formValue S X A'X b.val.1 b.val.2
    (∀ b, U b ∈ G.carrier) ∧ (∀ b, A' b ∈ G.lieC) ∧
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ (univSeq S n hn).Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤
        α₀ * (a0 (univSeq S n hn) / sp (univSeq S n hn).L (univSeq S n hn).k i) ^ 2) ∧
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ (univSeq S n hn).Ω i)) →
      sp (univSeq S n hn).L (univSeq S n hn).k i * ‖A' b‖ ≤ α₁) ∧
    ∀ b : supportBondSet TY Yf, supportMove U A' b = pairConfig S q b.val.1 b.val.2 := by
  intro SY TY Yf U A'
  have hbX : ∀ b : supportBondSet TY Yf, (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S X) := fun b =>
    ⟨hYX b.2.1, hYX b.2.2⟩
  have hU : ∀ b : supportBondSet TY Yf, U b = Ux ⟨(b.val.1, b.val.2), hbX b⟩ := fun b =>
    dite_eq_left (hbX b)
  have hA : ∀ b : supportBondSet TY Yf, A' b = A'X ⟨(b.val.1, b.val.2), hbX b⟩ := fun b => by
    show formValue S X A'X b.val.1 b.val.2 = _
    unfold formValue
    exact dite_eq_left (hbX b)
  have hsp : ∀ i ≤ n + 1, sp S.L S.k i ≤ sp S.L S.k (n + 1) := fun i hi => Lattices.SeqDom.sp_mono S hi
  have hsp0 : ∀ i, 0 < sp S.L S.k i := fun i => Lattices.sp_pos (k := S.k) S.Lpos i
  refine ⟨fun b => by rw [hU]; exact hR.real_mem _, fun b => by rw [hA]; exact hR.form_mem _,
    fun i hi μ ν x hμν hP => ?_, fun i hi b hb => ?_, fun b => ?_⟩
  · -- the plaquettes
    have hPY : PlaqIn Yf μ ν x := ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩
    have hPX : PlaqIn (fineSet S X) μ ν x :=
      ⟨hYX hPY.1, hYX hPY.2.1, hYX hPY.2.2.1, hYX hPY.2.2.2⟩
    have e1 : plaq (supportedConfigValue TY Yf U) μ ν x =
        plaq (supportedConfigValue S (fineSet S X) Ux) μ ν x :=
      plaq_restrict_eq' TY Yf (supportedConfigValue S (fineSet S X) Ux) hPY
    rw [e1]
    refine (hR.real_plaq μ ν x hμν hPX).trans ?_
    have ha := a0_pos S
    have h1 : a0 S / sp S.L S.k (n + 1) ≤ a0 S / sp S.L S.k i :=
      div_le_div_of_nonneg_left ha.le (hsp0 i) (hsp i hi)
    have h2 : (a0 S / sp S.L S.k (n + 1)) ^ 2 ≤ (a0 S / sp S.L S.k i) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg ha.le (hsp0 _).le) h1 2
    exact mul_le_mul_of_nonneg_left h2 hα₀
  · -- the form
    rw [hA]
    have h1 : ‖A'X ⟨(b.val.1, b.val.2), hbX b⟩‖ ≤ sup1On S X (formValue S X A'X) := by
      have := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
        (f := fun q => ‖formValue S X A'X q.1 q.2‖) (a := (b.val.1, b.val.2)) (hbX b)
      have e : formValue S X A'X b.val.1 b.val.2 = A'X ⟨(b.val.1, b.val.2), hbX b⟩ := by
        unfold formValue; exact dite_eq_left (hbX b)
      simp only at this
      rw [e] at this
      exact this
    have h2 := mul_le_mul_of_nonneg_left h1 (hsp0 (n + 1)).le
    have h3 := mul_le_mul_of_nonneg_right (hsp i hi) (norm_nonneg (A'X ⟨(b.val.1, b.val.2), hbX b⟩))
    show sp S.L S.k i * ‖A'X ⟨(b.val.1, b.val.2), hbX b⟩‖ ≤ α₁
    linarith only [h2, h3, hR.form_sup]
  · -- the configuration of the pair
    show expU ((Complex.I * aC TY) • A' b) * U b = supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2
    have e1 : supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), hbX b⟩ :=
      dite_eq_left (hbX b)
    rw [hA, hU, e1, hR.rep]
    rfl

end RetainedSmallField
end CoreLean

end

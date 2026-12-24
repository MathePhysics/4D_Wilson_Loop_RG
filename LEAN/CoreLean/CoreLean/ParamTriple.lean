module

public import CoreLean.ParamOps
public import CoreLean.LocalUnitsUnits

@[expose] public section

/-!
# `prop:parameter-field`(ii): the triple of the operators with parameters

BALABAN_CORE.tex, proof of `prop:parameter-field`, "The triple": the operators with parameters `H(s)`, `H₀(s)` and
`G̃(s)` form a triple on `Z(σ)` with the bounds (T1) and (T3) of `prop:triple-set`. The values lie in the space of
`Z(σ)` (`opParam_space`); `G̃(s)` acts on a `1`-form `g` as on the source `(0, 0, g)`, whose current is `g`, and on the
compressed current `π_{Z(σ)}f_𝔰` as on `𝔰` (`opParam_compress`). (T1) is `triple_T1_of_block` with the block bounds of
`H(s)`, `H₀(s)` in `Y(σ)`; (T3) is `triple_T3_of_block` with the block bound of `G̃(s)` in `Z(σ)`
(`param_block_bound_on`), whose windows lie in the enlargement of `Z(σ)` (`blockTilde_sub_enlargement`).
* `parameter_triple`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`prop:parameter-field`(ii), the triple**: the operators with parameters of the families of `H`, `H₀` (data to
fields, block bounds `(b, -1, δ)` in `Y(σ)`) and of `𝔰 ↦ G̃f_𝔰` (sources to fields, factored through `f_𝔰` with factors
absorbing the compression, ends of radius `0`, block bound `(b, 1, δ)` in `Z(σ)`), all with values in `𝔤^c` vanishing
off `□̃⁰` of the first cubes, form a triple of operators on `Z(σ)` with (T1) and (T3) for the weights of a rate
`θ ≤ ½δ` and `B = (2 + E_L)L³c₁(¼, δ)b(Γ + 2)`, `E_L = L²e^{θ(4L+2)}`, `Γ` a bound of the transports in the windows of
`Z(σ)`. -/
theorem parameter_triple {G : GaugeGroup N} (hG : G.LieInput) (hM3 : 3 ≤ S.mM)
    (hRM4 : 4 * (S.L : ℝ) + 2 < RM) (hRML : S.L ≤ S.R * S.L ^ S.mM) {m n : ℕ} {Yc σ : Set Torus} {s : Torus → ℂ}
    (Φ : Quad S N) (β : ℝ) (hβ : 0 ≤ β) {b δ θ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hlog : 4 * 3 * Real.log S.L ≤ δ * RM) (hr : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hθ0 : 0 ≤ θ) (hθ : θ ≤ δ / 2)
    -- the family of `H`
    {IH : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
    (hHr : ∀ i, (ωH i).first.2 = 0)
    (hHX : ∀ ι, walkParam m n Yc s (ωH ι) ≠ 0 → (ωH ι).X ⊆ YSigma (S := S) m n Yc σ)
    (hHs : ∀ f, Summable fun ι => walkParam m n Yc s (ωH ι) • KH ι Φ f)
    (hHb : HasBlockBound (dataKind S) (fieldKind1 β) Φ.U (opParam m n Yc ωH KH s Φ) (YSigma (S := S) m n Yc σ) b (-1) δ)
    -- the family of `H₀`
    {I0 : Type} {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
    (h0r : ∀ i, (ω0 i).first.2 = 0)
    (h0X : ∀ ι, walkParam m n Yc s (ω0 ι) ≠ 0 → (ω0 ι).X ⊆ YSigma (S := S) m n Yc σ)
    (h0s : ∀ f, Summable fun ι => walkParam m n Yc s (ω0 ι) • K0 ι Φ f)
    (h0b : HasBlockBound (dataKind S) (fieldKind1 β) Φ.U (opParam m n Yc ω0 K0 s Φ) (YSigma (S := S) m n Yc σ) b (-1) δ)
    -- the family of `𝔰 ↦ G̃f_𝔰`
    {IT : Type} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
    (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
    (hTfac : ∃ K' : IT → Quad S N → F1 →L[ℂ] F1, (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)
    (hTX : ∀ ι, walkParam m n Yc s (ωT ι) ≠ 0 → (ωT ι).X ⊆ YSigma (S := S) m n Yc σ)
    (hTs : ∀ f, Summable fun ι => walkParam m n Yc s (ωT ι) • KT ι Φ f)
    (hTb : HasBlockBound (divKind β) (fieldKind1 β) Φ.U (opParam m n Yc ωT KT s Φ)
      (S.ef ⁻¹' ZSigma hD m n Yc σ) b 1 δ)
    -- the transports in the windows of `Z(σ)`
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ y : Bp S, y.1 ∈ S.ef ⁻¹' ZSigma hD m n Yc σ → ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (Φ.U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    let Zs := ZSigma hD m n Yc σ
    let B := (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) δ * b * (Γ + 2))
    ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) ∧
      RetainedTripleSetOperatorBounds (S := S) hG Zs Φ.U op β B θ := by
  intro Zs B
  have hmem : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type} {ω : I → RWalk hD RW}
      {K : I → Quad S N → E →L[ℂ] F1}, LieValued G K → (∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) →
      (∀ i, (ω i).first.2 = 0) → (∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ YSigma (S := S) m n Yc σ) →
      ∀ f, opParam m n Yc ω K s Φ f ∈ retainedTripleFineSpace (S := S) hG Zs :=
    fun hL hV hr hX f => ⟨_, opParam_space hG hM3 hL hV hr hX Φ f⟩
  let op : RetainedTripleSetOperators (S := S) hG Zs :=
    { H := (opParamL m n Yc ωH KH s Φ hHs ∘ₗ extRowsL Zs).codRestrict _ fun ν => hmem hHL hHV hHr hHX _
      H₀ := (opParamL m n Yc ω0 K0 s Φ h0s ∘ₗ extRowsL Zs).codRestrict _ fun ν => hmem h0L h0V h0r h0X _
      green := (opParamL m n Yc ωT KT s Φ hTs ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ
        (retainedTripleFineSpace (S := S) hG Zs).subtype).codRestrict _ fun g => hmem hTL hTV hTr hTX _ }
  obtain ⟨K', hfac, habs⟩ := hTfac
  have hB0 : 0 ≤ (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) := by positivity
  have hc1 := c1_nonnegS S (1 / 4) δ
  have hL1 : (0 : ℝ) ≤ (S.L : ℝ) ^ (1 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hL3 : (S.L : ℝ) ^ (1 : ℝ) ≤ (S.L : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast S.Lpos) (by norm_num)
  -- the constant of (T1) is at most `B`
  have hBT1 : ∀ M : ℝ, 0 ≤ M → (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) *
      ((S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * M) ≤ B * M := fun M hM => by
    have h1 : (S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b ≤
        (S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * (Γ + 2) := by
      have h2 : (S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b ≤
          (S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL3 hc1) hb
      have h3 : 0 ≤ (S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b :=
        mul_nonneg (mul_nonneg (le_trans hL1 hL3) hc1) hb
      calc _ ≤ (S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b := h2
        _ ≤ _ := le_mul_of_one_le_right h3 (by linarith)
    calc _ = (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) *
          ((S.L : ℝ) ^ (1 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b) * M := by ring
      _ ≤ (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) *
          ((S.L : ℝ) ^ (3 : ℝ) * (S.toContSeq).c1 (1 / 4) δ * b * (Γ + 2)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB0) hM
      _ = B * M := rfl
  have hlog1 : 4 * 1 * Real.log S.L ≤ δ * RM := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos)
    linarith
  refine ⟨op, fun ν => rfl, fun ν => rfl, fun g => rfl, ⟨fun w hw ν _ => ⟨?_, ?_⟩, fun w hw 𝔰 h𝔰 => ?_⟩⟩
  · have hL := retainedTripleSetLayerNorm_nonneg Zs w (fun y => (hw.1 y).le) ν
    exact (triple_T1_of_block hRM4 hRML Φ.U β hb hδ hHb hlog1 hr hθ0 hθ Zs hw ν).trans (hBT1 _ hL)
  · have hL := retainedTripleSetLayerNorm_nonneg Zs w (fun y => (hw.1 y).le) ν
    exact (triple_T1_of_block hRM4 hRML Φ.U β hb hδ h0b hlog1 hr hθ0 hθ Zs hw ν).trans (hBT1 _ hL)
  · -- (T3): the Green operator on the compressed current is `G̃(s)` on the source
    have hval : (op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U 𝔰))).val =
        opParam m n Yc ωT KT s Φ 𝔰 := by
      show opParam m n Yc ωT KT s Φ (0, 0, piF1 hG (S.ef ⁻¹' Zs) (landauDivergenceCurrent Φ.U 𝔰.1 𝔰.2.1 𝔰.2.2)) = _
      rw [← fSource_eq]
      exact opParam_compress hG hM3 hfac habs hTl hTX Φ 𝔰
    rw [hval]
    have h3 := triple_T3_of_block hRM4 Φ.U hβ hb hδ hTb hlog hr hθ0 hθ (retainedTripleSetEnlargement Zs)
      (fun y hy x hx => blockTilde_sub_enlargement y hy hx) hΓ0 hΓ hw 𝔰 h𝔰.2
    calc _ ≤ _ := h3
      _ = B * retainedTripleSetSourceNorm (retainedTripleSetEnlargement Zs) Φ.U w β 𝔰 := by ring

end WalkFamilies
end CoreLean

end

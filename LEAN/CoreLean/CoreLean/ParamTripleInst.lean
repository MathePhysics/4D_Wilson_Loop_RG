module

public import CoreLean.ParametrixEntries
public import CoreLean.WalkExpansionParameters
public import CoreLean.ParamTriple
public import CoreLean.KindSeminorm

@[expose] public section

/-!
# `prop:parameter-field`(ii): the triple from the families of the operators

BALABAN_CORE.tex, proof of `prop:parameter-field`, (ii) and "The triple": for `s` with `|s(Δ)| ≤ e^{κ₁}`, vanishing
off `σ`, a term with `s_ι ≠ 0` has `X(ω_ι) ⊆ Y(σ)` (`X_sub_YSigma_of_ne`), so the operators with parameters are
defined at a quadruple admissible on `Y(σ)`, their series converge and they have the block bounds of
`lem:walk-expansion-parameters`(i) with the constants multiplied by `e^{16κ₁}N_𝒟` and the rates halved
(`param_block_bound`, with `|s_ι| ≤ e^{16κ₁}e^{δd_ω/2}` by `parameter_walks_T`); for `G̃(s)`, whose walks have both
ends of radius `0`, the block bound holds in `Z(σ)` (`param_block_bound_on`, the end cubes `□̃⁴` lying in `Z(σ)`).
`parameter_triple` then gives the triple on `Z(σ)` with (T1) and (T3); the kinds are seminorm kinds
(`KindSeminorm`).
* `parameter_triple_of_families`. -/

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

/-- **`prop:parameter-field`(ii) and the triple**, from the families of `H`, `H₀` and `𝔰 ↦ G̃f_𝔰` with the common
constants `(B, -1, δ)`, `(B, -1, δ)`, `(B, 1, δ)` on local domains `𝔔`, the parameters `s` with `|s| ≤ e^{κ₁}` on the
cubes of `π_n` of `Y_c ∪ σ`, vanishing off `σ`, `2¹⁴κ₁ ≤ δL^m`, at a quadruple admissible on `Y(σ)`: the triple on
`Z(σ)` of `parameter_triple` with the block constant `e^{16κ₁}N_𝒟B` and the rate `δ/2`. -/
theorem parameter_triple_of_families {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < RM)
    {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k)
    {Yc : Set Torus} {σ : Finset Torus} {s : Torus → ℂ} {κp : ℝ} (hκp : 0 ≤ κp)
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp)
    (hs0 : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ) (β : ℝ) (hβ : 0 ≤ β) {B δ θ : ℝ} (hδ : 0 < δ)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
    (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * RM) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ RM) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ δ / 2 / 2)
    -- the family of `H`
    {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ωH bH KH)
    (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
    (hHr : ∀ i, (ωH i).first.2 = 0)
    -- the family of `H₀`
    {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ω0 b0 K0)
    (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
    (h0r : ∀ i, (ω0 i).first.2 = 0)
    -- the family of `𝔰 ↦ G̃f_𝔰`
    {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → Src →L[ℂ] F1}
    (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 B 1 δ ωT bT KT)
    (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
    (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
    (hTfac : ∃ K' : IT → Quad S N → F1 →L[ℂ] F1, (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)
    -- the transports in the windows of `Z(σ)`
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ y : Bp S, y.1 ∈ S.ef ⁻¹' ZSigma hD m n Yc σ → ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y →
      IsShortest x x' γ → ∀ Z : Mat, ‖Ad (Φ.U.hol γ) Z‖ ≤ Γ * ‖Z‖) :
    let Zs := ZSigma hD m n Yc σ
    let b := Real.exp (16 * κp) * countND RW * B
    let Bt := (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * b * (Γ + 2))
    ∃ op : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) ∧
      RetainedTripleSetOperatorBounds (S := S) hG Zs Φ.U op β Bt θ := by
  intro Zs b Bt
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hB : 0 ≤ B := majorant_nonneg hHf
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold countND; positivity)) hB
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  -- the terms with `s_ι ≠ 0` lie in `Y(σ)`, and the parameters are bounded
  have hX : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc s (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ := fun ω ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  have hpw : ∀ {I : Type} (ω : I → RWalk hD RW) ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ω ι y y' =>
    parameter_walks_T hD h4L hMw hn hmn Yc s hκp hδ hδM hs (ω ι) y y'
  -- the block bounds of `H(s)` and `H₀(s)` in `Y(σ)`, of `G̃(s)` in `Z(σ)`
  obtain ⟨hHs, hHb⟩ := param_block_bound hsep hHf dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ
    (hpw ωH) (show ParamDefined (S := S) m n Yc 𝔔 ωH s _ Φ from ⟨hΦ, hX ωH⟩)
  obtain ⟨h0s, h0b⟩ := param_block_bound hsep h0f dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ
    (hpw ω0) (show ParamDefined (S := S) m n Yc 𝔔 ω0 s _ Φ from ⟨hΦ, hX ω0⟩)
  obtain ⟨hTs, hTb⟩ := param_block_bound_on hsep hTf dvk fk (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β)
    hδ (hpw ωT) (show ParamDefined (S := S) m n Yc 𝔔 ωT s _ Φ from ⟨hΦ, hX ωT⟩)
    (X := S.ef ⁻¹' Zs) (fun ι h0 => walk_first_enl4_sub_Z (ωT ι) (hTr ι) (hX ωT ι h0))
    (fun ι h0 => walk_last_enl4_sub_Z (ωT ι) (hTl ι) (hX ωT ι h0))
  exact parameter_triple hG hM3 hRM4 (CoreLean.WalkFamilies.L_le_RM hR) Φ β hβ hb (half_pos hδ) hlog hr hθ0 hθ
    hHL hHV hHr (hX ωH) hHs hHb h0L h0V h0r (hX ω0) h0s h0b hTL hTV hTr hTl hTfac (hX ωT) hTs hTb hΓ0 hΓ

end WalkFamilies
end CoreLean

end

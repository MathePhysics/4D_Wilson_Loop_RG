module

public import CoreLean.LB1
public import CoreLean.WalkExpansionParameters
public import CoreLean.ParamZ
public import CoreLean.KindSeminorm
public import CoreLean.ParamFieldI
public import CoreLean.ParamFieldJ

@[expose] public section

/-!
# `prop:parameter-field`(viii): `G̃(s)` on a source supported on a set

`G̃(s)` has the block bound `(e^{16κ₁}N_𝒟B, 1, δ/2)` in `Z(σ)` (`param_block_bound_on`), so `source_decay` bounds it on
a source whose forms vanish outside a set of sites (`pf_green_source_decay`; the core, proof of
`prop:parameter-field`(viii)).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

variable {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
  (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ} (hκp : 0 ≤ κp) {β : ℝ} (hβ : 0 ≤ β)
  {B δ θ : ℝ} (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
  (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ)
  (hθ : θ ≤ δ / 2 / 2) {ccube cE γ : ℝ} {RX : ℕ}
  (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) (hc0 : 0 ≤ ccube)
  {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ωH bH KH)
  (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
  (hHr : ∀ i, (ωH i).first.2 = 0)
  {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ω0 b0 K0)
  (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
  (h0r : ∀ i, (ω0 i).first.2 = 0)
  {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B 1 δ ωT bT KT)
  (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
  (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
  (hTfac : ∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S), (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac


/-- **`prop:parameter-field`(viii), first bound**: at a quadruple admissible on `Y(σ)` and parameters `|s| ≤ e^{κ₁}`
vanishing off `σ`, for a source `𝔰'` whose forms vanish outside a set `S` of sites and whose block norms are at most
`γ'a_{j(y')}^{-3}`, and every `d ≤ d(y, S)`: `a_j²N_y(G̃(s)f_{𝔰'}) ≤ e^{16κ₁}N_𝒟B L³e^{Lδ}c₁(¼, δ/2)γ'e^{-δd/4}`. -/
theorem pf_green_source_decay {σ : Finset Torus} {s : Torus → ℂ}
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp)
    (hs0 : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    (hRMl : (S.L : ℝ) ≤ RM) {s' : Src} {Ss : Set (Site (SequenceAverages.N0 S))}
    (hS : ∀ x ∉ Ss, (∀ i j, s'.1 i j x = 0) ∧ s'.2.1 x = 0 ∧ ∀ i, s'.2.2 i x = 0) {γ' : ℝ}
    (hγ' : ∀ y', (SequenceAverages.a0 S * aB S y') ^ 3 * (divKind (N := N) (S := S) β).blk Φ.U s' y' ≤ γ')
    (hγ'0 : 0 ≤ γ') (y : Bp S) {d : ℝ} (hd : ∀ x ∈ Ss, d ≤ S.dF y.1 x) :
    (SequenceAverages.a0 S * aB S y) ^ 2 *
        (fieldKind1 (N := N) (S := S) β).blk Φ.U (opParam m n Yc ωT KT s Φ s') y ≤
      Real.exp (16 * κp) * countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) *
        (S.toContSeq).c1 (1 / 4) (δ / 2) * γ' * Real.exp (-(δ / 2 / 2 * d)) := by
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hB : 0 ≤ B := majorant_nonneg hHf
  have hX : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc s (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ := fun ω ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  have hpw : ∀ {I : Type} (ω : I → RWalk hD RW) ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ω ι y y' =>
    parameter_walks_T hD h4L hMw hn hmn Yc s hκp hδ hδM hs (ω ι) y y'
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  obtain ⟨-, hTb⟩ := param_block_bound_on hsep hTf dvk fk (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β)
    hδ (hpw ωT) (show ParamDefined (S := S) m n Yc _ ωT s _ Φ from ⟨hΦ, hX ωT⟩)
    (X := S.ef ⁻¹' ZSigma hD m n Yc σ) (fun ι h0 => walk_first_enl4_sub_Z (ωT ι) (hTr ι) (hX ωT ι h0))
    (fun ι h0 => walk_last_enl4_sub_Z (ωT ι) (hTl ι) (hX ωT ι h0))
  have hb : 0 ≤ Real.exp (16 * κp) * countND RW * B :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold countND; positivity)) hB
  have hlog' : 12 * Real.log S.L ≤ δ / 2 * RM := by linarith only [hlog]
  have h := source_decay β hTb hb (half_pos hδ) hlog' hr hRMl hS hγ' hγ'0 y hd
  calc _ ≤ _ := h
    _ = _ := by ring

end WalkFamilies
end CoreLean

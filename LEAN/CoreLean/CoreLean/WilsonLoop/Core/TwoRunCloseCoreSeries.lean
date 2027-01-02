module

public import CoreLean.LW2a
public import CoreLean.PB1
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds
public import CoreLean.WilsonLoop.Core.TwoRunCloseSeries
import CoreLean.SRLarge

/-!
# The three series of the Core for two runs

The families of Core `lem:g-walks`, `lem:landau-walks` and `lem:perturbed-block-inverse` contain
Neumann series.  They are close for two runs if the families of their factors are.

## Main definitions

* `lwJPEquiv`, `pbJPEquiv`: the indices of the two products as linked pairs of a chain and an index.

## Main statements

* `exists_close_gwGK`: `G₀ ⊕ G₀𝓡_{ι₁}⋯𝓡_{ιₘ}`.
* `exists_close_lwKP`: `(W'𝒱)_{ι₁}⋯(W'𝒱)_{ιₘ}F`.
* `exists_close_pbK`: `Y⁻¹ ⊕ Y⁻¹𝒲_{ι₁}⋯𝒲_{ιₘ}` with `𝒲 = -𝒵Y⁻¹`.

## Implementation notes

* The thresholds and constants depend on `L`, `R_W` and the rate `δ` only.  The errors add, and the
  rates are `δ/2`, `δ/8` and `δ/4`.
* The smallness is asked of the products `B_W B_𝒱` and `B_Y B_𝒵`.  The spacings cancel, as the
  powers are `p` and `-p`, or `2` and `-2`.
* A family of walk terms has the bounds `HasWalkBounds` at its admissible quadruples
  (`IsWalkFamily.hasWalkBounds`).

## References

* Supplement `lem:two-run-calculus`(ii), `prop:two-run-families`.
* Core `lem:g-walks`, `lem:landau-walks`, `lem:perturbed-block-inverse`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-- `r₁(¼, ·)` is antitone (Core `lem:summation`). -/
private theorem r1_quarter_anti (S : SeqDom) {δ δ' : ℝ} (hδ' : 0 < δ') (h : δ' ≤ δ) :
    S.toContSeq.r1 (1 / 4) δ ≤ S.toContSeq.r1 (1 / 4) δ' :=
  r1_le_r1 S (by positivity) (by linarith)

/-- The chains of Core `lem:g-walks` are those of the Neumann series of Core
`lem:walk-expansion-product`(ii). -/
theorem gwChainK_eq_serK {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {I : Type} {ω : I → RWalk hD RW}
    (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)) :
    gwChainK (ωR := ω) K = serK (ω := ω) K :=
  rfl

/-- **The family `G₀ ⊕ G₀𝓡_{ι₁}⋯𝓡_{ιₘ}`** of Core `lem:g-walks` (`gwGK`) for two runs (Supplement
`lem:two-run-calculus`(ii)). -/
theorem exists_close_gwGK (L RW : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM}
      {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
      {hD' : GridDirichlet sh.fine hM hR ΩD} [Fact (A.IsWide ΩD)] [Fact (sh.fine.IsWide ΩD)],
      A.L = L → sh.IsTorusStep n → 27 * ((20 + 2 * RW) * A.L) ≤ A.R →
      A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) →
    ∀ {κs κf : ObjKind (N := N) (S := A) (Form1 N (SequenceAverages.N0 A))}
      {κs' : ObjKind (N := N) (S := sh.fine) (Form1 N (SequenceAverages.N0 sh.fine))}
      {πs πf : Form1 N (SequenceAverages.N0 sh.fine) → Form1 N (SequenceAverages.N0 A)}
      {I₀ I J₀ J : Type} {ω₀ : I₀ → RWalk hD RW} {ω : I → RWalk hD RW} {ω₀' : J₀ → RWalk hD' RW}
      {ω' : J → RWalk hD' RW} {K₀ K₀' K K'} {b₀ : I₀ → ℝ} {b : I → ℝ} {b' : J → ℝ}
      {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {p : ℤ}
      {B₀ θ ε₀ ε : ℝ}, 0 ≤ B₀ → 0 ≤ θ → θ ≤ c → 0 ≤ ε₀ → 0 ≤ ε →
      κs.HasSeminormBlocks → κf.HasSeminormBlocks → (∀ U f y, 0 ≤ κs'.blk U f y) →
      κs'.RestCompat → HasWalkBounds κs κf (A.ef ⁻¹' Y) ω₀ K₀ Φ p B₀ δ b₀ →
      HasWalkBounds κs κs (A.ef ⁻¹' Y) ω K Φ 0 θ δ b →
      HasWalkBounds κs' κs' (sh.fine.ef ⁻¹' Y) ω' K' Φ' 0 θ δ b' →
      AreCloseFamiliesAt sh κs' κf πs πf Y ω₀ K₀ ω₀' K₀' Φ Φ' p B₀ ε₀ δ →
      AreCloseFamiliesAt sh κs' κs πs πs Y ω K ω' K' Φ Φ' 0 θ ε δ →
      AreCloseFamiliesAt sh κs' κf πs πf Y (gwGW ω₀ ω) (gwGK (ω0 := ω₀) (ωR := ω) K₀ K)
        (gwGW ω₀' ω') (gwGK (ω0 := ω₀') (ωR := ω') K₀' K') Φ Φ' p (C * B₀) (ε₀ + ε) (δ / 2) := by
  obtain ⟨c, hc, h⟩ := exists_small_regime _ (walkProductConst_nonneg L RW δ)
  refine ⟨c, hc, 2, two_pos, ?_⟩
  rintro A sh n hM hR ΩD hD hD' _ _ rfl hn hsep hr
  intro κs κf κs' πs πf I₀ I J₀ J ω₀ ω ω₀' ω' K₀ K₀' K K' b₀ b b' Y Φ Φ' p B₀ θ ε₀ ε hB₀ hθ₀ hθ
    hε₀ hε hκs hκf hκs' hrest hK₀ hK hK' h₀ hclose
  have hsum := AreCloseFamiliesAt.sum_prodK_serK hn hsep hδ hr hB₀ hθ₀ hε₀ hε (h hθ₀ hθ) hκs' hrest
    hκs hκf hK₀ hK hK' h₀ hclose
  rwa [← gwChainK_eq_serK, ← gwChainK_eq_serK] at hsum

section Chains

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I J H : Type}

/-- Two composed walks are linked if the last walk of the first is linked to the first walk of the
second (Core `lem:walk-expansion-product`). -/
theorem linked_prodW_iff {ω₁ : I → RWalk hD RW} {ω₂ : J → RWalk hD RW} {a b : ProdIdx ω₁ ω₂} :
    (prodW ω₁ ω₂ a).Linked (prodW ω₁ ω₂ b) ↔ (ω₂ a.1.2).Linked (ω₁ b.1.1) :=
  RWalk.linked_congr (RWalk.compose_last a.2) (RWalk.compose_first b.2)

/-- A list of composed walks is a chain if consecutive inner and outer walks are linked. -/
theorem isChain_prodW_iff {ω₁ : I → RWalk hD RW} {ω₂ : J → RWalk hD RW}
    {l : List (ProdIdx ω₁ ω₂)} :
    (l.IsChain fun a b ↦ (prodW ω₁ ω₂ a).Linked (prodW ω₁ ω₂ b)) ↔
      l.IsChain fun a b ↦ (ω₂ a.1.2).Linked (ω₁ b.1.1) := by
  simp only [linked_prodW_iff]

/-- The indices of the products `𝓡_{ι₁}⋯𝓡_{ιₘ}F_κ` of Core `lem:landau-walks` are the linked pairs
of a chain and an index. -/
def lwJPEquiv (ωW : I → RWalk hD RW) (ωV : J → RWalk hD RW) (ωF : H → RWalk hD RW) :
    lwJP ωW ωV ωF ≃ ProdIdx (serW (prodW ωW ωV)) ωF where
  toFun w := ⟨(⟨w.1.1, w.2.1.1, isChain_prodW_iff.2 w.2.1.2⟩, w.1.2), lwChainW_linked ωW ωV ωF w⟩
  invFun q := ⟨(q.1.1.1, q.1.2), ⟨q.1.1.2.1, isChain_prodW_iff.1 q.1.1.2.2⟩, by
    rw [List.getLast?_eq_some_getLast q.1.1.2.1]
    exact (RWalk.linked_congr ((chainRW_last _ _ _ _).trans (RWalk.compose_last _)) rfl).1 q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The indices of the products `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₘ}` of Core `lem:perturbed-block-inverse` are the
linked pairs of an index and a chain. -/
def pbJPEquiv (ωY : I → RWalk hD RW) (ωZ : J → RWalk hD RW) :
    pbJP ωY ωZ ≃ ProdIdx ωY (serW (prodW ωZ ωY)) where
  toFun w := ⟨(w.1.1, ⟨w.1.2, w.2.1, isChain_prodW_iff.2 w.2.2.2⟩), pbChainW_linked ωY ωZ w⟩
  invFun q := ⟨(q.1.1, q.1.2.1), q.1.2.2.1, by
    rw [List.head?_eq_some_head q.1.2.2.1]
    exact (RWalk.linked_congr rfl ((chainRW_first' _ _ _).trans (RWalk.compose_first _))).1 q.2,
    isChain_prodW_iff.1 q.1.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Chains

/-- **The family `(W'𝒱)_{ι₁}⋯(W'𝒱)_{ιₘ}F`** of Core `lem:landau-walks` (`lwKP`) for two runs
(Supplement `lem:two-run-calculus`(ii)): the input of a second entry `𝒱`, small together with
`W'`.  The union with the family of `F` (`lwKU`) follows by `AreCloseFamiliesAt.sumElim`. -/
theorem exists_close_lwKP (L RW : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM}
      {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
      {hD' : GridDirichlet sh.fine hM hR ΩD}, A.L = L → sh.IsTorusStep n →
      27 * ((20 + 2 * RW) * A.L) ≤ A.R →
      A.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) →
    ∀ {E₀ F₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup F₀]
      [NormedSpace ℂ F₀] {κ₀ : ObjKind (N := N) (S := sh.fine) F₀}
      {κs : ObjKind (N := N) (S := A) (Form2 N (SequenceAverages.N0 A) ×
        Form0 N (SequenceAverages.N0 A) × Form1 N (SequenceAverages.N0 A))}
      {κs' : ObjKind (N := N) (S := sh.fine) (Form2 N (SequenceAverages.N0 sh.fine) ×
        Form0 N (SequenceAverages.N0 sh.fine) × Form1 N (SequenceAverages.N0 sh.fine))}
      {κf : ObjKind (N := N) (S := A) (Form1 N (SequenceAverages.N0 A))}
      {κf' : ObjKind (N := N) (S := sh.fine) (Form1 N (SequenceAverages.N0 sh.fine))} {π₀ : F₀ → E₀}
      {πs πf} {IW IV IF JW JV JF : Type} {ωW : IW → RWalk hD RW} {ωV : IV → RWalk hD RW}
      {ωF : IF → RWalk hD RW} {ωW' : JW → RWalk hD' RW} {ωV' : JV → RWalk hD' RW}
      {ωF' : JF → RWalk hD' RW} {KW KV KW' KV'} {KF : IF → Quad A N → E₀ →L[ℂ] _}
      {KF' : JF → Quad sh.fine N → F₀ →L[ℂ] _} {bW : IW → ℝ} {bV : IV → ℝ}
      {bW' : JW → ℝ} {bV' : JV → ℝ} {bF' : JF → ℝ} {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N}
      {Φ' : Quad sh.fine N} {p p₀ : ℤ} {BW BV BF εW εV εF : ℝ},
      0 ≤ BW → 0 ≤ BV → 0 ≤ BF → BW * BV ≤ c → 0 ≤ εW → 0 ≤ εV → 0 ≤ εF →
      (∀ U f y, 0 ≤ κ₀.blk U f y) → κ₀.RestCompat → (∀ U f y, 0 ≤ κs.blk U f y) →
      κf.HasSeminormBlocks → (∀ U f y, 0 ≤ κf'.blk U f y) → κf'.RestCompat →
      HasWalkBounds κs κf (A.ef ⁻¹' Y) ωW KW Φ p BW δ bW →
      HasWalkBounds κf κs (A.ef ⁻¹' Y) ωV KV Φ (-p) BV δ bV →
      HasWalkBounds κs' κf' (sh.fine.ef ⁻¹' Y) ωW' KW' Φ' p BW δ bW' →
      HasWalkBounds κf' κs' (sh.fine.ef ⁻¹' Y) ωV' KV' Φ' (-p) BV δ bV' →
      HasWalkBounds κ₀ κf' (sh.fine.ef ⁻¹' Y) ωF' KF' Φ' p₀ BF δ bF' →
      AreCloseFamiliesAt sh κs' κf πs πf Y ωW KW ωW' KW' Φ Φ' p BW εW δ →
      AreCloseFamiliesAt sh κf' κs πf πs Y ωV KV ωV' KV' Φ Φ' (-p) BV εV δ →
      AreCloseFamiliesAt sh κ₀ κf π₀ πf Y ωF KF ωF' KF' Φ Φ' p₀ BF εF δ →
      AreCloseFamiliesAt sh κ₀ κf π₀ πf Y (lwJPW ωW ωV ωF)
        (lwKP (ωW' := ωW) (ωV := ωV) (ωF := ωF) KW KV KF) (lwJPW ωW' ωV' ωF')
        (lwKP (ωW' := ωW') (ωV := ωV') (ωF := ωF') KW' KV' KF') Φ Φ' p₀ (C * (BW * BV * BF))
        (εW + εV + εF) (δ / 8) := by
  have hC₁ := walkProductConst_nonneg L RW δ
  have hC₂ := walkProductConst_nonneg L RW (δ / 2)
  have hC₃ := walkProductConst_nonneg L RW (δ / 4)
  obtain ⟨c, hc, h⟩ := exists_small_regime _ (mul_nonneg hC₂ hC₁)
  refine ⟨c, hc, walkProductConst L RW (δ / 4) * (12 * walkProductConst L RW δ) + 1,
    by positivity, ?_⟩
  rintro A sh n hM hR ΩD hD hD' rfl hn hsep hr
  intro E₀ F₀ _ _ _ _ κ₀ κs κs' κf κf' π₀ πs πf IW IV IF JW JV JF ωW ωV ωF ωW' ωV' ωF' KW KV KW'
    KV' KF KF' bW bV bW' bV' bF' Y Φ Φ' p p₀ BW BV BF εW εV εF hBW hBV hBF hsmall hεW hεV hεF hκ₀
    hrest₀ hκs hκf hκf' hrestf hW hV hW' hV' hF' hcW hcV hcF
  have hr₁ := (r1_quarter_anti A (by positivity) (by linarith : δ / 4 ≤ δ)).trans hr
  have hr₂ := (r1_quarter_anti A (by positivity) (by linarith : δ / 4 ≤ δ / 2)).trans hr
  have ha₀ := SeqDom.sp_pos (k := A.k) A.Lpos n
  have hδ₁ : δ / 2 ≤ 3 / 4 * δ := by linarith
  have hδ₂ : δ / 4 ≤ 3 / 4 * (δ / 2) := by linarith
  have hθ := h (mul_nonneg hBW hBV) hsmall
  rw [mul_assoc] at hθ
  have hθ₀ : 0 ≤ walkProductConst A.L RW δ * (BW * BV) := by positivity
  -- the family of `𝓡 = W'𝒱`
  have hR := hW.prodK hsep hδ (half_pos hδ).le (half_le_self hδ.le) hδ₁ hr₁ ha₀
    hn.vectorBlockSpacing_eq hBW hBV hκf.nonneg hV
  have hR' := HasWalkBounds.prodK (S := sh.fine) hsep hδ (half_pos hδ).le (half_le_self hδ.le) hδ₁
    hr₁ ha₀ hn.vectorBlockSpacing_fine_eq hBW hBV hκf' hW' hV'
  have hcR := hcW.prodK hn hsep hδ (half_pos hδ).le (half_le_self hδ.le) hδ₁ hr₁ hBW hBV hεW hεV
    hκf' hrestf hκs hκf hW hV' hcV
  rw [add_neg_cancel] at hR hR' hcR
  -- its series
  have hser := (hR.serK hsep (half_pos hδ) (by linarith) hδ₂ hr₂ hκf.nonneg (by linarith)).mono
    hκf.nonneg (show _ ≤ 12 * (walkProductConst A.L RW δ * (BW * BV)) by linarith) le_rfl
  have hcser := hcR.serK hn.E_eq hsep (half_pos hδ) (by linarith) hδ₂ hr₂ (add_nonneg hεW hεV)
    hθ hκf' hrestf hκf hR hR'
  -- the product with the family of `F`
  have hprod := hcser.prodK hn hsep (by linarith) (by linarith : 0 ≤ δ / 8)
    (by linarith : δ / 8 ≤ δ) (by linarith) hr (by positivity) hBF (add_nonneg hεW hεV) hεF hκ₀
    hrest₀ hκf.nonneg hκf hser hF' hcF
  rw [zero_add] at hprod
  refine (hprod.mono hκ₀ ?_ (by positivity) le_rfl le_rfl).reindex (lwJPEquiv ωW ωV ωF)
    (lwJPEquiv ωW' ωV' ωF') (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  nlinarith [mul_nonneg (mul_nonneg hBW hBV) hBF]

variable [NeZero N] in
/-- **The family of Core `lem:perturbed-block-inverse`** (`pbK`) for two runs (Supplement
`lem:two-run-calculus`(ii)): `Y⁻¹` with the products `Y⁻¹𝒲_{ι₁}⋯𝒲_{ιₘ}`, `𝒲 = -𝒵Y⁻¹`. -/
theorem exists_close_pbK (L RW : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM}
      {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
      {hD' : GridDirichlet sh.fine hM hR ΩD}, A.L = L → sh.IsTorusStep n →
      27 * ((20 + 2 * RW) * A.L) ≤ A.R →
      A.toContSeq.r1 (1 / 4) (δ / 2) ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ) →
    ∀ {IY IZ JY JZ : Type} {ωY : IY → RWalk hD RW} {ωZ : IZ → RWalk hD RW} {ωY' : JY → RWalk hD' RW}
      {ωZ' : JZ → RWalk hD' RW} {KY KZ KY' KZ'} {bY : IY → ℝ} {bZ : IZ → ℝ} {bY' : JY → ℝ}
      {bZ' : JZ → ℝ} {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N}
      {BY BZ εY εZ : ℝ}, 0 ≤ BY → 0 ≤ BZ → BY * BZ ≤ c → 0 ≤ εY → 0 ≤ εZ →
      HasWalkBounds (dataKind A) (dataKind A) (A.ef ⁻¹' Y) ωY KY Φ (-2) BY δ bY →
      HasWalkBounds (dataKind A) (dataKind A) (A.ef ⁻¹' Y) ωZ KZ Φ 2 BZ δ bZ →
      HasWalkBounds (dataKind sh.fine) (dataKind sh.fine) (sh.fine.ef ⁻¹' Y) ωY' KY' Φ' (-2) BY δ
        bY' →
      HasWalkBounds (dataKind sh.fine) (dataKind sh.fine) (sh.fine.ef ⁻¹' Y) ωZ' KZ' Φ' 2 BZ δ
        bZ' →
      ∀ hE : sh.E = Set.univ,
      AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ωY KY
        ωY' KY' Φ Φ' (-2) BY εY δ →
      AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ωZ KZ
        ωZ' KZ' Φ Φ' 2 BZ εZ δ →
      AreCloseFamiliesAt sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y
        (Sum.elim ωY (pbJPW ωY ωZ)) (pbK (ωY := ωY) (ωZ := ωZ) KY KZ) (Sum.elim ωY' (pbJPW ωY' ωZ'))
        (pbK (ωY := ωY') (ωZ := ωZ') KY' KZ') Φ Φ' (-2) (C * BY) (C * (εY + εZ)) (δ / 4) := by
  have hC₁ := walkProductConst_nonneg L RW δ
  have hC₂ := walkProductConst_nonneg L RW (δ / 2)
  obtain ⟨c, hc, h⟩ := exists_small_regime _ (mul_nonneg hC₂ hC₁)
  refine ⟨c, hc, 2, two_pos, ?_⟩
  rintro A sh n hM hR ΩD hD hD' rfl hn hsep hr
  intro IY IZ JY JZ ωY ωZ ωY' ωZ' KY KZ KY' KZ' bY bZ bY' bZ' Y Φ Φ' BY BZ εY εZ hBY hBZ hsmall hεY
    hεZ hY hZ hY' hZ' hE hcY hcZ
  have hκ : (dataKind (N := N) A).HasSeminormBlocks :=
    dataKind_isContinuousBlockSeminorm.hasSeminormBlocks
  have hκ' : (dataKind (N := N) sh.fine).HasSeminormBlocks :=
    dataKind_isContinuousBlockSeminorm.hasSeminormBlocks
  have hr₁ := (r1_quarter_anti A (half_pos hδ) (half_le_self hδ.le)).trans hr
  have ha₀ := SeqDom.sp_pos (k := A.k) A.Lpos n
  have hδ₁ : δ / 2 ≤ 3 / 4 * δ := by linarith
  have hδ₂ : δ / 2 ≤ δ := half_le_self hδ.le
  rw [mul_comm BY] at hsmall
  have hθ := h (mul_nonneg hBZ hBY) hsmall
  rw [mul_assoc] at hθ
  have hθ₀ : 0 ≤ walkProductConst A.L RW δ * (BZ * BY) := by positivity
  -- the family of `𝒲 = -𝒵Y⁻¹`
  have hW := (hZ.prodK hsep hδ (half_pos hδ).le hδ₂ hδ₁ hr₁ ha₀ hn.vectorBlockSpacing_eq hBZ hBY
    hκ.nonneg hY).neg hκ
  have hW' := (HasWalkBounds.prodK (S := sh.fine) hsep hδ (half_pos hδ).le hδ₂ hδ₁ hr₁ ha₀
    hn.vectorBlockSpacing_fine_eq hBZ hBY hκ'.nonneg hZ' hY').neg hκ'
  have hcP := hcZ.prodK hn hsep hδ (half_pos hδ).le hδ₂ hδ₁ hr₁ hBZ hBY hεZ hεY hκ'.nonneg
    dataKind_restCompat hκ.nonneg hκ hZ hY' hcY
  have hcW := hcP.neg (π₂ := sh.rowMap hE) hκ fun _ ↦ rfl
  rw [add_neg_cancel] at hW hW' hcW
  have hsum := AreCloseFamiliesAt.sum_prodK_serK hn hsep (half_pos hδ) hr hBY hθ₀ hεY
    (add_nonneg hεZ hεY) hθ hκ'.nonneg dataKind_restCompat hκ hκ (hY.mono hκ.nonneg le_rfl hδ₂) hW
    hW' (hcY.mono hκ'.nonneg le_rfl hεY hδ₂ le_rfl) hcW
  refine (hsum.mono hκ'.nonneg le_rfl (by positivity) (by linarith) (by linarith)).reindex
    ((Equiv.refl _).sumCongr (pbJPEquiv ωY ωZ)) ((Equiv.refl _).sumCongr (pbJPEquiv ωY' ωZ')) ?_ ?_
    ?_ ?_ <;> rintro (_ | _) <;> rfl

end CoreLean.WilsonLoop

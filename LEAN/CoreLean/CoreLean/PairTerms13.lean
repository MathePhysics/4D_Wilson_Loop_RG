module

public import CoreLean.PairTerms3
public import CoreLean.GridMk

@[expose] public section

/-! # `lem:pair-terms`(iii): the grid-map setting

BALABAN_CORE.tex, `lem:pair-terms`(iii): "Let two settings, a polymer `X ⊂ Λ`, and a grid map `τ` of `X` with
`τ(X) ⊂ Λ'` be as in Corollary `cor:determinant-locality`, and let `q ∈ 𝔓_X` with `τ_*q ∈ 𝔓'_{τ(X)}`." The settings of
`cor:determinant-locality` are two settings of `def:unit-walks` "with the same numbers `L`, `k`, `n`, `M`, and `M_w`"
(`def:grid-maps`) and of `lem:determinant-polymers`.

`PTGrid P X` bundles, for the setting `P` of `lem:pair-terms` and a set `X` of the torus, the second setting and the grid
map: the sequence `S'` of the second setting with the facts which `Setting` asks of a sequence, the same `L`, `k`, `M`
(`n`, `M_w = L^{m_w}`, `R_W`, and the constants of the local domains and of the spaces being those of `P`, so that the
second setting is `PTGrid.P'`), and a grid map `τ` of the fine sites of `X` (`GridMap`, whose vector is a multiple of
`M_wa_{n+1}`) with its vector a multiple of `Ma_{n+1}` (`hv`, the condition of `def:grid-maps`(i)). The bundled setting
`PTGrid.grid` of the grid-map lemmata is built by `WGrid.ofSetting`, which asks the conditions `R ≥ 4`, `R_W ≥ 30`,
`M_w ≥ L⁴`, and `10M < L^{m_𝕋}` of the core's choices of the constants (`def:unit-walks`, `thm:walks`; they are not
recorded in `Setting`), and that the fine sites of `X` and their images lie in the regions `𝒪 = Ω_{n+1}` of the two
settings (`hO`, `hO'`; in the lemma these follow from `X ⊂ Λ ⊂ 𝒪` and `τ(X) ⊂ Λ' ⊂ 𝒪'`). The radii `e = 1`, `m' = 0`
of the local sequences of the cubes in `WGrid` are not used by the statements below.
* `PTGrid`, `PTGrid.P'`, `PTGrid.base`, `PTGrid.grid`, `PTGrid.grid_X`, `PTGrid.grid_n`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps RetainedSmallField
  MultiscaleAverages RetainedUnit

/-- **The second setting and the grid map of `lem:pair-terms`(iii)** (see the module documentation). -/
structure PTGrid (P : Setting) (X : Set (Tor (ellT P.S.L P.S.mT))) where
  /-- the sequence of the second setting -/
  S' : SeqDom
  hL' : 28 ≤ S'.L
  hn' : P.n < S'.k
  hΩ' : S'.Ω (P.n + 2) = ∅
  hmw' : P.mw ≤ (oldSeq S' P.n).mM
  hMw' : (20 + 2 * P.RW) * S'.L * S'.L ^ P.mw ≤ S'.L ^ S'.mM
  hC' : RetainedBaseCells (oldSeq S' P.n) P.mw
  hM' : 12 ≤ (walkSeq S' P.n P.mw hmw' hC').L ^ (walkSeq S' P.n P.mw hmw' hC').mM
  hR' : 12 * (walkSeq S' P.n P.mw hmw' hC').L ≤ (walkSeq S' P.n P.mw hmw' hC').R
  /-- the same numbers `k`, `L`, `M` -/
  hk : S'.k = P.S.k
  hLL : S'.L = P.S.L
  hMM : S'.mM = P.S.mM
  /-- the conditions of the core's constants used by `WGrid.ofSetting` -/
  hR4 : 4 ≤ P.S.R
  hR4' : 4 ≤ S'.R
  hRW : 30 ≤ P.RW
  hmw4 : 4 ≤ P.mw
  hT : 10 * P.S.L ^ P.S.mM < P.S.L ^ P.S.mT
  hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT
  /-- the grid map of the fine sites of `X` -/
  τ : GridMap (walkSeq P.S P.n P.mw P.hmw P.hC) (walkSeq S' P.n P.mw hmw' hC') P.n (fineSet P.S X)
  /-- its vector is a multiple of `Ma_{n+1}` -/
  hv : τ.isId = false → ∀ μ, ((P.S.L ^ (P.S.mM + 1 + P.n) : ℕ) : ℤ) ∣ τ.v μ
  /-- the fine sites of `X` and their images lie in the regions `𝒪 = Ω_{n+1}` -/
  hO : ∀ x ∈ fineSet P.S X, P.S.ef x ∈ P.S.Ω (P.n + 1)
  hO' : ∀ x ∈ fineSet P.S X, S'.ef (τ.map x) ∈ S'.Ω (P.n + 1)
  /-- the Dirichlet domain of the second setting -/
  ΩD' : Set (Tor (ellT S'.L S'.mT))
  hWd' : S'.IsWide ΩD'
  hD' : WalkBridge.GridDirichlet (walkSeq S' P.n P.mw hmw' hC') hM' hR' ΩD'

namespace PTGrid

variable {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} (Γd : PTGrid P X)

/-- **The second setting**: `P` with the sequence `S'`. -/
def P' : Setting where
  S := Γd.S'
  n := P.n
  hL := Γd.hL'
  hn := Γd.hn'
  hΩ := Γd.hΩ'
  mw := P.mw
  RW := P.RW
  hmw := Γd.hmw'
  hMw := Γd.hMw'
  hC := Γd.hC'
  hM := Γd.hM'
  hR := Γd.hR'
  ΩD := Γd.ΩD'
  hWd := Γd.hWd'
  hD := Γd.hD'
  ccube := P.ccube
  cE := P.cE
  cGam := P.cGam
  cGam' := P.cGam'
  γ := P.γ
  β := P.β
  βd := P.βd
  RX := P.RX
  hcGam' := P.hcGam'
  hcGam := P.hcGam
  hcE := P.hcE
  hcc := P.hcc
  hc48 := P.hc48
  hγ := P.hγ
  hβ := P.hβ
  hββ := P.hββ
  hβd := P.hβd
  Br := P.Br
  hBr := P.hBr

/-- The bundled setting of `WGrid.ofSetting`. -/
def base : WGrid :=
  WGrid.ofSetting P.S Γd.S' P.n P.hn Γd.hk Γd.hLL P.mw P.hmw Γd.hmw' P.hC Γd.hC' Γd.hR4 Γd.hR4' P.hM P.hR Γd.hM'
    Γd.hR' P.hWd Γd.hWd' P.hD Γd.hD' (fineSet P.S X) Γd.τ Γd.hO Γd.hO' 1 0 le_rfl (by have := Γd.hmw4; show 1 + 1 ≤ P.mw; omega)
    (by have := Γd.hmw4; show 1 + 1 ≤ P.mw; omega) P.RW Γd.hRW P.hMw Γd.hT Γd.hMw' Γd.hT'
    (by have := P.hL; omega) Γd.hmw4

/-- **The bundled setting of the grid-map lemmata**: the setting `base` of `WGrid.ofSetting`, with its data written
out, so that its sequences, its set, and its grid map are those of `P`, `S'`, `X`, and `τ` by the unfolding of one
definition. -/
def grid : WGrid where
  S := P.S
  S' := Γd.S'
  n := P.n
  hn := P.hn
  hn' := Γd.base.hn'
  hk := Γd.hk
  hL := Γd.hLL
  hjk := Γd.base.hjk
  mw := P.mw
  hmw := P.hmw
  hmw' := Γd.hmw'
  hC := P.hC
  hC' := Γd.hC'
  hR4 := Γd.hR4
  hR4' := Γd.hR4'
  hMw := Γd.base.hMw
  hMw' := Γd.base.hMw'
  hmw4 := Γd.hmw4
  hM := P.hM
  hR := P.hR
  hM' := Γd.hM'
  hR' := Γd.hR'
  ΩD := P.ΩD
  ΩD' := Γd.ΩD'
  hWd := P.hWd
  hWd' := Γd.hWd'
  hD := P.hD
  hD' := Γd.hD'
  X := fineSet P.S X
  τ := Γd.τ
  hcorr := Γd.base.hcorr
  hOcorr := Γd.base.hOcorr
  hDcorr := Γd.base.hDcorr
  hDstep := Γd.base.hDstep
  hsm := Γd.base.hsm
  hsm' := Γd.base.hsm'
  hsm40 := Γd.base.hsm40
  hsm40' := Γd.base.hsm40'
  e := 1
  m' := 0
  hme := le_rfl
  heM := Γd.base.heM
  heM' := Γd.base.heM'
  ρB := Γd.base.ρB
  Rd := Γd.base.Rd
  R := Γd.base.R
  hρB := Γd.base.hρB
  hρB3 := Γd.base.hρB3
  hρB9 := Γd.base.hρB9
  hρB10 := Γd.base.hρB10
  hNB := Γd.base.hNB
  hNB' := Γd.base.hNB'
  hRR := Γd.base.hRR
  hsmall := Γd.base.hsmall
  hsmall' := Γd.base.hsmall'
  hRd := Γd.base.hRd
  hpu := Γd.base.hpu
  hlb := Γd.base.hlb
  hlb' := Γd.base.hlb'

lemma grid_X : Γd.grid.X = fineSet P.S X := rfl

lemma grid_n : Γd.grid.n = P.n := rfl

end PTGrid

end PairTerms
end CoreLean

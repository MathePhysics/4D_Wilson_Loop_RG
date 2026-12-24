module

public import CoreLean.PairTerms12
public import CoreLean.PairTerms14

@[expose] public section

/-! # `lem:pair-terms`(iii)

BALABAN_CORE.tex, `lem:pair-terms`(iii): "Let two settings, a polymer `X ⊂ Λ`, and a grid map `τ` of `X` with
`τ(X) ⊂ Λ'` be as in Corollary `cor:determinant-locality`, and let `q ∈ 𝔓_X` with `τ_*q ∈ 𝔓'_{τ(X)}`. Then
`𝖤'^d(τ(X); τ_*q) = 𝖤^d(X; q)` and `𝖹'(τ(X); τ_*q) = 𝖹(X; q)`."

The second identity (`ZPair_map`) is `WGrid.zsum_map` at the configurations of `q` and of `τ_*q`, which correspond on
the fine sites of `X` (`pairConfig_push`), for the cells of `π_{n+1}` in `X` and in `τ(X)`; its size conditions follow
from the setting (`6Ma_{n+1} ≤ ℓ_𝕋` from `10M < L^{m_𝕋}` and `n < k`, and `7L ≤ M` from `20L ≤ M`). The first identity
is `EdPair_map`.

The statement (`pair_terms_iii`): the polymer `τ(X)` is a set `X'` of the second torus which is a union of cubes of
`π'_{n+1}` and whose fine sites are the images of those of `X` (these two properties determine it); the transport
`τ_*q` is `WGrid.pairPush`. The families of `lem:determinant-polymers` (`DetData`) are those of the statement of
`lem:pair-terms`, arbitrary walk families with the properties of `lem:determinant-polymers`; the conclusion of
`lem:walk-locality` for the two families (`hloc`) and the correspondence of the sets of bonds at the bonds with both
ends in `X` (`hS`) are the two facts which the core's proof of `cor:determinant-locality` draws from the families of
`lem:logarithm-walks` and from `𝖻^*(Λ)`, `𝖻^*(Λ')`, and they are hypotheses here.
* `ZPair_map`, `pair_terms_iii`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps RetainedSmallField
  MultiscaleAverages RetainedUnit SequenceIndex BlockFormDirichlet.LayerBump PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (hG) in
/-- **`lem:pair-terms`(iii), the second identity**: `𝖹'(τ(X); τ_*q) = 𝖹(X; q)`. -/
theorem ZPair_map {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} (hXd : IsLocDomain P.S (P.n + 1) X)
    (Γd : PTGrid P X) {X' : Set (Tor (ellT Γd.S'.L Γd.S'.mT))}
    (hX'c : IsCubeUnion Γd.S' (gridSide Γd.S' (Γd.S'.L ^ Γd.S'.mM) (P.n + 1)) X')
    (hXX' : Γd.τ.map '' fineSet P.S X = fineSet Γd.S' X') (q : PairOn (N := N) P.S X) :
    ZPair hG Γd.P' X' (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q) = ZPair hG P X q := by
  have hXc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X := hXd.isCubeUnion
  have hm : Γd.P'.m = P.m := by show Γd.S'.mM + 1 = P.S.mM + 1; rw [Γd.hMM]
  have hside' : Γd.P'.side = piSide (S := Γd.grid.T') P.m Γd.grid.n := by
    show piSide (S := Γd.P'.T) Γd.P'.m Γd.P'.n = _; rw [hm]; rfl
  have hmn' : P.m + Γd.grid.n ≤ Γd.grid.T'.mT + Γd.grid.T'.k := by
    have := Γd.P'.hmn; rw [hm] at this; exact this
  -- the cells of `X` and of `τ(X)`
  have hXX : Γd.grid.X = Γd.grid.T.ef ⁻¹' ⋃ c ∈ (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))),
      cell (piSide (S := Γd.grid.T) P.m Γd.grid.n) c := (P.fine_cen_union hXc).symm
  have hX' : Γd.grid.τ.map '' Γd.grid.X = Γd.grid.T'.ef ⁻¹' ⋃ c' ∈ {c : Tor (ellT Γd.S'.L Γd.S'.mT) |
      c ∈ Γd.P'.cen X'}, cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c' := by
    rw [← hside']; exact hXX'.trans (Γd.P'.fine_cen_union hX'c).symm
  have hC'L : ∀ c' ∈ {c : Tor (ellT Γd.S'.L Γd.S'.mT) | c ∈ Γd.P'.cen X'}, c' ∈ Lat (ellT Γd.grid.T'.L Γd.grid.T'.mT)
      (piSide (S := Γd.grid.T') P.m Γd.grid.n) := fun c hc => by
    rw [← hside']; exact (Γd.P'.mem_cen.1 hc).1
  have hXU : X = ⋃ c ∈ (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))),
      cell (piSide (S := Γd.grid.T) P.m Γd.grid.n) c := Set.ext fun y => (P.mem_cen_union hXc).symm
  have hX'U : X' = ⋃ c ∈ {c : Tor (ellT Γd.S'.L Γd.S'.mT) | c ∈ Γd.P'.cen X'},
      cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c := by
    rw [← hside']; exact Set.ext fun y => (Γd.P'.mem_cen_union hX'c).symm
  -- the sizes
  have hL3 : 3 ≤ P.S.L := P.S.three_le_L
  have hmT : P.S.mM + 1 ≤ P.S.mT := by
    by_contra h
    have h1 : P.S.L ^ P.S.mT ≤ P.S.L ^ P.S.mM := Nat.pow_le_pow_right P.S.Lpos (by omega)
    have := Γd.hT
    omega
  have hmT' : P.S.mM + 1 ≤ Γd.S'.mT := by
    by_contra h
    have h1 : Γd.S'.L ^ Γd.S'.mT ≤ Γd.S'.L ^ Γd.S'.mM := Nat.pow_le_pow_right Γd.S'.Lpos (by rw [Γd.hMM]; omega)
    have := Γd.hT'
    omega
  have hsz : ∀ k mT : ℕ, P.n + 1 ≤ k → P.S.mM + 1 ≤ mT →
      6 * P.S.L ^ (P.S.mM + 1 + P.n) ≤ 2 * P.S.L ^ (mT + k) := fun k mT hk hmT => by
    have h1 : P.S.L ^ (P.S.mM + 1 + P.n + 1) ≤ P.S.L ^ (mT + k) := Nat.pow_le_pow_right P.S.Lpos (by omega)
    have h2 : P.S.L ^ (P.S.mM + 1 + P.n + 1) = P.S.L ^ (P.S.mM + 1 + P.n) * P.S.L := pow_succ _ _
    have h3 : P.S.L ^ (P.S.mM + 1 + P.n) * 3 ≤ P.S.L ^ (P.S.mM + 1 + P.n) * P.S.L := Nat.mul_le_mul_left _ hL3
    omega
  have hN : 6 * Γd.grid.S.L ^ (Γd.grid.S.mM + 1 + Γd.grid.n) ≤ SequenceAverages.N0 Γd.grid.T := by
    rw [SequenceAverages.N0_eq]
    exact hsz _ _ P.hn hmT
  have hN' : 6 * Γd.grid.S.L ^ (Γd.grid.S.mM + 1 + Γd.grid.n) ≤ SequenceAverages.N0 Γd.grid.T' := by
    rw [SequenceAverages.N0_eq, show Γd.grid.T'.L = P.S.L from Γd.hLL]
    exact hsz _ _ (by rw [show Γd.grid.T'.k = P.S.k from Γd.hk]; exact P.hn) hmT'
  have hMw7 : 7 * Γd.grid.S.L ≤ Γd.grid.S.L ^ Γd.grid.S.mM := by
    have := P.twentyL_le_M; show 7 * P.S.L ≤ P.S.L ^ P.S.mM; omega
  have h := WGrid.zsum_map Γd.grid hG Γd.hMM P.hmn hmn' Γd.hv hN hN' hMw7 (C := (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))))
    (fun c hc => (P.mem_cen.1 hc).1) hXX hC'L hX' hXU hX'U
    (U := pairConfig P.S q) (U' := pairConfig Γd.S' (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q))
    (fun x hx μ => WGrid.pairConfig_push (G := Γd.grid) subset_rfl hXX' q hx μ)
  exact h

/-- **`lem:pair-terms`(iii)** (see the module documentation): for two settings as in `cor:determinant-locality` (the
setting `P` and the bundled second setting and grid map `Γd`, with the families of `lem:determinant-polymers` `D`, `D'`
of the two settings, which satisfy the conclusion of `lem:walk-locality`, and their sets of bonds, which correspond at
the bonds with both ends in `X`), a polymer `X ⊂ Λ` of `π_{n+1}`, its image `τ(X) = X' ⊂ Λ'` (the union of cubes of
`π'_{n+1}` whose fine sites are the images of those of `X`), and a pair `q ∈ 𝔓_X` with `τ_*q ∈ 𝔓'_{τ(X)}`:
`𝖤'^d(τ(X); τ_*q) = 𝖤^d(X; q)` and `𝖹'(τ(X); τ_*q) = 𝖹(X; q)`. -/
theorem pair_terms_iii (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {P : Setting}
    (D : DetData P G) {X : Set (Tor (ellT P.S.L P.S.mT))} (hXΛ : X ⊆ D.Λ) (hXd : IsLocDomain P.S (P.n + 1) X)
    (Γd : PTGrid P X) (D' : DetData Γd.P' G) {X' : Set (Tor (ellT Γd.S'.L Γd.S'.mT))} (hX'Λ : X' ⊆ D'.Λ)
    (hX'c : IsCubeUnion Γd.S' (gridSide Γd.S' (Γd.S'.L ^ Γd.S'.mM) (P.n + 1)) X')
    (hXX' : Γd.τ.map '' fineSet P.S X = fineSet Γd.S' X')
    (hloc : Γd.grid.WalkLocalityConcl Γd.grid.inn.transportD Γd.grid.inn.transportD (P.Q G) (Γd.P'.Q G) D.ω D.K
      D'.ω D'.K)
    (hS : ∀ (c : LBond Γd.grid.T) (hc : initialFine Γd.grid.T c ∈ Γd.grid.X),
      WGrid.bondEnd Γd.grid.T c ∈ Γd.grid.X → (Γd.grid.lbMap c hc ∈ D'.Sset ↔ c ∈ D.Sset))
    {q : PairOn (N := N) P.S X} (hq : q ∈ space hG P X)
    (hq' : WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q ∈ space hG Γd.P' X')
    (hgood : Γd.grid.τ.σ = 1 ∨ ∀ x ∈ Xminus P.T X, SGoodCOn (S := P.T) Γd.grid.X (pairConfig P.S q) x (P.T.toDomSeq.sc x + 1)) :
    EdPair hG Γd.P' D'.ω D'.K D'.Sset X' (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q) =
        EdPair hG P D.ω D.K D.Sset X q ∧
      ZPair hG Γd.P' X' (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q) = ZPair hG P X q :=
  ⟨EdPair_map hGc hconn D hXΛ hXd Γd D' hX'Λ hX'c hXX' hloc hS hq hq' hgood, ZPair_map hG hXd Γd hX'c hXX' q⟩

end PairTerms
end CoreLean

module

public import CoreLean.GridDetLoc5
public import CoreLean.LAPotTransport
public import CoreLean.PairTerms10
public import CoreLean.PairTerms9
public import CoreLean.LASpaceChoicePush
public import CoreLean.PairTerms13

@[expose] public section

/-! # `lem:pair-terms`(iii): `𝖤'^d(τ(X); τ_*q) = 𝖤^d(X; q)`

BALABAN_CORE.tex, proof of `lem:pair-terms`(iii): "The first identity is Corollary `cor:determinant-locality` at the
quadruple `q₁` of `q`, whose transport is the quadruple `q₁` of `τ_*q` with the transported real part and forms, the
differences being carried by the grid map; by (ii) the values at these quadruples are the values of the functions at
the pairs."

Let `C`, `C'` be representatives of `q` and of `τ_*q` (`space`), `Φ = q₁(C)`, and `Ψ = τ_*Φ` the transported quadruple
(`GridMap.transportQuad`). Then:
* `Ψ` has the configuration of `τ_*q`, the configuration `1` off the bonds of `τ(X)` being that of both
  (`pairConfig_push`), so `Ψ` and `q₁(C')` have the same configuration; at an interior bond of `τ(X)`, the image of an
  interior bond of `X` (`interior_mapW_iff`), the second entry of `Ψ` is that of `Φ` (`Ds2_map`, `D0_map`), the second
  entry of the pair `q` (`Rep.q1_J`), which is that of `τ_*q` (`formValue_push`) and of `q₁(C')`; `Ψ` takes its values
  in `G^c` and its `K` is a `2`-form (`transport_skew`). `Ψ` is admissible on `τ(X⁻) = X'⁻` (`admissible_push`,
  `WGrid.image_Xminus`), so `lem:pair-terms`(ii) (`Ed_congr_second`) gives `𝖤'^d(τX)` at `q₁(C')` equal to that at `Ψ`.
* The cells of `τ(X)` are the images of those of `X` (`WGrid.centres_eq_image`), and `cor:determinant-locality` at
  quadruples admissible on `X⁻` and `τ(X⁻)` (`WGrid.determinant_locality_coreW`) gives `𝖤'^d(τX)` at `Ψ` equal to
  `𝖤^d(X)` at `Φ`.
* `EdPair_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps RetainedSmallField
  MultiscaleAverages RetainedUnit SequenceIndex BlockFormDirichlet.LayerBump PairConcrete RetainedVariational
  SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The term `𝖤^d(X)` for two equal exponents `m` of the cells and equal sets of centres. -/
lemma Ed_eq_of_m {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : WalkBridge.GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (hmn₁ : m₁ + n ≤ S.mT + S.k) (hmn₂ : m₂ + n ≤ S.mT + S.k) {I : Type} (ω : I → RWalk hD RW)
    (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (Sset : Finset (LBond S)) {C₁ C₂ : Finset (Tor (ellT S.L S.mT))} (hC : C₁ = C₂) (Φ : Quad S N) :
    Ed hG hmn₁ ω K Sset C₁ Φ = Ed hG hmn₂ ω K Sset C₂ Φ := by
  subst h hC
  rfl

/-- **`lem:pair-terms`(iii), the first identity**: `𝖤'^d(τ(X); τ_*q) = 𝖤^d(X; q)` (see the module documentation). The
families of `lem:determinant-polymers` of the two settings (`DetData`) are given with the conclusion of
`lem:walk-locality` (`hloc`) and with sets of bonds which correspond at the bonds with both ends in `X` (`hS`), the
core's `𝖻^*(Λ)` and `𝖻^*(Λ')`. For permuted directions the averages of the pair are good on `X^-` (`hgood`). -/
theorem EdPair_map (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {P : Setting}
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
      EdPair hG P D.ω D.K D.Sset X q := by
  obtain ⟨C⟩ := hq
  obtain ⟨C'⟩ := hq'
  have hXc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X := hXd.isCubeUnion
  have hXΩ : X ⊆ P.S.Ω (P.n + 1) := hXΛ.trans D.hΛO
  have hX'Ω : X' ⊆ Γd.S'.Ω (P.n + 1) := hX'Λ.trans D'.hΛO
  rw [EdPair_eq hGc hconn D.hSE D.Sset hXΩ hXc C, EdPair_eq hGc hconn D'.hSE D'.Sset hX'Ω hX'c C']
  -- the exponent `m` of the cells of the two settings: the same `M`
  have hm : Γd.P'.m = P.m := by show Γd.S'.mM + 1 = P.S.mM + 1; rw [Γd.hMM]
  have hside' : Γd.P'.side = piSide (S := Γd.grid.T') P.m Γd.grid.n := by
    show piSide (S := Γd.P'.T) Γd.P'.m Γd.P'.n = _; rw [hm]; rfl
  have hmn' : P.m + Γd.grid.n ≤ Γd.grid.T'.mT + Γd.grid.T'.k := by
    have := Γd.P'.hmn; rw [hm] at this; exact this
  have hMwm' : (20 + 2 * P.RW) * Γd.grid.T'.L * Γd.grid.T'.L ^ Γd.grid.T'.mM ≤ Γd.grid.T'.L ^ P.m := by
    have := Γd.P'.hMwm; rw [hm] at this; exact this
  -- the cells of `τ(X)` are the images of those of `X`
  have hXX : Γd.grid.X = Γd.grid.T.ef ⁻¹' ⋃ c ∈ P.cen X, cell P.side c := (P.fine_cen_union hXc).symm
  have hX' : Γd.grid.τ.map '' Γd.grid.X =
      Γd.grid.T'.ef ⁻¹' ⋃ c' ∈ Γd.P'.cen X', cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c' := by
    rw [← hside']; exact hXX'.trans (Γd.P'.fine_cen_union hX'c).symm
  have hC'L : ∀ c' ∈ Γd.P'.cen X', c' ∈ Lat (ellT Γd.grid.T'.L Γd.grid.T'.mT)
      (piSide (S := Γd.grid.T') P.m Γd.grid.n) := fun c hc => by
    rw [← hside']; exact (Γd.P'.mem_cen.1 hc).1
  have hcen : Γd.P'.cen X' = (P.cen X).image Γd.grid.cellMap :=
    WGrid.centres_eq_image Γd.grid P.hmn hmn' Γd.hv (fun c hc => (P.mem_cen.1 hc).1) hXX hC'L hX'
  -- `τ(X⁻) = X'⁻`
  have hXU : (⋃ c ∈ (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))),
      cell (piSide (S := Γd.grid.T) P.m Γd.grid.n) c) = X :=
    Set.ext fun y => P.mem_cen_union hXc
  have hX'U : (⋃ c ∈ {c : Tor (ellT Γd.S'.L Γd.S'.mT) | c ∈ Γd.P'.cen X'},
      cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c) = X' := by
    rw [← hside']; exact Set.ext fun y => Γd.P'.mem_cen_union hX'c
  have hWim : Γd.grid.τ.map '' Xminus P.T X = Xminus Γd.P'.T X' := by
    have h := WGrid.image_Xminus Γd.grid (C := (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))))
      (fun c hc => (P.mem_cen.1 hc).1) hXX (C' := {c : Tor (ellT Γd.S'.L Γd.S'.mT) | c ∈ Γd.P'.cen X'})
      hC'L hX'
    have e1 : Xminus P.T X = Xminus Γd.grid.T (⋃ c ∈ (↑(P.cen X) : Set (Tor (ellT P.S.L P.S.mT))),
        cell (piSide (S := Γd.grid.T) P.m Γd.grid.n) c) := congrArg (Xminus P.T) hXU.symm
    have e2 : Xminus Γd.P'.T X' = Xminus Γd.grid.T' (⋃ c ∈ {c : Tor (ellT Γd.S'.L Γd.S'.mT) | c ∈ Γd.P'.cen X'},
        cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c) := congrArg (Xminus Γd.P'.T) hX'U.symm
    rw [e1, e2]
    exact h
  have hWX : Xminus P.T X ⊆ Γd.grid.X := fun x hx => hx.1
  -- the sizes
  have hN0 : SequenceAverages.N0 Γd.grid.T = 2 * Γd.grid.S.L ^ (Γd.grid.T.mT + Γd.grid.T.k) :=
    SequenceAverages.N0_eq _
  have hN0' : SequenceAverages.N0 Γd.grid.T' = 2 * Γd.grid.S.L ^ (Γd.grid.T'.mT + Γd.grid.T'.k) := by
    rw [SequenceAverages.N0_eq, show Γd.grid.T'.L = Γd.grid.S.L from Γd.grid.hL]
  have hs := det_sizes (q2 := 0) P.h4L P.hMwm P.hmn (Nat.zero_le _)
  have hs' := det_sizes (q2 := 0) P.h4L P.hMwm hmn' (Nat.zero_le _)
  have hsa : 2 * (P.RW + 9 + 1) * Γd.grid.S.L ^ (Γd.grid.mw + Γd.grid.n) ≤ SequenceAverages.N0 Γd.grid.T := by
    rw [hN0]; exact hs.2.2.le
  have hsa' : 2 * (P.RW + 9 + 1) * Γd.grid.S.L ^ (Γd.grid.mw + Γd.grid.n) < SequenceAverages.N0 Γd.grid.T' := by
    rw [hN0']; exact hs'.2.2
  have hN7 : 7 ≤ SequenceAverages.N0 Γd.grid.T := by
    have := (Γd.grid.eight_lt_N0).1; omega
  have hN7' : 7 ≤ SequenceAverages.N0 Γd.grid.T' := by
    have := (Γd.grid.eight_lt_N0).2; omega
  -- the local domains correspond
  have hQ : DomCorr (P.Q G) (Γd.P'.Q G) :=
    QGamXT_corr (S := P.T) (S' := Γd.P'.T) (hM := P.hM) (hR := P.hR) (hM' := Γd.P'.hM) (hR' := Γd.P'.hR)
      Γd.hLL Γd.hk G P.ccube P.cE P.RX P.cGam P.RW P.n P.cGam' P.γ P.β
  -- the transported quadruple
  have hΨadm : WalkFamilies.Admissible Γd.P'.hD Γd.P'.RW (Γd.P'.Q G) (Xminus Γd.P'.T X')
      (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1) := by
    rw [← hWim]
    exact Γd.grid.admissible_push hQ hWX hsa hsa' (RepC.admissible (P := P) hXΩ hXc C)
      ⟨Γd.grid.τ.transportQuad_eqOn hWX hWX C.r.q1, hgood⟩
  have hU : (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).U = C'.r.q1.U := by
    funext μ y
    by_cases hy : ∃ x, x ∈ Γd.grid.X ∧ Γd.grid.τ.map x = y
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨μ, rfl⟩ := Γd.grid.τ.σ.surjective μ
      rw [(Γd.grid.τ.transportQuad_map C.r.q1 hx hx).1 μ]
      exact (WGrid.pairConfig_push (G := Γd.grid) subset_rfl hXX' q hx μ).symm
    · have h1 : (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).U μ y = 1 := by
        show Γd.grid.τ.transport Γd.grid.X 1 (C.r.q1.U (Γd.grid.τ.σ.symm μ)) y = 1
        unfold GridMap.transport
        rw [dif_neg]
        rintro ⟨x, hx, hxy⟩
        exact hy ⟨x, hx.1, hxy⟩
      rw [h1]
      show 1 = supportedConfigValue Γd.S' (fineSet Γd.S' X') (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q).1 μ y
      unfold supportedConfigValue
      rw [dif_neg]
      intro hb
      have hy' : y ∈ fineSet Γd.S' X' := hb.1
      rw [← hXX'] at hy'
      obtain ⟨x, hx, hxy⟩ := hy'
      exact hy ⟨x, hx, hxy⟩
  have hok : WalkFamilies.VOk G (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1) := by
    refine ⟨fun μ x => ?_, fun μ ν x => ?_⟩
    · rw [hU]
      exact (C'.r.vok hGc hconn).1 μ x
    · show Γd.grid.τ.transport Γd.grid.X 0 (C.r.K (Γd.grid.τ.σ.symm ν) (Γd.grid.τ.σ.symm μ)) x =
        -Γd.grid.τ.transport Γd.grid.X 0 (C.r.K (Γd.grid.τ.σ.symm μ) (Γd.grid.τ.σ.symm ν)) x
      exact transport_skew Γd.grid.τ Γd.grid.X C.r.skew _ _ x
  have hXX'g : Γd.grid.τ.map '' Γd.grid.X = fineSet Γd.S' X' := hXX'
  have hJ : ∀ μ y, IsInteriorBond Γd.P'.T (Γd.P'.T.ef ⁻¹' ⋃ c ∈ Γd.P'.cen X', cell Γd.P'.side c) μ y →
      (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).J μ y = C'.r.q1.J μ y := by
    intro μ' y hy
    obtain ⟨μ, rfl⟩ := Γd.grid.τ.σ.surjective μ'
    have hy' : IsInteriorBond Γd.S' (fineSet Γd.S' X') (Γd.grid.τ.σ μ) y := Γd.P'.interior_cen hX'c hy
    rw [C'.r.q1_J (Γd.grid.τ.σ μ) y hy']
    have hy0 : y ∈ Γd.grid.τ.map '' Γd.grid.X := by rw [hXX'g]; exact hy'.1.1
    obtain ⟨x, hx, rfl⟩ := hy0
    have hint : IsInteriorBond P.S (fineSet P.S X) μ x := by
      have h := interior_mapW_iff Γd.grid.τ hN7 hN7' (W := Γd.grid.X) subset_rfl hx μ
      rw [hXX'g] at h
      exact h.1 hy'
    have hfv : formValue Γd.P'.S X' (WGrid.pairPush (G := Γd.grid) subset_rfl hXX' q).2 (Γd.grid.τ.σ μ) (Γd.grid.τ.map x) =
        formValue P.S X q.2 μ x := WGrid.formValue_push (G := Γd.grid) subset_rfl hXX' q hx μ
    rw [hfv, ← C.r.q1_J μ x hint]
    have hUb : ∀ ν z, z ∈ bondsOf Γd.grid.X ν →
        (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).U (Γd.grid.τ.σ ν) (Γd.grid.τ.map z) = C.r.q1.U ν z := fun ν z hz =>
      (Γd.grid.τ.transportQuad_map C.r.q1 hz.1 hz.1).1 ν
    have hK : ∀ ν κ z, z ∈ Γd.grid.X →
        (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).K (Γd.grid.τ.σ ν) (Γd.grid.τ.σ κ) (Γd.grid.τ.map z) = C.r.q1.K ν κ z := fun ν κ z hz =>
      (Γd.grid.τ.transportQuad_map C.r.q1 hz hz).2.1 ν κ
    have hψ : ∀ z, z ∈ Γd.grid.X →
        (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).ψ (Γd.grid.τ.map z) = C.r.q1.ψ z := fun z hz =>
      (Γd.grid.τ.transportQuad_map C.r.q1 hz hz).2.2.1
    have hp : (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).p (Γd.grid.τ.σ μ) (Γd.grid.τ.map x) = C.r.q1.p μ x :=
      (Γd.grid.τ.transportQuad_map C.r.q1 hx hx).2.2.2 μ
    have e1 := Ds2_map Γd.grid.τ hN7 hN7' subset_rfl (PairConcrete.aC Γd.grid.T) hUb hK hint
    have e2 := D0_map Γd.grid.τ hN7 hN7' subset_rfl (PairConcrete.aC Γd.grid.T) hUb hψ hint.1
    show Ds2 (PairConcrete.aC Γd.grid.T') (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).U
        (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).K (Γd.grid.τ.σ μ) (Γd.grid.τ.map x) +
      D0 (PairConcrete.aC Γd.grid.T') (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).U
        (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).ψ (Γd.grid.τ.σ μ) (Γd.grid.τ.map x) +
      (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1).p (Γd.grid.τ.σ μ) (Γd.grid.τ.map x) =
      Ds2 (PairConcrete.aC Γd.grid.T) C.r.q1.U C.r.q1.K μ x + D0 (PairConcrete.aC Γd.grid.T) C.r.q1.U C.r.q1.ψ μ x +
        C.r.q1.p μ x
    rw [Γd.grid.aC_eq, e1, e2, hp]
    rfl
  -- `𝖤'^d(τX)` at `q₁(C')` is its value at `Ψ`
  have step1 : Ed hG Γd.P'.hmn D'.ω D'.K D'.Sset (Γd.P'.cen X') (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1) =
      Ed hG Γd.P'.hmn D'.ω D'.K D'.Sset (Γd.P'.cen X') C'.r.q1 :=
    Ed_congr_second hG Γd.P'.hmn D'.hSE D'.Sset (Γd.P'.cen X') (walks_sub_Xminus hX'c) (C'.r.vok hGc hconn) hok
      (RepC.admissible (P := Γd.P') hX'Ω hX'c C') hΨadm hU hJ
  -- `cor:determinant-locality` at `Φ` and `Ψ`
  have hW' : ∀ ω₁ : RWalk Γd.grid.hD' P.RW, Xplus Γd.grid.n ω₁ ⊆
      ⋃ c' ∈ (P.cen X).image Γd.grid.cellMap, cell (piSide (S := Γd.grid.T') P.m Γd.grid.n) c' →
      ω₁.X ⊆ Γd.grid.τ.map '' Xminus P.T X := fun ω₁ h => by
    rw [hWim]
    rw [← hcen, ← hside'] at h
    exact walks_sub_Xminus (P := Γd.P') hX'c ω₁ h
  have hE : Γd.grid.τ.QuadCorr (Xminus P.T X) C.r.q1 (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1) :=
    ⟨Γd.grid.τ.transportQuad_eqOn hWX hWX C.r.q1, hgood⟩
  have step2 := Γd.grid.determinant_locality_coreW hG (fun x hx => Γd.hO x hx) P.hmn hmn' Γd.hv P.h4L P.hMwm
    D.hsep P.hRM Γd.P'.h4L hMwm' D'.hsep Γd.P'.hRM hQ D.hK D'.hK D.hδ D'.hδ hloc (P.cen X)
    (fun c hc => (P.mem_cen.1 hc).1) hXX D.Sset D'.Sset D.hSn D'.hSn hS hWX (walks_sub_Xminus hXc) hW'
    (RepC.admissible (P := P) hXΩ hXc C) hE
  rw [← step1]
  exact (Ed_eq_of_m (hG := hG) hm Γd.P'.hmn hmn' D'.ω D'.K D'.Sset hcen
    (Γd.grid.τ.transportQuad Γd.grid.X C.r.q1)).trans step2

end PairTerms
end CoreLean

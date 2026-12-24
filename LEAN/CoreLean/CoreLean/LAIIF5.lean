module

public import CoreLean.LAA2Final

@[expose] public section

/-! # The first three terms under a grid map with the old families corresponding on the domains in `Y` only

BALABAN_CORE.tex, `prop:localised-action`(ii), the last statement: the hypothesis on the old terms is
"`𝐄'^{(j)}(τ(X'), τ_*·, τ(z)) = 𝐄^{(j)}(X', ·, z)` for the domains `X' ⊂ Y` at scales `j ⩽ n` and their base points `z`".
The theorems `KDirect_consMap`, `consKfP_consMap`, `consTerm_F12`, `VpairQ_three_grid` ask it for every set `X` whose fine
sites lie in `X̂`; they read it only at the terms `(j, X, z)` of the data (`OldTerm.Mem`: `1 ⩽ j ⩽ n`, `X` a domain at
the scale `j`, `z` a base point in `X`) with `X̂ ⊂ Y` (the constituents of `F12`), whose fine sites lie in the cells of `Y`
(`ef_mem_centreYc_hat`). The `_Y` versions ask it for these only: `(OldTerm.triple j X z).Mem OD` and the fine sites of
`X` in `⋃_{c ∈ Y} □_c`. The proofs are those of the originals.
The versions `consTerm_F12_YR`, `VpairQ_three_grid_YR` ask the quadruples to correspond on a region `R` about the cells of
`Y` only.
* `KDirect_consMap_Y`, `consKfP_consMap_Y`, `consTerm_F12_Y`, `VpairQ_three_grid_Y`, `consTerm_F12_YR`,
  `VpairQ_three_grid_YR`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

section KfY

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid} {N : ℕ} [NeZero N]

section CarriedMem

variable {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X)
  (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')

include hXX hXX' in
/-- **The constituents of the first kind agree** (`KDirect_carried_S`) when the terms correspond at the pairs of a set
`PS` which contains the moved pairs read at `H`: the derivative at `τ = 0` depends on the values near `0` only. -/
theorem KDirect_carried_mem {GG : GaugeGroup N} (hG : GG.LieInput) {n : ℕ} (E : TermFamily (N := N) G.S)
    (E' : TermFamily (N := N) G.S') (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT))
    (PS : Set (PairOn (N := N) G.T X))
    (hE : ∀ p : PairOn (N := N) G.T X, p ∈ PS → E' X' (pairPush hXX hXX' p) z' = E X p z)
    (i : GIdx G.S n) (i' : GIdx G.S' n) (q : PairOn (N := N) G.T X) (H : Form1 N (SequenceAverages.N0 G.T))
    (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ μ y, y ∈ SequenceOperators.bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hreg : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ofs x w ∈ G.X)
    (hζ : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) →
      zetaSite (S := G.S') i' (G.τ.map (ofs x w)) = zetaSite (S := G.S) i (ofs x w))
    (hmv : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
      movedPair G.S hG q ((t : ℂ) • restrictH (S := G.S) X H + τ • zetaField G.S (zetaSite i)
        (restrictH (S := G.S) X H)) 0 ∈ PS) :
    KDirect (S := G.S') hG E' z' i' (pairPush hXX hXX' q) H' = KDirect (S := G.S) hG E z i q H := by
  unfold KDirect
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  unfold directTerm
  refine Filter.EventuallyEq.deriv_eq ((hmv t ht).mono fun τ hτ => ?_)
  -- the moved forms agree at the corresponding sites near `𝐞⁻¹X`
  have hB : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ∀ μ,
      ((t : ℂ) • restrictH (S := G.T') X' H' + τ • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H'))
        (G.τ.σ μ) (G.τ.map (ofs x w)) = ((t : ℂ) • restrictH (S := G.T) X H + τ • zetaField G.T (zetaSite (S := G.S) i)
          (restrictH (S := G.T) X H)) μ (ofs x w) :=
    fun x hx w hw μ => by
      simp only [Pi.add_apply, Pi.smul_apply, zetaField]
      rw [restrictH_push hXX hXX' hH (hreg x hx w hw) μ, hζ x hx w hw]
      rfl
  show E' X' (movedPair G.T' hG (pairPush hXX hXX' q) ((t : ℂ) • restrictH (S := G.T') X' H' +
      τ • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H')) 0) z' =
    E X (movedPair G.T hG q ((t : ℂ) • restrictH (S := G.T) X H +
      τ • zetaField G.T (zetaSite (S := G.S) i) (restrictH (S := G.T) X H)) 0) z
  rw [movedPair_push hG hXX hXX' q _ _ fun x hx w hw => ⟨hreg x hx w hw, fun μ => hB x hx w hw μ⟩]
  exact hE _ hτ

end CarriedMem

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **`KDirect_consMap` with the old families corresponding on the domains in `Y`.** -/
theorem KDirect_consMap_Y {GG : GaugeGroup N} (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (PS : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ PS j X →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)} {i : GIdx G.S G.n}
    (hk : (Sum.inl (OldTerm.triple j X z, i) : ConsIdx G.S G.n) ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hmv : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
      movedPair G.S hG (restrictPairTo G.T Z X q) ((t : ℂ) • restrictH (S := G.S) X (formProj hG H) +
        τ • zetaField G.S (zetaSite i) (restrictH (S := G.S) X (formProj hG H))) 0 ∈ PS j X) :
    KDirect (S := G.S') (n := G.n) hG (E' j) (G.cellMap z) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
        (restrictPairTo G.T' Z' (G.domMap j X) (pairPush hZZ hZZ' q)) (formProj hG H') =
      KDirect (S := G.S) (n := G.n) hG (E j) z i (restrictPairTo G.T Z X q) (formProj hG H) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hP4 : (4 : ℤ) ≤ (P : ℤ) := by exact_mod_cast four_le_P (G := G)
  obtain ⟨⟨hk12, -⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  obtain ⟨hτT, -⟩ := (mem_consK12 OD T _ i).1 hk12
  have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab X ⊆ Y := hcc
  obtain ⟨-, -, hfine, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt ((hT _).1 hτT) hcc0
  obtain ⟨hi, -, -⟩ := f12_good hmM hvd hdN hdN' hab hab' hsm hsm' hR OD OD' hNt T hT hk
  have hXX : fineSet G.T X ⊆ G.X := fun x hx => by
    have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  rw [restrictPairTo_push hZZ hZZ' hXX hfine q]
  refine KDirect_carried_mem hXX hfine hG (E j) (E' j) z (G.cellMap z) (PS j X) (hE j X z ((hT _).1 hτT) (fun x hx => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (ef_mem_centreYc_hat G.S G.n G.mw G.hmw G.hC hab X x hx)
      exact Set.mem_iUnion₂.2 ⟨c, hcc0 hc, hxc⟩) hXX hfine) i _
    (restrictPairTo G.T Z X q) (formProj hG H) (formProj hG H') (fun μ y hy => ?_) (fun x hx w hw => ?_)
    (fun x hx w hw => ?_) hmv
  · rw [formProj_apply, formProj_apply, hH y (hXX hy.1) μ]
  · exact hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP4])
  · -- the site `x + w` is deep
    have hd : ∀ w' : Fin 4 → ℤ, (∀ ν, |w' ν| ≤ 11 * (P : ℤ)) → ofs (ofs x w) w' ∈ G.X := fun w' hw' => by
      rw [GridMaps.ofs_ofs]
      refine hdeep x hx _ fun ν => ?_
      rw [Pi.add_apply]
      have t := abs_add_le (w ν) (w' ν)
      linarith only [t, hw ν, hw' ν, hP4]
    exact gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd i hi


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **`consKfP_consMap` with the old families corresponding on the domains in `Y`**, at the pairs of the sets `PS j X`,
which contain the moved pairs read at `H`. -/
theorem consKfP_consMap_Y {GG : GaugeGroup N} (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (PS : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ PS j X →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hmv : ∀ j X z i, k = Sum.inl (OldTerm.triple j X z, i) → ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ᶠ τ : ℂ in 𝓝 0,
      movedPair G.S hG (restrictPairTo G.T Z X q) ((t : ℂ) • restrictH (S := G.S) X (formProj hG H) +
        τ • zetaField G.S (zetaSite i) (restrictH (S := G.S) X (formProj hG H))) 0 ∈ PS j X) :
    consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Z' X (pairPush hZZ hZZ' q))
        (pairConfig G.T' (pairPush hZZ hZZ' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' =
      consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Z X q) (pairConfig G.T q) hc Θc k H := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
  · exact KDirect_consMap_Y hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hG hR OD OD' hNt T hT E E' PS hE hZZ hZZ' q hk
      H H' hH (hmv j X z i rfl)
  · exact KAction_consMap hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hR OD OD' hNt T hT β β' hβ hZZ hZZ' q hk
      H H' hH
  · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)


end KfY

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`consTerm_F12` with the old families corresponding on the domains in `Y`.** -/
theorem consTerm_F12_Y (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
        (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
        (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (G.transportNL A) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
        (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)) A := by
  have hCY : (consCc G.S G.n G.mw G.hmw G.hC hmn k) ⊆ Y := (Finset.mem_filter.1 hk).2
  have hY := hR.good
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  rw [(consMap_fwd hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' hk).2]
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL'Y : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) : Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
    (Finset.image_subset_image (f := G.cellMap) hCY) hL'Y)
  refine consTerm_transport hmM hmn hmn' hvd hdN hdN' hY (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) A hsmP hsmP'
    (Real.one_lt_exp_iff.2 hκ) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (consFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hσP cset bset rM g U v hv hs hadm A h𝔟
      ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw) (hKan _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)
  · exact (consFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL A) h𝔟' ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw)
      (hKan' _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) w)
  · exact consFQ_lift hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hadmQ hadmQ' hadm𝔔 A (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
      (fun H H' h => consKfP_consMap_Y hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hG hR OD OD' hNt T hT Q Q' E E'
        (fun _ _ => Set.univ) (fun j X z h1 h2 h3 h4 p _ => hE j X z h1 h2 h3 h4 p) β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q hk
        H H' h.1 fun _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => Set.mem_univ _) w hw (hin w hw)


/-- **`consTerm_F12_Y` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about the fine
sites of the cells of `Y` (`hRY`). -/
theorem consTerm_F12_YR (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hrowsY : ∀ c : LBond G.T, c.1.2.1 ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c → c.scale = G.n →
      (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (D : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.1.2.1) w) ∈ G.X) ∧
      AgreeP G.τ.σ (Quad.move U v).U (Quad.move U' v').U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟' : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T')
      (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
      (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
        (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    -- the functions of the constituents agree at the fields of the lifts
    (hKK : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ∀ H' : Form1 N (SequenceAverages.N0 G.T'), (∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) μ y) →
        consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
          (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' =
        consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc k (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan : ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
        cset bset rM g (Quad.move U v) A p))
    (hKan' : ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
        cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hin : ∀ w ∈ openPoly (Real.exp κp), G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
      cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
      (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
      (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
      (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm))))) :
    consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
        (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k))
        (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (G.transportNL A) =
      consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
        (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)) A := by
  have hCY : (consCc G.S G.n G.mw G.hmw G.hC hmn k) ⊆ Y := (Finset.mem_filter.1 hk).2
  have hY := hR.good
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  rw [(consMap_fwd hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' hk).2]
  have hσ := sub_centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (fun c hc => (hY c (hCY hc)).1) fun c hc => (hY c hc).1
  have hσ' := sub_centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d (hCY hd)).1 (hY d (hCY hd)).2)
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hLY : finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) ⊆ Y := by
    rw [finT_liftF hσ]; exact Finset.sdiff_subset
  have hL'Y : finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) ⊆ Y.image G.cellMap := by
    rw [finT_liftF hσ']; exact Finset.sdiff_subset
  have hR0 : (0 : ℝ) < Real.exp κp := Real.exp_pos κp
  have hσP : ((finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) : Finset _) : Set _) ⊆ paramCubes (S := G.T) G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) := by
    rw [← centreSigma0_coe G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)]
    exact fun c hc => finT_sub _ hc
  have hσP' : ((finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) : Finset _) : Set _) ⊆ paramCubes (S := G.T') G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) := by
    rw [← centreSigma0_coe G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)]
    exact fun c hc => finT_sub _ hc
  have hadm := admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hLY)
  have hadm' := admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
    (Finset.image_subset_image (f := G.cellMap) hCY) hL'Y)
  refine consTerm_transport hmM hmn hmn' hvd hdN hdN' hY (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
    _ a₅ cset bset cset' bset' rM g (Quad.move U v) (Quad.move U' v') ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) A hsmP hsmP'
    (Real.one_lt_exp_iff.2 hκ) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · exact (consFQ_analyticAt_s G.S G.n G.mw G.hmw G.hC G.hD hG hPF hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hσP cset bset rM g U v hv hs hadm A h𝔟
      ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw) (hKan _ (norm_extendSig_lt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)
  · exact (consFQ_analyticAt_s G.S' G.n G.mw G.hmw' G.hC' G.hD' hG hPF' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hσP' cset' bset' rM g U' v' hv' hs'
      hadm' (G.transportNL A) h𝔟' ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw)
      (hKan' _ (norm_extendSig_lt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) hR0 hw))).comp (extendSig_analyticAt (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) w)
  · have hp : ∀ i, ‖extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w i‖ < Real.exp κp := norm_extendSig_lt _ hR0 hw
    -- the fields of the lifts correspond: `consFQ_liftR` at the indicator functions of the field
    have hcar := consFQ_liftR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn' hXcell hsmw
      ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' D hD hsD hsD' U v hv hs U' v' hv' hs'
      hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hRY hadmQ hadmQ' hadm𝔔 A (consCc G.S G.n G.mw G.hmw G.hC hmn k) hCY (fun H => if ∀ y ∈ G.X, ∀ μ, H μ y = (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A
          (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)) μ y then 1 else 0)
      (fun H' => if ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A
          (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)) μ y then 1 else 0)
      (fun H H' h => if_congr (forall₂_congr fun y hy => forall_congr' fun μ => by rw [h.1 y hy μ]) rfl rfl) w hw (hin w hw)
    refine hKK _ hp _ ?_
    by_contra hne
    exact zero_ne_one ((ite_eq_right hne).symm.trans (hcar.trans (ite_eq_left fun _ _ _ => rfl)))


/-- **`VpairQ_three_grid` with the old families corresponding on the domains in `Y`.** -/
theorem VpairQ_three_grid_Y (hG : GG.LieInput) (hGc : IsClosed GG.mats) (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ) (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    -- the inputs of `lem:remainder-local`(ii) in the second setting
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorr (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U O)
    -- the inputs at the constituents of the first two kinds
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟K' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    -- the inputs at the cubes of the step, at the functions `B ∈ O`
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n)
        (Quad.move U' v') (Y.image G.cellMap) (G.transportNL A) +
      VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) (Quad.move U' v') (Y.image G.cellMap)
        (G.transportNL A) +
      ∑ k' ∈ (consK12 OD' T').filter (fun k' => consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k' ⊆ Y.image G.cellMap),
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
          (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
          (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A) =
    VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g (yUnion G.S G.n)
        (Quad.move U v) Y A +
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) (Quad.move U v) Y A +
      ∑ k ∈ (consK12 OD T).filter (fun k => consCc G.S G.n G.mw G.hmw G.hC hmn k ⊆ Y),
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)
          cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A := by
  have hsm := hsm11_of G hTM
  have hsm' := hsm11_of' G hmM hTM'
  have hsmw := G.hsm_of hsz hTM
  have hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [mul_assoc]; exact G.hsm_of' hsz' hTM'
  have hY := hR.good
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have h1 : 1 ≤ hS G.T := G.hS_pos
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  have hadmQ' := admissible_cells_push hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadmQ
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := natLt_of_eleven (by norm_num) hsm
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := natLt_of_eleven (by norm_num) hsm'
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => by linarith only [hw i, hP0]
  have hUτ : ∀ x ∈ G.X, ∀ μ, (Quad.move U' v').U (G.τ.σ μ) (G.τ.map x) = (Quad.move U v).U μ x :=
    fun x hx μ => (hΦ.1 x hx).1 μ
  have hDP24 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((24 * hS G.S + 6 : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
    have hle : ((24 * hS G.S + 6 : ℕ) : ℤ) ≤ ((28 * hS G.S + 7 : ℕ) : ℤ) := by
      have : 24 * hS G.S + 6 ≤ 28 * hS G.S + 7 := by omega
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left hle hQ0).trans hDP
  -- the radii of the rows: `D = 17h + 4`, the boxes of `base_props`
  have hST : hS G.T = hS G.S := rfl
  have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (28 * ((hS G.T : ℕ) : ℤ) + 7) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * ((hS G.T : ℕ) : ℤ) + 7 := by rw [hST]; push_cast; ring
    rw [← e]; exact hDP
  have h6 : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast hsm3'
  have hQh : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hQD : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS G.T : ℕ) : ℤ) + 4 := by rw [hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQD, h6', hP0]
  have hrowsY := rowsY_of_region hR hUτ hDP hsm3 hsm3'
  -- the inputs of `lem:remainder-local`(ii) in the second setting
  have hcH := Classical.choose_spec (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hgH := Classical.choose_spec (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hR2' : 2 * G.S'.L ≤ G.T'.R := by
    have h : 12 * G.S'.L ≤ G.T'.R := G.hR'
    omega
  have hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ) := by
    have hp : 1 ≤ G.S'.L ^ G.mw := Nat.one_le_pow _ _ G.S'.Lpos
    have h2 : 2 * G.S'.L ≤ G.T'.R * G.S'.L ^ G.mw := by
      have := Nat.mul_le_mul_left G.T'.R hp
      omega
    exact_mod_cast h2
  have hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw := Nat.pow_le_pow_right G.S'.Lpos (by have := G.hmw4; omega)
  have h22' : 22 * G.S'.L ^ G.mw < G.S'.L ^ G.S'.mM := by
    have h := G.hMw'
    have h1' : G.S'.L ^ G.mw ≤ G.S'.L ^ (G.mw + 1) := Nat.pow_le_pow_right G.S'.Lpos (by omega)
    have h0 : 0 < G.S'.L ^ G.mw := pow_pos G.S'.Lpos _
    omega
  have h𝔔c : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔' q hx)
  have h𝔔g : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔' q hx)
  have htan := fun k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y) =>
    hcH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' hG h𝔔c hloc' (hPF')
      hκ hc₁₂ hmn' U' v' hv' hs' cset' bset' hcO' g (Y.image G.cellMap) (stepFwd hmM hvd hdN hdN' Y hR.good k hk)
      (by
        unfold stepCellsW
        rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) hsm)
          (natLt_of_eleven (by norm_num) hsm') Y hR.good k hk]
        exact Finset.image_subset_image hk) hadmQ'
  have hGan := fun y' (hy : RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))
      (hyY : yUnion G.S' G.n y' = Y.image G.cellMap) =>
    hgH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' h22' _ h𝔔g U' v' cset' bset' hcO' y' hy
      _ hyY hadmQ' g
  -- the functions of the constituents are holomorphic at the fields
  have hKan : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁ _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q OD E β cZ _ _ hc Θc j z i _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  have hKan' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁' _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q' OD' E' β' cZ' _ _ hc' Θc' j (G.τ.map z) _ _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  -- `𝐕_g`
  have hVg := VgQ_transport_Y hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmM hmn hmn' hvd hdN hdN' hsm3 hsm3'
    hO2 Y hreg hR.lat hY cset bset cset' bset' hbset hcset hRn hRn' h1 hDP rM g (Quad.move U v) (Quad.move U' v') hUτ
    hO hA hgO (fun k hk B hB => stepTerm_grid hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN'
      hmn hmn' hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD'
      U v hv hs U' v' hv' hs' hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hadmQ hadmQ' hadm𝔔 (h3s G.n le_rfl)
      (Nat.le_of_succ_le G.hjk) (natLt_of_eleven (by norm_num) hsm) (natLt_of_eleven (by norm_num) hsm') B k hk
      (h𝔟S k hk B hB) (h𝔟S' k hk B hB) (hinS k hk B hB)) htan hGan
  -- `𝐕_J`
  have hVJ := VJQ_transport hG hmM hmn hab' hvd hsm3 hsm3' Y hreg hR.lat cset bset cset' bset' hbset hcset hRn hRn'
    h1 hDP24 rM g (Quad.move U v) (Quad.move U' v') hUτ A
  -- the constituents of the first two kinds
  have hK₁ := sum_consK12_F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y
    (fun k => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A) fun k hk =>
    consTQ_zero G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn _ cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (consKfP_eq_zero hG Q OD E β cZ _ _ hc Θc k hk) _ A
  have hK₂ := sum_consK12_F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)
    (fun k' => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
      (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A)) fun k hk =>
    consTQ_zero G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' _ cset' bset' rM g
      (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k) (consKfP_eq_zero hG Q' OD' E' β' cZ' _ _ hc' Θc' k hk) _ (G.transportNL A)
  have hK := K12_sum_transport hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT'
    (fun k σ => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) σ A)
    (fun k' σ => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k') σ (G.transportNL A))
    fun k hk => consTerm_F12_Y hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'
      hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD' U v hv hs
      U' v' hv' hs' hΦ hR hrowsY hadmQ hadmQ' hadm𝔔 hab' hMs hMs' hsm hsm' h3s OD OD' hNt T T' hT hT' Q Q' E E'
      hE β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q A hk (h𝔟K k hk) (h𝔟K' k hk) (hKan k hk) (hKan' k hk) (hinK k hk)
  rw [hVg, hVJ, hK₂, hK, hK₁]


/-- **`VpairQ_three_grid_Y` with the quadruples corresponding on a region `R`** containing the boxes of the radius `4` about the fine
sites of the cells of `Y` (`hRY`). -/
theorem VpairQ_three_grid_YR (hG : GG.LieInput) (hGc : IsClosed GG.mats) (hN : 1 ≤ N)
    (h28 : 28 ≤ 2 * hS G.S' + 1) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ} (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ) (hrM : 0 < rM)
    (hc₁₂ : 0 < c₁₂)
    -- the inputs of `lem:remainder-local`(ii) in the second setting
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l) (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {R : Set (Site (SequenceAverages.N0 G.T))} (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))} {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq') (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U O)
    -- the inputs at the constituents of the first two kinds
    (h𝔟K : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟K' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL A))) ≤ c₁₂)
    -- the functions of the constituents of the first two kinds agree at the fields of the lifts
    (hKK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ∀ H' : Form1 N (SequenceAverages.N0 G.T'), (∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) μ y) →
        consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
          (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k) H' =
        consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc k (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁ : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p))
    (hKan₁' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), (∀ j z i, k ≠ Sum.inl (OldTerm.pair j z, i)) →
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p))
    (hinK : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y), ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') A (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))))
        (extendParam (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))) (restrLift (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k))) w)))
        (centreYc G.S' G.n G.mw G.hmw' G.hC' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)) (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))))
        (extendParam (finT (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))) (restrLift (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (extendSig (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))) (w ∘ (centreLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good (consCc G.S G.n G.mw G.hmw G.hC hmn k) (Finset.mem_filter.1 hk).2).symm)))))
    -- the inputs at the cubes of the step, at the functions `B ∈ O`
    (h𝔟S : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T)
        (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))) (fun _ => 1)
        (rowsOf (ZSigma G.hD G.S.mM G.n (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    (h𝔟S' : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (S := G.T')
        (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))) (fun _ => 1)
        (rowsOf (ZSigma G.hD' G.S'.mM G.n (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))))
          (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (Quad.move U' v') (G.transportNL B))) ≤ c₁₂)
    (hinS : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O, ∀ w ∈ openPoly (Real.exp κp),
      G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅
        cset bset rM g (Quad.move U v) (Quad.move U' v') B (stepYc G.S G.n G.mw G.hmw G.hC k) (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)))
        (extendParam (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k))) (restrLift (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) (extendSig (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) w)))
        (stepYc G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)) (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))))
        (extendParam (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk)))) (restrLift (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (extendSig (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' (stepFwd hmM hvd hdN hdN' Y hR.good k hk))) (w ∘ (stepLiftEquiv hmM hmn hmn' hvd hdN hdN' hR.good k (stepFwd hmM hvd hdN hdN' Y hR.good k hk) hk (stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) (hsm11_of G hTM))
        (natLt_of_eleven (by norm_num) (hsm11_of' G hmM hTM')) Y hR.good k hk)).symm))))) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n)
        (Quad.move U' v') (Y.image G.cellMap) (G.transportNL A) +
      VJQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g (rUnion G.S' G.n) (Quad.move U' v') (Y.image G.cellMap)
        (G.transportNL A) +
      ∑ k' ∈ (consK12 OD' T').filter (fun k' => consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k' ⊆ Y.image G.cellMap),
        consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
          (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
          (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A) =
    VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g (yUnion G.S G.n)
        (Quad.move U v) Y A +
      VJQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (rUnion G.S G.n) (Quad.move U v) Y A +
      ∑ k ∈ (consK12 OD T).filter (fun k => consCc G.S G.n G.mw G.hmw G.hC hmn k ⊆ Y),
        consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)
          cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A := by
  have hsm := hsm11_of G hTM
  have hsm' := hsm11_of' G hmM hTM'
  have hsmw := G.hsm_of hsz hTM
  have hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [mul_assoc]; exact G.hsm_of' hsz' hTM'
  have hY := hR.good
  have hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have h1 : 1 ≤ hS G.T := G.hS_pos
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hP0]
  have hYR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R := fun x hx => by
    have := hRY x hx 0 (fun i => by simp); rwa [ofs_zero] at this
  have hadmQ' := admissible_cells_pushR hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hYR hadmQ
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := natLt_of_eleven (by norm_num) hsm
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := natLt_of_eleven (by norm_num) hsm'
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => by linarith only [hw i, hP0]
  have hUτ : ∀ x ∈ G.X, ∀ μ, (Quad.move U' v').U (G.τ.σ μ) (G.τ.map x) = (Quad.move U v).U μ x :=
    fun x hx μ => (hΦ.1 x hx).1 μ
  have hDP24 : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((24 * hS G.S + 6 : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
    have hle : ((24 * hS G.S + 6 : ℕ) : ℤ) ≤ ((28 * hS G.S + 7 : ℕ) : ℤ) := by
      have : 24 * hS G.S + 6 ≤ 28 * hS G.S + 7 := by omega
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left hle hQ0).trans hDP
  -- the radii of the rows: `D = 17h + 4`, the boxes of `base_props`
  have hST : hS G.T = hS G.S := rfl
  have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (28 * ((hS G.T : ℕ) : ℤ) + 7) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * ((hS G.T : ℕ) : ℤ) + 7 := by rw [hST]; push_cast; ring
    rw [← e]; exact hDP
  have h6 : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast hsm3'
  have hQh : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hQD : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS G.T : ℕ) : ℤ) + 4 := by rw [hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQD, h6', hP0]
  have hrowsY := rowsY_of_region hR hUτ hDP hsm3 hsm3'
  -- the inputs of `lem:remainder-local`(ii) in the second setting
  have hcH := Classical.choose_spec (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hgH := Classical.choose_spec (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)
  have hR2' : 2 * G.S'.L ≤ G.T'.R := by
    have h : 12 * G.S'.L ≤ G.T'.R := G.hR'
    omega
  have hRM' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ) := by
    have hp : 1 ≤ G.S'.L ^ G.mw := Nat.one_le_pow _ _ G.S'.Lpos
    have h2 : 2 * G.S'.L ≤ G.T'.R * G.S'.L ^ G.mw := by
      have := Nat.mul_le_mul_left G.T'.R hp
      omega
    exact_mod_cast h2
  have hML' : G.S'.L ^ 3 ≤ G.S'.L ^ G.mw := Nat.pow_le_pow_right G.S'.Lpos (by have := G.hmw4; omega)
  have h22' : 22 * G.S'.L ^ G.mw < G.S'.L ^ G.S'.mM := by
    have h := G.hMw'
    have h1' : G.S'.L ^ G.mw ≤ G.S'.L ^ (G.mw + 1) := Nat.pow_le_pow_right G.S'.Lpos (by omega)
    have h0 : 0 < G.S'.L ^ G.mw := pow_pos G.S'.Lpos _
    omega
  have h𝔔c : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (cubeTQ_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔' q hx)
  have h𝔔g : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (Classical.choose (gaugeYW_analyticAt_zero GG hGc hN (hS G.S') h28 rM hrM)) 9 q :=
    fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔' q hx)
  have htan := fun k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y) =>
    hcH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' hG h𝔔c hloc' (hPF')
      hκ hc₁₂ hmn' U' v' hv' hs' cset' bset' hcO' g (Y.image G.cellMap) (stepFwd hmM hvd hdN hdN' Y hR.good k hk)
      (by
        unfold stepCellsW
        rw [stepFwd_cells hmM (Nat.le_of_succ_le G.hjk) hvd hdN hdN' (natLt_of_eleven (by norm_num) hsm)
          (natLt_of_eleven (by norm_num) hsm') Y hR.good k hk]
        exact Finset.image_subset_image hk) hadmQ'
  have hGan := fun y' (hy : RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1))
      (hyY : yUnion G.S' G.n y' = Y.image G.cellMap) =>
    hgH.2 G.S' rfl G.hn' G.mw G.hmw' G.hC' G.hD' hlev' hR2' hRM' hML' hR8' h22' _ h𝔔g U' v' cset' bset' hcO' y' hy
      _ hyY hadmQ' g
  -- the functions of the constituents are holomorphic at the fields
  have hKan : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k)) (Y \ (consCc G.S G.n G.mw G.hmw G.hC hmn k)))
          cset bset rM g (Quad.move U v) A p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁ _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q OD E β cZ _ _ hc Θc j z i _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  have hKan' : ∀ k (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y),
      ∀ p : centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k)) (fieldQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap) (liftF (centreSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap))
          (Y.image G.cellMap \ ((consCc G.S G.n G.mw G.hmw G.hC hmn k).image G.cellMap)))
          cset' bset' rM g (Quad.move U' v') (G.transportNL A) p) := by
    intro k hk p hp
    rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
    · exact hKan₁' _ hk (fun j' z' i' e => by cases e) p hp
    · exact consKfP_pair_analyticAt hG Q' OD' E' β' cZ' _ _ hc' Θc' j (G.τ.map z) _ _
    · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)
  -- `𝐕_g`
  have hVg := VgQ_transport_Y hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmM hmn hmn' hvd hdN hdN' hsm3 hsm3'
    hO2 Y hreg hR.lat hY cset bset cset' bset' hbset hcset hRn hRn' h1 hDP rM g (Quad.move U v) (Quad.move U' v') hUτ
    hO hA hgO (fun k hk B hB => stepTerm_gridR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN'
      hmn hmn' hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD'
      U v hv hs U' v' hv' hs' hΦ hY hR.deepP hsmP hsmP' hR.marg11 hrowsY hRY hadmQ hadmQ' hadm𝔔 (h3s G.n le_rfl)
      (Nat.le_of_succ_le G.hjk) (natLt_of_eleven (by norm_num) hsm) (natLt_of_eleven (by norm_num) hsm') B k hk
      (h𝔟S k hk B hB) (h𝔟S' k hk B hB) (hinS k hk B hB)) htan hGan
  -- `𝐕_J`
  have hVJ := VJQ_transport hG hmM hmn hab' hvd hsm3 hsm3' Y hreg hR.lat cset bset cset' bset' hbset hcset hRn hRn'
    h1 hDP24 rM g (Quad.move U v) (Quad.move U' v') hUτ A
  -- the constituents of the first two kinds
  have hK₁ := sum_consK12_F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y
    (fun k => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (Y \ consCc G.S G.n G.mw G.hmw G.hC hmn k) A) fun k hk =>
    consTQ_zero G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn _ cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k)
      (consKfP_eq_zero hG Q OD E β cZ _ _ hc Θc k hk) _ A
  have hK₂ := sum_consK12_F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)
    (fun k' => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k')
      (Y.image G.cellMap \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') (G.transportNL A)) fun k hk =>
    consTQ_zero G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' _ cset' bset' rM g
      (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k) (consKfP_eq_zero hG Q' OD' E' β' cZ' _ _ hc' Θc' k hk) _ (G.transportNL A)
  have hK := K12_sum_transport hmM hvd hdN hdN' hmn hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT'
    (fun k σ => consTQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
      (consCc G.S G.n G.mw G.hmw G.hC hmn k) cset bset rM g (Quad.move U v) ((consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Zq X q) (pairConfig G.T q) hc Θc) k) σ A)
    (fun k' σ => consTQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn'
      (consCc G.S' G.n G.mw G.hmw' G.hC' hmn' k') cset' bset' rM g (Quad.move U' v') ((consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc') k') σ (G.transportNL A))
    fun k hk => consTerm_F12_YR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'
      hXcell hsmw ha₅ h4 hκ hPF hPF' cset bset cset' bset' hbset hcset hsN hsN' rM g hRn hRn' (17 * hS G.S + 4) le_rfl hsD hsD' U v hv hs
      U' v' hv' hs' hΦ hR hrowsY hRY hadmQ hadmQ' hadm𝔔 hab' hMs hMs' hsm hsm' h3s OD OD' hNt T T' hT hT' Q Q' E E'
      β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq' q A hk (h𝔟K k hk) (h𝔟K' k hk) (hKK k hk) (hKan k hk) (hKan' k hk) (hinK k hk)
  rw [hVg, hVJ, hK₂, hK, hK₁]


end WGrid
end GridMaps
end CoreLean

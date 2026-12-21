import CoreLean.GridDetLoc4

/-! # `cor:determinant-locality` in the core's hypotheses

The sizes which `WGrid.determinant_locality` assumes follow from `(20 + 2R_W)LM_w ≤ M = L^m` and `m + n ≤ m_𝕋 + k`
(`det_sizes`): the cubes of the walks, the balls of `X⁺(ω)`, and the cells are less than half of both periods. The
layer `n + 1` of the walk sequence is empty, and a quadruple which agrees with the transport of an admissible one is
admissible (`admissible_push`). So the corollary holds for the quadruple `Φ'` agreeing with `τ_*Φ` on `τ(X)`
(`WGrid.determinant_locality_core`). For a quadruple admissible only on a set `W ⊂ X` which contains `X(ω)` for the walks
with `X⁺(ω)` in the cells of `X`, and whose image contains those of the second setting (the core's `X⁻` of
`lem:space-admissible`), the same holds (`WGrid.determinant_locality_coreW`, of which `determinant_locality_core` is the
case `W = X`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump ParamWalks ParamExp JacReal JacZ

/-- **The sizes**: with `(20 + 2R_W)LL^{m_w} ≤ L^m`, `m + n ≤ M`, `L > 4` and `q ≤ R_W`, the radius of a ball of
`X⁺(ω)` with half a cell, and the cells and the cubes `□̃^{R_W+9}`, are less than half of the period `2L^M`. -/
lemma det_sizes {L RW mw m n M q2 : ℕ} (hL : 4 < L) (hMw : (20 + 2 * RW) * L * L ^ mw ≤ L ^ m) (hmn : m + n ≤ M)
    (hq : q2 ≤ RW) :
    2 * (q2 + 10) * L ^ mw * L ^ n + 2 * L ^ n + L ^ (m + n) + 1 < 2 * L ^ M ∧ L ^ (m + n) < 2 * L ^ M ∧
      2 * (RW + 9 + 1) * L ^ (mw + n) < 2 * L ^ M := by
  have hP : 1 ≤ L ^ n := Nat.one_le_pow _ _ (by omega)
  have hW : 1 ≤ L ^ mw := Nat.one_le_pow _ _ (by omega)
  have hBQ : L ^ (m + n) ≤ L ^ M := Nat.pow_le_pow_right (by omega) hmn
  have h1 : (20 + 2 * RW) * L * (L ^ mw * L ^ n) ≤ L ^ (m + n) := by
    rw [pow_add]
    calc (20 + 2 * RW) * L * (L ^ mw * L ^ n) = ((20 + 2 * RW) * L * L ^ mw) * L ^ n := by ring
      _ ≤ L ^ m * L ^ n := Nat.mul_le_mul_right _ hMw
  have hA : L ^ n ≤ L ^ mw * L ^ n := Nat.le_mul_of_pos_left _ hW
  have hE : (q2 + 10) * (L ^ mw * L ^ n) ≤ (RW + 10) * (L ^ mw * L ^ n) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 10 * ((RW + 10) * (L ^ mw * L ^ n)) ≤ L ^ (m + n) := by
    have h5 : 10 * (RW + 10) ≤ (20 + 2 * RW) * L := by
      calc 10 * (RW + 10) = (20 + 2 * RW) * 5 := by ring
        _ ≤ (20 + 2 * RW) * L := Nat.mul_le_mul_left _ (by omega)
    calc 10 * ((RW + 10) * (L ^ mw * L ^ n)) = (10 * (RW + 10)) * (L ^ mw * L ^ n) := by ring
      _ ≤ ((20 + 2 * RW) * L) * (L ^ mw * L ^ n) := Nat.mul_le_mul_right _ h5
      _ ≤ L ^ (m + n) := h1
  have h3 : 10 * (L ^ mw * L ^ n) ≤ (RW + 10) * (L ^ mw * L ^ n) := Nat.mul_le_mul_right _ (by omega)
  have e1 : 2 * (q2 + 10) * L ^ mw * L ^ n = 2 * ((q2 + 10) * (L ^ mw * L ^ n)) := by ring
  have e3 : 2 * (RW + 9 + 1) * L ^ (mw + n) = 2 * ((RW + 10) * (L ^ mw * L ^ n)) := by rw [pow_add]; ring
  rw [e1, e3]
  clear h1 hMw hW
  generalize (q2 + 10) * (L ^ mw * L ^ n) = E at *
  generalize (RW + 10) * (L ^ mw * L ^ n) = D at *
  generalize L ^ mw * L ^ n = A at *
  generalize L ^ (m + n) = B at *
  generalize L ^ M = Q at *
  generalize L ^ n = P at *
  exact ⟨by omega, by omega, by omega⟩

/-- The real form of the radius of a ball of `X⁺(ω)` with half a cell, in the unit `a₀`. -/
lemma real_size {η : ℝ} (hη : 0 < η) (q2 Lmw Ln B : ℕ) :
    2 * ((((q2 : ℝ) + 10) * ((Lmw : ℝ) * ((Ln : ℝ) * η)) + (Ln : ℝ) * η + (B : ℝ) * η / 2) / η) + 1 =
      ((2 * (q2 + 10) * Lmw * Ln + 2 * Ln + B + 1 : ℕ) : ℝ) := by
  field_simp
  push_cast
  ring

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- The layer `n + 1` of the walk sequence is empty. -/
lemma Ω_succ_empty : G.T.Ω (G.n + 1) = ∅ := by
  show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
  rw [walkSeq_Ω, RetainedUnit.oldSeq_Ω_gt G.S (Nat.lt_succ_self _)]
  rfl

omit [NeZero N] in
lemma Ω_succ_empty' : G.T'.Ω (G.n + 1) = ∅ := by
  show (walkSeq G.S' G.n G.mw G.hmw' G.hC').Ω _ = _
  rw [walkSeq_Ω, RetainedUnit.oldSeq_Ω_gt G.S' (Nat.lt_succ_self _)]
  rfl

/-- **In the region `𝒪` a good cube has the level `n`** (`inD_cubeMap`). -/
lemma good_level_eq (hO : G.InRegion) {c : Cube G.T G.hM G.hR} (hc : G.Good c) : (c.1 : ℕ) = G.n :=
  (inD_cubeMap G.S G.S' G.hn G.hn' G.hk G.hL G.mw G.hmw G.hmw' G.hC G.hC' G.hR4 G.hR4' G.hD G.hD' G.τ hO
    (fun x hx => (G.hOcorr x hx).2 (hO x hx)) c hc.1 fun x hx => hc.2 (enl_mono c (by norm_num) hx)).1

/-- **`cor:determinant-locality`**, in the hypotheses of the core, at a quadruple `Φ` admissible on a set `W ⊂ X`
which contains `X(ω)` for every walk with `X⁺(ω)` in the cells of `X`, and whose image contains `X(ω')` for every walk
of the second setting with `X⁺(ω')` in the cells of `τ(X)` (such as the core's `X⁻` of `lem:space-admissible` and its
image): two settings as in `def:grid-maps` (the grid map with
the vector a multiple of the side `Ma_n` of the cells of `π_{n+1}`) and in `lem:determinant-polymers`, a polymer `X` of
`π_{n+1}` whose fine sites form the set of the grid map, families of local domains which correspond, sets of bonds of the
layer `n` which the grid map carries onto each other at the bonds with both ends in `X`, and the families with the
conclusion of `lem:walk-locality`. Then for every `Φ'` which agrees with `τ_*Φ` on `τ(X)`, `E'^d(τX)` at `Φ'` equals
`E^d(X)` at `Φ`. -/
theorem determinant_locality_coreW {Gg : GaugeGroup N} (hG : Gg.LieInput) (hO : G.InRegion) {RW m : ℕ}
    (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (hC : DomCorr 𝔔 𝔔') {C C' δ δ' : ℝ}
    {I I' : Type} {ω : I → RWalk G.hD RW} {bn : I → ℝ}
    {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)} {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (Sset : Finset (LBond G.T)) (Sset' : Finset (LBond G.T')) (hSn : ∀ b ∈ Sset, b.1.1 = G.n)
    (hSn' : ∀ b ∈ Sset', b.1.1 = G.n)
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), WGrid.bondEnd G.T c ∈ G.X →
      (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {W : Set (Site (SequenceAverages.N0 G.T))} (hWX : W ⊆ G.X)
    (hW : ∀ ω₁ : RWalk G.hD RW, Xplus G.n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c → ω₁.X ⊆ W)
    (hW' : ∀ ω₁ : RWalk G.hD' RW, Xplus G.n ω₁ ⊆ ⋃ c' ∈ X.image G.cellMap, cell (piSide (S := G.T') m G.n) c' →
      ω₁.X ⊆ G.τ.map '' W)
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 W Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    Ed hG hmn' ω' K' Sset' (X.image G.cellMap) Φ' = Ed hG hmn ω K Sset X Φ := by
  have hN0 : SequenceAverages.N0 G.T = 2 * G.S.L ^ (G.T.mT + G.T.k) := SequenceAverages.N0_eq G.T
  have hN0' : SequenceAverages.N0 G.T' = 2 * G.S.L ^ (G.T'.mT + G.T'.k) := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]
  have hs := fun q2 (hq : q2 ≤ RW) => det_sizes (q2 := q2) h4L hMw hmn hq
  have hs' := fun q2 (hq : q2 ≤ RW) => det_sizes (q2 := q2) h4L hMw hmn' hq
  have hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T := by rw [hN0]; exact (hs 0 (Nat.zero_le _)).2.1
  have hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T' := by rw [hN0']; exact (hs' 0 (Nat.zero_le _)).2.1
  have hη : 0 < eta G.T.L G.T.k := eta_pos (k := G.T.k) G.T.Lpos
  have hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 +
      sp G.T.L G.T.k G.n + piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ) := by
    intro ι hX q hq
    have hlev : (q.1.1 : ℕ) = G.n := G.good_level_eq hO (G.good_of_mem hX hq)
    have hr : q.2 ≤ RW := ((ω ι).mem q hq).2
    have e : 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n + piSide (S := G.T) m G.n / 2) /
        eta G.T.L G.T.k) + 1 =
        ((2 * (q.2 + 10) * G.S.L ^ G.mw * G.S.L ^ G.n + 2 * G.S.L ^ G.n + G.S.L ^ (m + G.n) + 1 : ℕ) : ℝ) := by
      have e1 : sM G.T q.1.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * (((G.S.L ^ G.n : ℕ) : ℝ) * eta G.T.L G.T.k) := by
        show ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.T.L G.T.k q.1.1 = _
        rw [sp_eq_a0, hlev]
        rfl
      have e2 : sp G.T.L G.T.k G.n = ((G.S.L ^ G.n : ℕ) : ℝ) * eta G.T.L G.T.k := sp_eq_a0 G.n
      have e3 : piSide (S := G.T) m G.n = ((G.S.L ^ (m + G.n) : ℕ) : ℝ) * eta G.T.L G.T.k :=
        WalkFamilies.piSide_eq (S := G.T) m G.n
      rw [e1, e2, e3]
      exact real_size hη _ _ _ _
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [hN0]
      exact_mod_cast (hs q.2 hr).1
    · rw [hN0']
      exact_mod_cast (hs' q.2 hr).1
  have hsa : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T := by
    rw [hN0]; exact (hs 0 (Nat.zero_le _)).2.2.le
  have hsa' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := by
    rw [hN0']; exact (hs' 0 (Nat.zero_le _)).2.2
  have hE' : Φ'.EqOn (G.τ.transportQuad W Φ) (G.τ.map '' W) :=
    Quad.EqOn.trans' (hE.mono (Set.image_mono hWX)) (G.τ.transportQuad_eqOn hWX hWX Φ)
  have hΦ' := G.admissible_push hC hWX hsa hsa' hΦ hE'
  exact G.determinant_localityW hG hO hmn hmn' hv h4L hMw G.Ω_succ_empty hsep hRM h4L' hMw' G.Ω_succ_empty' hsep' hRM'
    hK hK' hδ hδ' hloc X hXL hXX hN hN' hsm Sset Sset' hSn hSn' hS hW hW' hΦ hΦ' hE


/-- **`cor:determinant-locality`**, in the hypotheses of the core: two settings as in `def:grid-maps` (the grid map with
the vector a multiple of the side `Ma_n` of the cells of `π_{n+1}`) and in `lem:determinant-polymers`, a polymer `X` of
`π_{n+1}` whose fine sites form the set of the grid map, families of local domains which correspond, sets of bonds of the
layer `n` which the grid map carries onto each other at the bonds with both ends in `X`, and the families with the
conclusion of `lem:walk-locality`. Then at every quadruple `Φ` admissible on `X⁻ = X` and every `Φ'` which agrees with
`τ_*Φ` on `τ(X)`, `E'^d(τX)` at `Φ'` equals `E^d(X)` at `Φ`. -/
theorem determinant_locality_core {Gg : GaugeGroup N} (hG : Gg.LieInput) (hO : G.InRegion) {RW m : ℕ}
    (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (hC : DomCorr 𝔔 𝔔') {C C' δ δ' : ℝ}
    {I I' : Type} {ω : I → RWalk G.hD RW} {bn : I → ℝ}
    {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)} {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (Sset : Finset (LBond G.T)) (Sset' : Finset (LBond G.T')) (hSn : ∀ b ∈ Sset, b.1.1 = G.n)
    (hSn' : ∀ b ∈ Sset', b.1.1 = G.n)
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), WGrid.bondEnd G.T c ∈ G.X →
      (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 G.X Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad G.X Φ) (G.τ.map '' G.X)) :
    Ed hG hmn' ω' K' Sset' (X.image G.cellMap) Φ' = Ed hG hmn ω K Sset X Φ := by
  have hN0 : SequenceAverages.N0 G.T = 2 * G.S.L ^ (G.T.mT + G.T.k) := SequenceAverages.N0_eq G.T
  have hN0' : SequenceAverages.N0 G.T' = 2 * G.S.L ^ (G.T'.mT + G.T'.k) := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]
  have hs := det_sizes (q2 := 0) h4L hMw hmn (Nat.zero_le _)
  have hs' := det_sizes (q2 := 0) h4L hMw hmn' (Nat.zero_le _)
  have hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T := by rw [hN0]; exact hs.2.1
  have hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T' := by rw [hN0']; exact hs'.2.1
  have hIm := G.image_cells X hXL hXX hN hN'
  refine G.determinant_locality_coreW hG hO hmn hmn' hv h4L hMw hsep hRM h4L' hMw' hsep' hRM' hC hK hK' hδ hδ' hloc X
    hXL hXX Sset Sset' hSn hSn' hS subset_rfl (fun ω₁ h => ?_) (fun ω₁ h => ?_) hΦ hE
  · have h1 := X_sub_Yminus (S := G.T) h
    rwa [Yminus_eq, ← hXX] at h1
  · have h1 := X_sub_Yminus (S := G.T') h
    rwa [Yminus_eq, G.iUnion_image, ← hIm] at h1
end WGrid

end GridMaps
end CoreLean

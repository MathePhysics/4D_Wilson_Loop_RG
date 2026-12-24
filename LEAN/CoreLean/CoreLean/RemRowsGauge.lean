module

public import CoreLean.RemVQuadDef
public import CoreLean.RemChartWGauge
public import CoreLean.BlockFormBumpSameScale

@[expose] public section

/-! # The covariance of the data at a quadruple

`lem:remainder-local`(ii), invariance: for a complex gauge transformation `u` of `T^{(0)}`,
* `V^{(n)} = Mⁿ(𝐔)` is covariant, `Mⁿ(𝐔^u) = Mⁿ(𝐔)^{u_n}` with the restriction `u_n = u ∘ ups_n` of `u` to the
  points of `T^{(n)}` (`Vq_gauge`, from `SFCov.Mpow_gauge`, for every `u`);
* if `B'` is covariant under `u_n` and has values in `𝔤^c`, and `u` has values in `G^c`, the data
  `𝔟 = P_{𝔤^c}a_n^{-1}B'` on the bonds of the layers is covariant: at a bond `c` of scale `n` the value of `B'` is read
  at the point `crd_n(c₋)` of `T^{(n)}`, whose image `ups_n(crd_n(c₋))` is the first end `c₋` of `c` on `T^{(0)}`
  (`ups_crd_ef`), and the projection onto `𝔤^c` fixes the values, which `Ad_u` keeps in `𝔤^c` (`rowsQ_gauge`).
* `Vq_gauge`, `constraintRows_gauge`, `ups_crd_row`, `rowsQ_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`V^{(n)} = Mⁿ(𝐔)` is covariant**: `Mⁿ(𝐔^u) = Mⁿ(𝐔)^{u ∘ ups_n}`. -/
theorem Vq_gauge (h m k : ℕ) (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN) {n : ℕ} (hn : n ≤ k) :
    Vq h m k (U.gauge u) n = (Vq h m k U n).gauge (u ∘ SFCov.ups h m k n) :=
  SFCov.Mpow_gauge h m k U u n hn

open Classical in
/-- **The rows of `a_n^{-1}B` projected onto `𝔤^c` are covariant**, pointwise: if `B₂ = Ad_{w}B₁` at the bond of a row
and `B₁` has a value in `𝔤^c` there, `w ∈ G^c`, the rows of `B₂` and `B₁` at it differ by `Ad_w`. -/
theorem constraintRows_gauge (S : SeqDom) (n : ℕ) (hG : G.LieInput) (B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n))
    (c : retainedLayerBonds (oldSeq S n) (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))) (w : GLN)
    (hw : w ∈ G.complexified)
    (hB : B₂ c.val.val.2.2 (crd S n c.val.val.2.1) = Ad w (B₁ c.val.val.2.2 (crd S n c.val.val.2.1)))
    (hm : B₁ c.val.val.2.2 (crd S n c.val.val.2.1) ∈ G.lieC) :
    rowsProj hG (constraintRowL S n B₂) c = Ad w (rowsProj hG (constraintRowL S n B₁) c) := by
  rw [rowsProj_apply, rowsProj_apply, constraintRowL_apply, constraintRowL_apply]
  split_ifs
  · have hm1 : (((c.val.ac : ℝ) : ℂ))⁻¹ • B₁ c.val.val.2.2 (crd S n c.val.val.2.1) ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ hm
    have hm2 : (((c.val.ac : ℝ) : ℂ))⁻¹ • Ad w (B₁ c.val.val.2.2 (crd S n c.val.val.2.1)) ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ (GaugeGroup.Ad_mem_lieC hG hw hm)
    rw [hB, RetainedSmallField.lieCProj_coe hG hm2, RetainedSmallField.lieCProj_coe hG hm1, Ad_smul]
  · rw [map_zero]
    simp [Ad]

open Classical in
/-- The rows of a bond of a scale other than `n` vanish. -/
theorem constraintRows_zero (S : SeqDom) (n : ℕ) (hG : G.LieInput) (B : Form1 N (nn (hS S) S.mT S.k n))
    (c : retainedLayerBonds (oldSeq S n) (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))))
    (hc : c.val.scale ≠ n) : rowsProj hG (constraintRowL S n B) c = 0 := by
  rw [rowsProj_apply, constraintRowL_apply, if_neg hc, map_zero]
  rfl

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The point of `T^{(n)}` of a bond of scale `n` is its first end on `T^{(0)}`**: `ups_n(crd_n(c₋)) = c₋`. -/
theorem ups_crd_row (hn : n < S.k) (c : LBond (TT)) (hsc : c.scale = n) :
    SFCov.ups (hS S) S.mT S.k n (crd S n c.1.2.1) = LayerBump.initialFine (TT) c := by
  have e := LayerBump.ups_crd_ef (TT) (j := n) (x := LayerBump.initialFine (TT) c) hn.le
    (by have hl := LayerBump.initialFine_inLat (TT) c; rwa [hsc] at hl)
  rw [LayerBump.ef_initialFine] at e
  exact e

/-- **The data at a quadruple are covariant**: if, at the bond of a row of scale `n`, `B'` at `(Φ^u, A')` is
`Ad_{u(c₋)}` of `B'` at `(Φ, A)`, which has its value in `𝔤^c`, and `u(c₋) ∈ G^c`, then
`𝔟(Φ^u; A')(c) = Ad_{u(c₋)}𝔟(Φ; A)(c)`; rows of other scales vanish. -/
theorem rowsQ_gauge (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ) (Φ : Quad (TT) N)
    (u : Site (SequenceAverages.N0 (TT)) → GLN) (A A' : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (TT))
    (hu : u (LayerBump.initialFine (TT) c) ∈ G.complexified)
    (hB : c.scale = n → BprimeW cset bset rM (Vq (hS S) S.mT S.k (Φ.gauge u).U n) ((g : ℂ) • A') c.1.2.2
      (crd S n c.1.2.1) = Ad (u (LayerBump.initialFine (TT) c))
        (BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A) c.1.2.2 (crd S n c.1.2.1)))
    (hmem : c.scale = n →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A) c.1.2.2 (crd S n c.1.2.1) ∈ G.lieC) :
    rowsQ S n mw hmw' hC hG cset bset rM g (Φ.gauge u) A' c =
      Ad (u (LayerBump.initialFine (TT) c)) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A c) := by
  simp only [rowsQ, rowsAll]
  by_cases hsc : c.scale = n
  · exact constraintRows_gauge S n hG _ _ ⟨c, Set.mem_univ _, Set.mem_univ _⟩ _ hu (hB hsc) (hmem hsc)
  · have h1 := constraintRows_zero S n hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Φ.gauge u).U n) ((g : ℂ) • A'))
      ⟨c, Set.mem_univ _, Set.mem_univ _⟩ hsc
    have h2 := constraintRows_zero S n hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A))
      ⟨c, Set.mem_univ _, Set.mem_univ _⟩ hsc
    refine h1.trans ?_
    refine (Eq.trans ?_ (congrArg (Ad (u (LayerBump.initialFine (TT) c))) h2.symm))
    simp [Ad]

end Quad

end RetainedUnit
end CoreLean

import CoreLean.RemRowsDecay
import CoreLean.RemVQuadDef
import CoreLean.RetainedUnitLinearisingStep
import CoreLean.LayerBonds

/-! # The data of the remainder live on the rows of `𝖻(𝒪)`

The proof of `lem:remainder-local`, "The parameters": the data `𝔟 = PΛB'` are carried by the constraint bonds in
layer `n`, the bonds of `𝖻(𝒪)`. `B' = CB̃ − hD̃(CB̃)` vanishes off `b' ∪ {b₀(c) | c ∈ c'}` (`BprimeW_support`), and these
bonds lie in `𝖻(𝒪)` (`central_mem_bO`); a row of scale `n` of such a bond has its initial centre at scale `n`, since the
first end of a bond of `𝖻(𝒪)` lies in `Ω_n` (`layer_bonds_i_two`) and no site of the old sequence lies above the scale
`n` (`sc_center_of_bO`). So the data `rowsQ` on the rows of `Z(σ)` are carried by rows of scale `n` whose initial
centres have scale `n` (`rowsQ_support`), the hypothesis of `rows_decay_le`.
* `BprimeW_support`, `dist_ends_le_n`, `sc_center_of_bO`, `rowsQ_support`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages LatticePaths AxialReference
  RelativeAverage WalkLocal BlockFormDirichlet.LayerBump WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`B'` vanishes off the bonds of the frame.** -/
lemma BprimeW_support {h m k j : ℕ} (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) (ν : Fin 4) (z : FineL h m k j)
    (hb : (ν, z) ∉ bset) (hc : ∀ c ∈ cset, cb h m k j c ≠ (ν, z)) : BprimeW cset bset rM W B ν z = 0 := by
  have hh : ∀ D : Fin 4 × CoarseL h m k j → Mat, hmapW cset W D ν z = 0 := by
    intro D
    simp only [hmapW]
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun c hcc => ?_
    have hne := hc c hcc
    simp only [deltaB, ContinuousLinearMap.coe_comp', Function.comp_apply]
    by_cases h1 : (cb h m k j c).1 = ν
    · have h2 : (cb h m k j c).2 ≠ z := fun h2 => hne (Prod.ext h1 h2)
      subst h1
      simp [Pi.single_apply, Ne.symm h2]
    · simp [Pi.single_apply, Ne.symm h1]
  have hr : restrictStarW cset bset B ν z = 0 := by
    simp only [restrictStarW, bStarW, Set.mem_setOf_eq]
    rw [if_neg (fun h' => hb h'.1)]
  simp only [BprimeW, CmapW, Pi.sub_apply, hr, hh, sub_zero]

/-- **The ends of a bond of `T^{(n)}` are within `a_n`.** -/
lemma dist_ends_le_n (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4) :
    dist (levelPoint S n y) (levelPoint S n (y + unit _ μ)) ≤ sp S.L S.k n := by
  rw [RetainedInteriorStraddling.levelPoint_step S hn]
  have hEq : levelPoint S n y + SequenceIndex.step S n μ = S.bend n (levelPoint S n y) μ := by
    unfold SequenceIndex.step SeqDom.bend
    congr 1
    funext ν
    simp [Pi.single_apply]
  rw [hEq]
  exact S.dist_bend n (levelPoint S n y) μ

/-- **The initial centre of a row of a bond of `𝖻(𝒪)` has scale `n`.** -/
lemma sc_center_of_bO (S : SeqDom) {n mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRMT : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^
      (walkSeq S n mw hmw hC).mM) (hn : n < S.k) (c : LBond (walkSeq S n mw hmw hC)) (hc : FromBO S n c) :
    (walkSeq S n mw hmw hC).toDomSeq.sc (layerInitialCenter c).1 = n := by
  have hsc : LBond.scale (S := walkSeq S n mw hmw hC) c = n := scale_of_fromBO S n c hc
  have hstart := RetainedVariational.retained_background_start (walkSeq S n mw hmw hC) hRMT c
  have hcen : (layerInitialCenter c).1 = initialFine (walkSeq S n mw hmw hC) c := layerInitialCenter_val (walkSeq S n mw hmw hC) hRMT c
  rw [hcen]
  have hup : (walkSeq S n mw hmw hC).toDomSeq.sc (initialFine (walkSeq S n mw hmw hC) c) ≤ n := by
    rcases hstart.2 with h1 | h1 <;> omega
  -- the first end lies in `Ω_n`
  obtain ⟨b, hb, hbe⟩ := hc
  have he : (walkSeq S n mw hmw hC).ef (initialFine (walkSeq S n mw hmw hC) c) = levelPoint S n b.2 := by
    rw [ef_initialFine]
    exact (congrArg (fun t : ℕ × Tor (ellT S.L S.mT) × Fin 4 => t.2.1) hbe).symm
  have hΩ : levelPoint S n b.2 ∈ S.Ω n := by
    rcases hb with hb | hb
    · exact S.Ω_succ n hb
    · have hd : dist (levelPoint S n b.2) (levelPoint S n (b.2 + unit _ b.1)) ≤ 3 / 2 * sp S.L S.k (n + 1) := by
        refine (dist_ends_le_n S hn.le b.2 b.1).trans ?_
        have hsp : sp S.L S.k (n + 1) = (S.L : ℝ) * sp S.L S.k n := by
          simp only [sp]; ring
        have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
        have := Lattices.sp_pos (k := S.k) S.Lpos n
        rw [hsp]; nlinarith
      have := S.layer_bonds_i_two hRM (Nat.succ_le_of_lt hn) hb hd
      simpa using this
  have hmem : initialFine (walkSeq S n mw hmw hC) c ∈ (walkSeq S n mw hmw hC).toDomSeq.Ω n := by
    rw [mem_toDomSeq_Ω, he]
    show levelPoint S n b.2 ∈ (if n ≤ n then S.Ω n else ∅)
    rw [if_pos le_rfl]
    exact hΩ
  have hlow := ((walkSeq S n mw hmw hC).toDomSeq.mem_iff (initialFine (walkSeq S n mw hmw hC) c) n).1 hmem
  omega


/-- **The data on the rows are carried by rows of scale `n` with initial centres at scale `n`.** -/
theorem rowsQ_support [NeZero N] {G : GaugeGroup N} (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hn : n < S.k) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRMT : (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R * (walkSeq S n mw hmw' hC).L ^
      (walkSeq S n mw hmw' hC).mM) (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (rM g : ℝ)
    (Φ : Quad (walkSeq S n mw hmw' hC) N) (A : Form1 N (nn (hS S) S.mT S.k n))
    {Z : Set (Tor (ellT S.L S.mT))} (c : retainedTripleSetRows (S := walkSeq S n mw hmw' hC) Z)
    (h : rowsOf (S := walkSeq S n mw hmw' hC) Z (rowsQ S n mw hmw' hC hG cset bset rM g Φ A) c ≠ 0) :
    LBond.scale (S := walkSeq S n mw hmw' hC) c.val = n ∧
      (walkSeq S n mw hmw' hC).toDomSeq.sc (layerInitialCenter c.val).1 = n := by
  set B' := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A) with hB'
  have h1 : constraintRowL S n B' ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩ ≠ 0 := fun h0 => h (by
    show ((RetainedSmallField.lieCProj hG (constraintRowL S n B' ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩) :
      G.lieCSubmodule hG) : Mat) = 0
    rw [h0, map_zero]
    rfl)
  rw [constraintRowL_apply] at h1
  by_cases hsc : LBond.scale (S := oldSeq S n) c.val = n
  swap
  · exact absurd (if_neg hsc) h1
  rw [if_pos hsc] at h1
  have hB : B' c.val.val.2.2 (crd S n c.val.val.2.1) ≠ 0 := fun h0 => h1 (by rw [h0, smul_zero])
  -- the bond of the row is a bond of `𝖻(𝒪)`
  have hbond : (c.val.val.2.2, crd S n c.val.val.2.1) ∈ bO S n := by
    by_contra hnot
    refine hB (BprimeW_support cset bset rM _ _ _ _ (fun hb => hnot (hbO _ hb)) fun c' hc' he => hnot ?_)
    rw [← he]
    exact central_mem_bO S hn c' (hcO c' hc')
  have hT : c.val.val.2.1 ∈ S.TL n := by
    have h2 := c.val.prop.2.1
    have e : c.val.val.1 = n := hsc
    rw [e] at h2
    exact h2
  have hfrom : FromBO S n c.val := by
    refine ⟨_, hbond, ?_⟩
    show ((n, levelPoint S n (crd S n c.val.val.2.1), c.val.val.2.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.val.val
    rw [levelPoint_crd S hn.le hT]
    exact Prod.ext hsc.symm rfl
  exact ⟨hsc, sc_center_of_bO S hmw' hC hRM hRMT hn c.val hfrom⟩

end RetainedUnit
end CoreLean

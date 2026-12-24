module

public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.LayerDistance

@[expose] public section

/-!
# The field with parameters away from the region of the step

The data `𝔟(q; A)` of the step are carried by the bonds of `𝖻(𝒪)`, `𝒪 = Ω_{n+1}` (Core, `BALABAN_CORE.tex`,
`lem:step-field`). Hence the form `𝓗°(s)` of `rangedField` vanishes at the sites of the cubes which are not joined to
a cube with a first end of such a bond (`prop:parameter-field`(iv)), and it is exponentially small far from `Ω_{n+1}`
(`eq:step-field-distance`).

* `rowsQ_fromBO`: a row on which the data do not vanish comes from a bond of `𝖻(𝒪)`.
* `activeCubes`: the cubes of `π_n` which contain a first end of a bond of `𝖻(𝒪)`.
* `rangedField_eq_zero_of_inactive`: the form vanishes at the cubes which are not linked to an active one.
* `rangedField_pairBounds_far`: the bounds of the form with the factor `e^{-δ₅D₀/2}`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx} {p : (scaleGrid S n).Idx → ℂ} {Bb : ℝ}


section Rows

omit [NeZero N]

/-- **A row on which the data of the step do not vanish comes from a bond of `𝖻(𝒪)`.** -/
theorem rowsQ_fromBO (hn : n < S.k) (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (TT))
    (h : rowsQ S n mw hmw' hC hG cset bset rM g Φ A c ≠ 0) : FromBO S n c := by
  set B' := BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A) with hB'
  have h1 : constraintRowL S n B' ⟨c, Set.mem_univ _, Set.mem_univ _⟩ ≠ 0 := fun h0 => h (by
    show ((RetainedSmallField.lieCProj hG (constraintRowL S n B' ⟨c, Set.mem_univ _, Set.mem_univ _⟩) :
      G.lieCSubmodule hG) : Mat) = 0
    rw [h0, map_zero]
    rfl)
  rw [constraintRowL_apply] at h1
  by_cases hsc : LBond.scale (S := oldSeq S n) c = n
  swap
  · exact absurd (ite_eq_right hsc) h1
  rw [ite_eq_left hsc] at h1
  have hB : B' c.val.2.2 (crd S n c.val.2.1) ≠ 0 := fun h0 => h1 (by rw [h0, smul_zero])
  have hbond : (c.val.2.2, crd S n c.val.2.1) ∈ bO S n := by
    by_contra hnot
    refine hB (BprimeW_support cset bset rM _ _ _ _ (fun hb => hnot (hbO _ hb)) fun c' hc' he => hnot ?_)
    rw [← he]
    exact central_mem_bO S hn c' (hcO c' hc')
  have hT : c.val.2.1 ∈ S.TL n := by
    have h2 := c.prop.2.1
    have e : c.val.1 = n := hsc
    rw [e] at h2
    exact h2
  refine ⟨_, hbond, ?_⟩
  show ((n, levelPoint S n (crd S n c.val.2.1), c.val.2.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.val
  rw [levelPoint_crd S hn.le hT]
  exact Prod.ext hsc.symm rfl

/-- The first end of a row which comes from `𝖻(𝒪)` is a point of `T^{(n)}`, and it lies in `Ω_{n+1}` or its neighbour does. -/
theorem fromBO_center (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM) {c : LBond (TT)} (hc : FromBO S n c) :
    ∃ b ∈ bO S n, S.ef (layerInitialCenter c).1 = levelPoint S n b.2 := by
  obtain ⟨b, hb, hbe⟩ := hc
  refine ⟨b, hb, ?_⟩
  have hcen : (layerInitialCenter c).1 = LayerBump.initialFine (TT) c := layerInitialCenter_val (TT) hRMT c
  rw [hcen]
  exact (LayerBump.ef_initialFine (TT) c).trans (congrArg (fun t : ℕ × Tor (ellT S.L S.mT) × Fin 4 => t.2.1) hbe).symm

end Rows

/-- **The active cubes**: the cubes of `π_n` which contain a first end of a bond of `𝖻(𝒪)`. -/
def activeCubes (S : SeqDom) (n : ℕ) : Finset (scaleGrid S n).Idx :=
  Finset.univ.filter fun r => ∃ b ∈ bO S n, levelPoint S n b.2 ∈ gset S n {r}

/-- **The form vanishes at the sites of the cubes which are not linked in `X ∪ Z` to an active cube.** -/
theorem rangedField_eq_zero_of_inactive (h : FieldData O U' v g A X Z) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (hp : ∀ c, ‖p c‖ < Real.exp κp) {R : Finset (scaleGrid S n).Idx} (hRX : R ⊆ X ∪ Z)
    (hR : ∀ r ∈ R, ∀ c ∈ activeCubes S n, ¬ Cubes.Linked (X ∪ Z) r c)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ gset S n R) (μ : Fin 4) :
    rangedField O (Quad.move U' v) g A X Z p μ x = 0 := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have hU : ((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪ ((gT Z) : Set (Tor (ellT (TT).L (TT).mT))) = gT (X ∪ Z) := by
    rw [← Finset.coe_union]
    exact congrArg _ (gcells_union X Z).symm
  have hR' : ((gT R) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      ((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪ ((gT Z) : Set (Tor (ellT (TT).L (TT).mT))) := by
    rw [hU]; exact Finset.coe_subset.2 (gcells_mono hRX)
  set CC := Y0Set (S := TT) S.mM n (gT R)
    (((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪ ((gT Z) : Set (Tor (ellT (TT).L (TT).mT)))) with hCC
  have hxY : S.ef x ∈ CC := by
    rw [gset_eq_gcells] at hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, ⟨c, Finset.mem_coe.2 hc, Relation.ReflTransGen.refl⟩, hxc⟩
  obtain ⟨-, -, -, hiv, -⟩ := O.pf (centreYc S n mw hmw' hC (gT X)) (gT Z) h.gcells_subset U'
    (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm fun c => hp _
  have h1 := hiv CC U' (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm (fun c => hp _)
    (splitBy_reach_from hmn (gcells_subset_lat hj.le X) (gcells_subset_lat hj.le Z) hR')
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ (fun _ _ _ => rfl)
    (rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A)) (rowsOf _ 0)
    (fun c => rowsQ_mem (g := g) (A := A) (Quad.move U' v) c.val) (fun c => zero_mem_lieC hG c.val)
    (h.small' subset_rfl) (h.small_zero _) (by
      funext c
      unfold rowP
      split_ifs with hcC
      · show rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A c.val = 0
        by_contra hne
        obtain ⟨b, hb, hbe⟩ := rowsQ_fromBO hj hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc)
          (fun b hb => (O.σ_b b).1 hb) rM g (Quad.move U' v) A c.val hne
        have hpt : levelPoint S n b.2 ∈ CC := by
          rw [show levelPoint S n b.2 = c.val.1.2.1 from
            congrArg (fun t : ℕ × Tor (ellT S.L S.mT) × Fin 4 => t.2.1) hbe]
          exact hcC
        obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hpt
        have hdX : d ∈ ((gT X) : Set (Tor (ellT (TT).L (TT).mT))) ∪ ((gT Z) : Set (Tor (ellT (TT).L (TT).mT))) := by
          obtain ⟨c₀, hc₀, hpath⟩ := hd
          rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨b, -, hb⟩
          · rw [h]; exact hR' hc₀
          · exact hb.2.1.elim (fun h => hR' h) id
        rw [hU] at hdX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hdX)
        obtain ⟨r, hr, hl⟩ := linked_of_mem_reachCells hj.le (X := X ∪ Z) rfl
          ((Set.union_eq_self_of_subset_left hR').trans hU) hd
        refine hR r hr k (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, ?_⟩) hl
        rw [gset_eq_gcells]
        exact Set.mem_iUnion₂.2 ⟨gctr S n k, Finset.mem_image_of_mem _ (Finset.mem_singleton_self k), hxd⟩
      · rfl)
  have h2 := congrFun (congrFun h1 μ) x
  have h3 := (ite_eq_left hxY).symm.trans (h2.trans (ite_eq_left hxY))
  exact sub_eq_zero.2 h3.symm

/-- **`eq:step-field-distance` for the form `𝓗°(s)`**: if the points within the distance `(d₀ + L^n)a₀` of `Ω_{n+1}` lie in
`Ω_n` and the sites of `W` have a distance of at least `(d₀ + 2L^n)a₀` from `Ω_{n+1}`, the numbers of the form carry the
further factor `e^{-δ₅d₀/(2L^n)}`. -/
theorem rangedField_pairBounds_far {X₀ Z₀ : Finset (scaleGrid S n).Idx} {V : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (h : FieldData O U' v g A X₀ Z₀)
    (hnum : FieldNums O (Quad.move U' v) g A Bb) (hL : 11 ≤ S.L) (hβ1 : F.β ≤ 1)
    (hLω : (S.L : ℝ) ^ 3 * layerOmega S mw F ≤ 1) (hV : V.IsGaugeField)
    {W : Set (Tor (ellT S.L S.mT))} {i : ℕ} (hin : i ≤ n)
    (hsc : ∀ x ∈ RetainedSmallField.fineSet S W, oldScale S n mw hmw' hC x ≤ i) (hα0 : 0 ≤ α)
    (hα : 6 * (S.L : ℝ) ^ 3 * α ≤ 1)
    (hp' : PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
      (RetainedSmallField.fineSet S W)) (hp : ∀ c, ‖p c‖ < Real.exp κp) {d₀ : ℕ} (hd₀ : 0 < d₀)
    (hball : ∀ w, ∀ z ∈ S.Ω (n + 1), dist w z < ((d₀ + S.L ^ n : ℕ) : ℝ) * eta S.L S.k → w ∈ S.Ω n)
    (hfar : ∀ x ∈ RetainedSmallField.fineSet S W, ∀ z ∈ S.Ω (n + 1),
      ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z) :
    FieldBounds S W n V F.β (2 * S.L ^ 3 * (FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
      Real.exp (-(1 / 2 * (F.δ / 4 / 2) * ((d₀ : ℝ) / (S.L : ℝ) ^ n))) *
        ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - i - 1))) (rangedField O (Quad.move U' v) g A X₀ Z₀ p) := by
  have hadm := h.adm
  rw [← YSigma_gcells X₀ Z₀] at hadm
  have hη₀ : 0 ≤ FieldNums.η₀ hmw' hC F κp C₁₉ Bb := by
    have h1 := hnum.C₁₉_nonneg
    have h2 := hnum.c1
    have h3 := hnum.Bb_nonneg
    unfold FieldNums.η₀; positivity
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * eta S.L S.k := rfl
  have key : ∀ x ∈ RetainedSmallField.fineSet S W, ∀ c : LBond (TT),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) A c ≠ 0 →
      (d₀ : ℝ) / (S.L : ℝ) ^ n + 27 * ((TT).L ^ (TT).mM : ℕ) * ((n - (TT).toDomSeq.sc x - 1 : ℕ) : ℝ) ≤
        dB (TT) (layerInitialCenter c) (blkPt x) := fun x hx c hc => by
    -- the first end of the bond lies within `a_n` of a point of `Ω_{n+1}`
    obtain ⟨b, hb, hbe⟩ := fromBO_center (hmw' := hmw') (hC := hC) hnum.RMT (rowsQ_fromBO hj hG O.σ.cset O.σ.bset
      (fun c hc => (O.σ_c c).1 hc) (fun b hb => (O.σ_b b).1 hb) rM g (Quad.move U' v) A c hc)
    obtain ⟨z, hz, hzd⟩ : ∃ z ∈ S.Ω (n + 1), dist (S.ef (layerInitialCenter c).1) z ≤ sp S.L S.k n := by
      rw [hbe]
      rcases hb with hb | hb
      · exact ⟨_, hb, by rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le⟩
      · exact ⟨_, hb, dist_levelPoint_succ S hj.le b.2 b.1⟩
    set z₀ := (layerInitialCenter c).1 with hz₀
    have hd1 := hfar x hx z hz
    -- the point of the determining set
    have hbc : (Blocks.dinf x (SmallFieldBlocks.bc (TT).toDomSeq x) : ℝ) ≤ (S.L : ℝ) ^ n := by
      have h1 : (TT).toDomSeq.sc x ≤ n := (hsc x hx).trans hin
      have h2 : Blocks.dinf x (SmallFieldBlocks.bc (TT).toDomSeq x) ≤ S.L ^ (TT).toDomSeq.sc x := by
        exact (WalkFamilies.dinf_bc_lt (S := TT) x).le
      exact_mod_cast h2.trans (Nat.pow_le_pow_right S.Lpos h1)
    have hdd : ∀ y y' : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef y') = Blocks.dinf y y' * eta S.L S.k :=
      fun y y' => by rw [dist_eq_norm]; exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) y y'
    set xb : Site (SequenceAverages.N0 S) := SmallFieldBlocks.bc (TT).toDomSeq x with hxb
    have hzd' : dist (S.ef z₀) z ≤ (S.L : ℝ) ^ n * eta S.L S.k := hzd
    have hyz : d₀ ≤ Blocks.dinf xb z₀ := by
      have h1 : dist (S.ef x) z ≤ dist (S.ef x) (S.ef xb) + dist (S.ef xb) (S.ef z₀) + dist (S.ef z₀) z :=
        dist_triangle4 _ _ _ _
      rw [hdd x xb, hdd xb z₀] at h1
      have h4 : (Blocks.dinf x xb : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ n * eta S.L S.k := mul_le_mul_of_nonneg_right hbc he.le
      have h5 : ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) = d₀ + 2 * (S.L : ℝ) ^ n := by push_cast; ring
      rw [h5] at hd1
      have h6 : (d₀ : ℝ) * eta S.L S.k ≤ Blocks.dinf xb z₀ * eta S.L S.k := by
        linarith only [h1, h4, hd1, hzd']
      exact_mod_cast le_of_mul_le_mul_right h6 he
    have hin' : ∀ w, dist w (S.ef z₀) < d₀ * eta S.L S.k → w ∈ S.Ω n := fun w hw => hball w z hz (by
      have h1 := dist_triangle w (S.ef z₀) z
      push_cast
      linarith only [h1, hw, hzd'])
    have hΩn : (TT).Ω n = S.Ω n := ite_eq_left le_rfl
    have hΩs : (TT).Ω (n + 1) = ∅ := ite_eq_right (Nat.not_succ_le_self n)
    have hz₀n : S.ef z₀ ∈ S.Ω n := hball _ z hz (hzd.trans_lt (by
      rw [hsp]
      refine mul_lt_mul_of_pos_right ?_ he
      push_cast
      have : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
      linarith only [this]))
    have hge := (TT).dF_ge_ball_add_layers hΩs hj.le (y := SmallFieldBlocks.bc (TT).toDomSeq x) (z := z₀) (r := d₀)
      (fun w hw => by rw [hΩn]; exact hin' w hw) (by rw [hΩn]; exact hz₀n) hyz
    rw [show dB (TT) (layerInitialCenter c) (blkPt x) = (TT).dF (SmallFieldBlocks.bc (TT).toDomSeq x) z₀ from (TT).dF_comm _ _]
    refine le_trans (add_le_add le_rfl ?_) hge
    have hscb : (TT).toDomSeq.sc (SmallFieldBlocks.bc (TT).toDomSeq x) = (TT).toDomSeq.sc x := sc_bcB (S := TT) x
    rw [hscb]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := hnum.R27
    exact_mod_cast Nat.mul_le_mul_right _ this
  have hF := (step_field_pairs hG (O.pf _) hnum.C₁₉_nonneg hL hnum.R27 (div_pos hnum.δ_pos (by norm_num)) hnum.r1 hnum.c1
    hnum.β_nonneg hβ1 hLω (gT Z₀) h.gcells_subset U' (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm
    (fun c => hp _) _ (fun c => rowsProj_mem hG _ _) (h.small Z₀ subset_rfl)
    (rowsQ_support S n mw hmw' hC hj hnum.RM hnum.RMT hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc)
      (fun b hb => (O.σ_b b).1 hb) rM g _ A)
    hnum.Bb_nonneg (hnum.data _) hV A' (X := RetainedSmallField.fineSet S W) hin hsc hα0 hα hp'.eq hp'.sup hp'.grad).2
    ((d₀ : ℝ) / (S.L : ℝ) ^ n) (by positivity) fun x hx c hc => key x hx c.val hc
  refine PairFieldBounds.toFieldBounds hj.le (mul_nonneg (mul_nonneg hη₀ (Real.exp_pos _).le) (pow_nonneg
      (mul_nonneg (by positivity) (Real.exp_pos _).le) _)) ⟨hF.form, hF.grad, hF.holder⟩

end CoreLean.WilsonLoop

end

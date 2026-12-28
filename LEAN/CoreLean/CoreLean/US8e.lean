module

public import CoreLean.US8d

@[expose] public section

/-! # `lem:unit-second-entry`, US8e: the bound (W1) of a term of the current

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "the computation of the proof of
`lem:minimiser-walks`(iv), with `𝒯^{(1)}_κ` in the place of `𝒯_κ`, the first ends of the bonds `b₀(c)`, which lie in `□₀`,
in the place of `c₋`, and the factor `a_n³` in the place of `a_ca_{j(y')}`, ... shows that the operators `𝒥_κ` form a
family of walk terms from data to data with the exponent `0`, a constant `Cγ`, and a quarter of the rate of `(𝒯^{(1)}_κ)`".

For a datum `w` which vanishes at the bonds whose first end is not in `□̃₀⁰` (`□₀` the first cube of the walk `ω`) and
satisfies the bound of `data_term_le` near `□₀`, and a configuration at which the unit maps are bounded at the coarse
bonds whose box lies in `□̃₀⁴`: at a bond `c` with `w(b₀(c)) ≠ 0` the box of `c` lies in `□̃₀⁴` (`box_sub_enl4_of0`), the
entry of `𝒥_w` at `b` is at most `16NΛ` (`curOpW_site_le`) with `Λ` from the unit maps (`‖(Lq_c)⁻¹‖ ≤ C_q`,
`‖C̃^{(2)}(B, B')‖ ≤ K‖B‖_c‖B'‖_c`), the data in the box, and the chain `term_chain0` with `D₁ = D₂ = 12L⁴`
(`box_dF_le`). At the bonds `c` with `b ∉ B¹(c)` the term vanishes, `‖δ_bZ‖_c = 0`. So
`[𝒥_wν]_y ≤ 16NC_qKB L^{12}C₁e^{9L⁴}Σ_{y' ∈ □̃₀^{r₀+4}}e^{-δd_ω̂(y, y')/4}[ν]_{y'}` (`jop_blk_le`), the output vanishes off
`□̃₀⁴` (`jop_blk_zero`), and `𝒥_wν` reads `ν` on `□̃₀⁴` only (`jop_congr_data`).
* `boxR`, `lbc_mem_boxR`, `box_of_lbc`, `Ct2bil_sub_right`, `formOfData_normC_le`, `jop_congr_data`, `jop_blk_zero`,
  `jop_blk_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Bd" => Fin 4 × Site (nn (hS S) S.mT S.k n)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (S n) in
/-- **The region of the box `Δ'_c`** of a coarse bond: the union of the blocks of the sites of the box. -/
abbrev boxR (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) : Set (Site (SequenceAverages.N0 S)) :=
  ⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S), blockN S n z

omit [NeZero N] in
lemma lbc_mem_boxR (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : Cc) :
    LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ boxR S n c.1 := by
  have hz : (cb (hS S) S.mT S.k n c.1).2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) :=
    inBc_deltaP (bondBc_bZero (by have := hlev n; omega) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1).1
  exact Set.mem_biUnion hz (cm_lbOf_mem hn (central_mem_bO S hn c.1 c.2))

omit [NeZero N] in
/-- The bonds of `B¹(c)` lie in the region of the box. -/
lemma bond_mem_boxR (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} {b : Bd}
    (hb : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 b.1 b.2) (hbO : b ∈ bO S n) :
    LayerBump.initialFine (oldSeq S n) (lbOf hn b hbO) ∈ boxR S n c :=
  Set.mem_biUnion (inBc_deltaP hb.1) (cm_lbOf_mem hn hbO)

section Walk

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

omit [NeZero N] in
/-- **A box whose central bond starts in `□̃⁰` lies in `□̃⁴`.** -/
lemma box_of_lbc (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (hR2 : 2 * S.L ≤ (T).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) (c : Cc)
    (hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) q 0) :
    boxR S n c.1 ⊆ enl (S := T) q 4 := by
  have hsc : n ≤ (T).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) (lbc hn c)) + 1 := by
    have hl : (lbc hn c).scale ≤ (T).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) (lbc hn c)) + 1 :=
      (layer_scale (S := T) hRM (lbc hn c)).2
    have hs := scale_of_fromBO S n (lbc hn c) (fromBO_lbOf hn _)
    omega
  have hz : (cb (hS S) S.mT S.k n c.1).2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) :=
    inBc_deltaP (bondBc_bZero (by have := hlev n; omega) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1).1
  exact box_sub_enl4_of0 T (n := n) hn.le hD hq hR2 hML _ hz (cm_lbOf_mem hn (central_mem_bO S hn c.1 c.2)) hx0 hsc

end Walk

lemma Ct2bil_sub_right {m : ℕ} [NeZero m] (V : Config N m) (B X X' : Form1 N m) (y : Site m) (μ : Fin 4) (h : ℕ) :
    Ct2bil V B (X - X') y μ h = Ct2bil V B X y μ h - Ct2bil V B X' y μ h := by
  have e := Ct2bil_add_right V B (X - X') X' y μ h
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

/-- **`𝒥_w` reads its argument on the region `Y`** of the boxes at which `w(b₀(c)) ≠ 0`, if the bilinear bound of
`C̃^{(2)}` holds there. -/
lemma jop_congr_data (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat)
    (Y : Set (Site (SequenceAverages.N0 (oldSeq S n))))
    (hc : ∀ c : Cc, w (lbc hn c) ≠ 0 → boxR S n c.1 ⊆ Y ∧ ∃ K : ℝ, ∀ B B' : Fm,
      ‖Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    {ν ν' : Dat} (hνν : ∀ c' : LBond (oldSeq S n), LayerBump.initialFine (oldSeq S n) c' ∈ Y → ν c' = ν' c') :
    jop S n V w ν = jop S n V w ν' := by
  have hop : curOpW S n V w (formOfDataL S n (bO S n) ν) = curOpW S n V w (formOfDataL S n (bO S n) ν') := by
    refine pF_ext S n fun B => ?_
    rw [curOpW_spec, curOpW_spec, curW_eq_sum hn, curW_eq_sum hn]
    refine congrArg (fun s => -(2 * s)) (Finset.sum_congr rfl fun c _ => ?_)
    by_cases hw : w (lbc hn c) = 0
    · rw [hw]; simp [ntr]
    obtain ⟨hY, K, hK⟩ := hc c hw
    have hz : normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1
        (formOfDataL S n (bO S n) ν - formOfDataL S n (bO S n) ν') = 0 := by
      refine le_antisymm (normC_le_of_bonds le_rfl fun μ z hbz => ?_) (norm_nonneg _)
      rw [Pi.sub_apply, Pi.sub_apply]
      by_cases hbO : (μ, z) ∈ bO S n
      · have e := formOfDataL_of_mem hn subset_rfl ν (b := (μ, z)) hbO
        have e' := formOfDataL_of_mem hn subset_rfl ν' (b := (μ, z)) hbO
        dsimp only at e e'
        rw [e, e', hνν _ (hY (bond_mem_boxR hn (b := (μ, z)) hbz hbO)), sub_self, norm_zero]
      · rw [formOfDataL_of_not ν (b := (μ, z)) hbO, formOfDataL_of_not ν' (b := (μ, z)) hbO, sub_self, norm_zero]
    have h0 : Ct2bil V B (formOfDataL S n (bO S n) ν - formOfDataL S n (bO S n) ν')
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S) = 0 := by
      have := hK B (formOfDataL S n (bO S n) ν - formOfDataL S n (bO S n) ν')
      rw [hz, mul_zero] at this
      exact norm_le_zero_iff.1 this
    rw [Ct2bil_sub_right, sub_eq_zero] at h0
    rw [h0]
  change liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν)) =
    liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν'))
  rw [hop]


section Walk2

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

omit [NeZero N] in
lemma lbc_sc (hn : n < S.k) (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (c : Cc) :
    n ≤ (T).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) (lbc hn c)) + 1 := by
  have hl : (lbc hn c).scale ≤ (T).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) (lbc hn c)) + 1 :=
    (layer_scale (S := T) hRM (lbc hn c)).2
  have hs := scale_of_fromBO S n (lbc hn c) (fromBO_lbOf hn _)
  omega

/-- **The box norm of the form of the data** is at most the sum of the block norms of the data (blocks of `T`) over the
blocks of the region of the box. -/
lemma formOfData_normC_le (hn : n < S.k) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM)
    (U : Config N (SequenceAverages.N0 T)) (ν : Dat) (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (formOfDataL S n (bO S n) ν) ≤
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c), (dataKind T).blk U ν y' := by
  have h0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c), (dataKind T).blk U ν y' :=
    Finset.sum_nonneg fun y' _ => dataKind_blk_nonneg _ U ν y'
  refine normC_le_of_bonds h0 fun μ z hbz => ?_
  by_cases hbO : (μ, z) ∈ bO S n
  · have e := formOfDataL_of_mem hn subset_rfl ν (b := (μ, z)) hbO
    dsimp only at e
    rw [e]
    set c'' := lbOf hn (μ, z) hbO
    have hv : (layerInitialCenter (S := T) c'').1 = LayerBump.initialFine (oldSeq S n) c'' :=
      layerInitialCenter_val T hRM1 c''
    have hmem : layerInitialCenter (S := T) c'' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c) := by
      rw [Finset.mem_filter, hv]
      exact ⟨Finset.mem_univ _, bond_mem_boxR hn (b := (μ, z)) hbz hbO⟩
    exact (le_dataKind_blk T U ν (c := c'') rfl).trans
      (Finset.single_le_sum (fun y' _ => dataKind_blk_nonneg _ U ν y') hmem)
  · rw [formOfDataL_of_not ν (b := (μ, z)) hbO, norm_zero]
    exact h0

/-- **The bound (W1) of a term of the current.** -/
theorem jop_blk_le (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (hR2 : 2 * S.L ≤ (T).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRL : 16 * (T).L ≤ (T).R) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM)
    {RW : ℕ} (ω : RWalk hD RW) (hq : (toDomainsDirichlet _ hM hR hD).InD ω.first.1)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (U : Config N (SequenceAverages.N0 T)) (ν : Dat)
    {Cq K Bc C1 δ : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hBc : 0 ≤ Bc) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 3 * (Real.log (T).L / (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) ≤ δ / 4)
    (hUc : ∀ c : Cc, LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) ω.first.1 0 →
      ‖qinvV S n V c.1‖ ≤ Cq ∧
      ∀ B B' : Fm, ‖Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    (hvan : ∀ c' : LBond (oldSeq S n), LayerBump.initialFine (oldSeq S n) c' ∉ enl (S := T) ω.first.1 0 → w c' = 0)
    (hwb : ∀ c' : LBond (oldSeq S n),
      LayerBump.initialFine (oldSeq S n) c' ∈ enl (S := T) ω.first.1 (ω.first.2 + 4) →
      ‖w c'‖ ≤ Bc * ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
        Real.exp (-(δ * ω.dist (LayerBump.initialFine (oldSeq S n) c') y3.1)) * vectorBlockSpacing T y3.1 ^ (-3 : ℤ))
    (hC1 : ∀ x ∈ SmallFieldBlocks.detB (T).toDomSeq,
      ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
        Real.exp (-(1 / 4 * δ * (T).dF x y3.1)) ≤ C1)
    (y : Bp T) :
    (dataKind T).blk U (jop S n V w ν) y ≤
      N * (16 * (Cq * K * (Bc * ((T).L : ℝ) ^ 12 * C1 *
        Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)))) *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl ω.first.1 (ω.first.2 + 4)),
        Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * (dataKind T).blk U ν y' := by
  set E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
  set near := Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl ω.first.1 (ω.first.2 + 4))
  set Sall := ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * (dataKind T).blk U ν y'
  have hSall : 0 ≤ Sall := Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg _ U ν y')
  have hC10 : 0 ≤ C1 := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hC1 y.1 y.2)
  set Λ := Cq * K * (Bc * ((T).L : ℝ) ^ 12 * C1 * E0) * Sall
  have hΛ : 0 ≤ Λ := by positivity
  have hsp := sp_pos' (S := S) (n := n)
  refine (dataKind_blk_le T U _ y (fun c'' hcy => ?_) (by positivity : (0 : ℝ) ≤ N * (16 * Λ))).trans
    (le_of_eq (by simp only [Λ, Sall]; ring))
  change ‖liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν)) c''‖ ≤ N * (16 * Λ)
  by_cases hcB : FromBO S n c''
  swap
  · rw [liftFL_of_not hcB, norm_zero]; positivity
  rw [liftFL_of hcB]
  set b := hcB.choose
  have hbO : b ∈ bO S n := hcB.choose_spec.1
  have hcl : lbOf hn b hbO = c'' := lbOf_eq hcB.choose_spec.2
  refine curOpW_site_le hn V w b (formOfDataL S n (bO S n) ν) hΛ fun c Z => ?_
  set X := formOfDataL S n (bO S n) ν
  by_cases hw0 : w (lbc hn c) = 0
  · rw [hw0, norm_zero, mul_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) hΛ
  have hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) ω.first.1 0 := by
    by_contra h; exact hw0 (hvan _ h)
  have hbox := box_of_lbc mw hmw hC hn hlev hD hR2 hRM hML hq c hx0
  obtain ⟨hqb, hKb⟩ := hUc c hx0
  set nδ := normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z)
  set nX := normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 X
  have hδ0 : 0 ≤ nδ := norm_nonneg _
  have hX0 : 0 ≤ nX := norm_nonneg _
  have h1 : ‖qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))‖ ≤
      Cq * (K * nδ * nX) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hqb (hKb _ _) (norm_nonneg _) hCq)
  by_cases hb : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 b.1 b.2
  swap
  · have hz : nδ = 0 := by
      show normC _ _ _ (deltaB b Z) = 0
      rw [normC_deltaB_le, if_neg hb]
    rw [hz] at h1 ⊢
    have : ‖qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))‖ = 0 :=
      le_antisymm (by simpa using h1) (norm_nonneg _)
    rw [this, zero_mul, mul_zero, zero_mul]
  -- the geometry of the box
  have hz₁ : (cb (hS S) S.mT S.k n c.1).2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) :=
    inBc_deltaP (bondBc_bZero (by have := hlev n; omega) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1).1
  have hx1 := cm_lbOf_mem hn (central_mem_bO S hn c.1 c.2)
  have hsc := lbc_sc mw hmw hC hn hRM c
  have hyv : y.1 = LayerBump.initialFine (oldSeq S n) c'' := by
    rw [← hcy]; exact layerInitialCenter_val T hRM1 c''
  have hy : y.1 ∈ boxR S n c.1 := by
    rw [hyv, ← hcl]; exact bond_mem_boxR hn hb hbO
  have hxb := lbc_mem_boxR hn hlev c
  have hd1 : (T).dF y.1 (LayerBump.initialFine (oldSeq S n) (lbc hn c)) ≤ 12 * ((T).L : ℝ) ^ 4 :=
    box_dF_le T hn.le hD hq hR2 hML hRL _ hz₁ hx1 hx0 hsc hy hxb
  have hd2 : ∀ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c.1),
      (T).dF y.1 y'.1 ≤ 12 * ((T).L : ℝ) ^ 4 := fun y' hy' =>
    box_dF_le T hn.le hD hq hR2 hML hRL _ hz₁ hx1 hx0 hsc hy (Finset.mem_filter.1 hy').2
  have hscl : (lbc hn c).scale ≤ (T).toDomSeq.sc (LayerBump.initialFine (oldSeq S n) (lbc hn c)) + 1 :=
    (layer_scale (S := T) hRM (lbc hn c)).2
  have hwc := hwb _ (CoreLean.WalkFamilies.enl_mono (S := T) ω.first.1 (Nat.zero_le _) hx0)
  have hcmB : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ SmallFieldBlocks.detB (T).toDomSeq := by
    have h := (layerInitialCenter (S := T) (lbc hn c)).2
    rw [layerInitialCenter_val T hRM1 (lbc hn c)] at h
    exact h
  have hch := term_chain0 (S := T) ω (lbc hn c) y hδ hδ1 hk hBc (by positivity) (by positivity) _
    (Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c.1)) ((dataKind T).blk U ν)
    (fun y' => dataKind_blk_nonneg _ U ν y') _ hwc (hC1 _ hcmB) hd1 hd2 hscl
  have hac : (lbc hn c).ac = sp S.L S.k n := ac_of_fromBO (fromBO_lbOf hn _)
  have hac' : SequenceIndex.LBond.ac (S := T) (lbc hn c) = sp S.L S.k n := hac
  rw [hac'] at hch
  have hnX := formOfData_normC_le mw hmw hC hn hRM1 U ν c.1
  have hsub : ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c.1),
      Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * (dataKind T).blk U ν y' ≤ Sall := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y' hy' => ?_)
      (fun y' _ _ => mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg _ U ν y'))
    rw [Finset.mem_filter] at hy' ⊢
    exact ⟨hy'.1, CoreLean.WalkFamilies.enl_mono (S := T) ω.first.1 (by omega) (hbox hy'.2)⟩
  have hw0' : 0 ≤ ‖w (lbc hn c)‖ := norm_nonneg _
  calc sp S.L S.k n ^ 3 *
        (‖qinvV S n V c.1 (Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))‖ *
          ‖w (lbc hn c)‖)
      ≤ sp S.L S.k n ^ 3 * (Cq * (K * nδ * nX) * ‖w (lbc hn c)‖) := by gcongr
    _ = Cq * K * nδ * (sp S.L S.k n ^ 3 * ‖w (lbc hn c)‖ * nX) := by ring
    _ ≤ Cq * K * nδ * (sp S.L S.k n ^ 3 * ‖w (lbc hn c)‖ *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c.1), (dataKind T).blk U ν y') := by gcongr
    _ ≤ Cq * K * nδ * (Bc * ((T).L : ℝ) ^ 12 * C1 * E0 *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ boxR S n c.1),
            Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * (dataKind T).blk U ν y') := by gcongr
    _ ≤ Cq * K * nδ * (Bc * ((T).L : ℝ) ^ 12 * C1 * E0 * Sall) := by gcongr
    _ = nδ * Λ := by simp only [Λ]; ring

end Walk2


section Walk3

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **The output of a term of the current vanishes off `□̃₀⁴`.** -/
theorem jop_blk_zero (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (hR2 : 2 * S.L ≤ (T).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM)
    {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (V : Config N (nn (hS S) S.mT S.k n)) (w : Dat) (U : Config N (SequenceAverages.N0 T)) (ν : Dat)
    (hUc : ∀ c : Cc, LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) q 0 →
      ∃ Cq K : ℝ, ‖qinvV S n V c.1‖ ≤ Cq ∧
      ∀ B B' : Fm, ‖Ct2bil V B B' (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    (hvan : ∀ c' : LBond (oldSeq S n), LayerBump.initialFine (oldSeq S n) c' ∉ enl (S := T) q 0 → w c' = 0)
    (y : Bp T) (hy : y.1 ∉ enl (S := T) q 4) :
    (dataKind T).blk U (jop S n V w ν) y = 0 := by
  refine le_antisymm (dataKind_blk_le T U _ y (fun c'' hcy => ?_) le_rfl) (dataKind_blk_nonneg _ U _ y)
  change ‖liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν)) c''‖ ≤ 0
  by_cases hcB : FromBO S n c''
  swap
  · rw [liftFL_of_not hcB, norm_zero]
  rw [liftFL_of hcB]
  set b := hcB.choose
  have hbO : b ∈ bO S n := hcB.choose_spec.1
  have hcl : lbOf hn b hbO = c'' := lbOf_eq hcB.choose_spec.2
  have h := curOpW_site_le hn V w b (formOfDataL S n (bO S n) ν) le_rfl fun c Z => ?_
  · simpa using h
  set X := formOfDataL S n (bO S n) ν
  by_cases hw0 : w (lbc hn c) = 0
  · rw [hw0, norm_zero, mul_zero, mul_zero, mul_zero]
  have hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) q 0 := by
    by_contra h; exact hw0 (hvan _ h)
  have hbox := box_of_lbc mw hmw hC hn hlev hD hR2 hRM hML hq c hx0
  obtain ⟨Cq, K, hqb, hKb⟩ := hUc c hx0
  have hb : ¬ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 b.1 b.2 := by
    intro hb
    apply hy
    have hyv : y.1 = LayerBump.initialFine (oldSeq S n) c'' := by
      rw [← hcy]; exact layerInitialCenter_val T hRM1 c''
    rw [hyv, ← hcl]
    exact hbox (bond_mem_boxR hn hb hbO)
  have hz : normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 (deltaB b Z) = 0 := by
    rw [normC_deltaB_le, if_neg hb]
  have h0 : Ct2bil V (deltaB b Z) X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S) = 0 := by
    have := hKb (deltaB b Z) X
    rw [hz, mul_zero, zero_mul] at this
    exact norm_le_zero_iff.1 this
  rw [h0, map_zero, norm_zero, zero_mul, mul_zero, hz, zero_mul]

end Walk3

end WalkFamilies
end CoreLean

end

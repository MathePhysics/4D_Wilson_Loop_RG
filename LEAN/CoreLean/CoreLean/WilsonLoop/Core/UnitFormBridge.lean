module

public import CoreLean.RetainedGaugeTruncation
public import CoreLean.WilsonLoop.Core.PairDirichletAverages
public import CoreLean.WilsonLoop.Core.RetainedUnitFormTorus
public import CoreLean.WilsonLoop.Core.UnitAverageBondBridge
public import CoreLean.WilsonLoop.Core.UnitAverageCovariance
public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# Our form of the unit lattice and upstream's, term by term

Two formalisations of the form of the unit lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) meet in the step of
the Core:

* ours, `CoreLean.WilsonLoop.unitForm hG d` (`Core/UnitForm.lean`), the symmetric bilinear form on
  the forms of the unit lattice `Site (L * m)` of the block lattice `Site m`, built from the data
  `d : UnitFormData N L m`: `layerEmbed`, `PairConcrete.blockOperator`, `PairConcrete.H1`, `unitH`,
  `unitC2Bilin` and `unitGaugeForm`, at the average `V^{(n)} = M^n(𝐔)` of the pair;
* upstream's, `CoreLean.RetainedUnit.unitBil` (`RetainedUnitCovariance.lean`), the bilinear form
  (not symmetrised) on the forms of upstream's lattice `T^{(n)}` of a sequence `S`, built from
  `embB`, `firstOp`, `WalkLocal.dirichletH1`, `CoordSetting.hmap`, `Ct2bil` and `G2bil`, at the
  reference configuration `σ.Vref` of a coordinate setting `σ`, an independent argument.

This file identifies the two term by term.  The operators of the first two terms are compared
through the hypotheses `hblock`, `hH1` (equality of upstream's concrete operators at our pair
`pairData` and at upstream's `retainedFunctionalData`); at a pair whose averages agree with the
holomorphic ones on the cones of the layers (`PairConcrete.Data.AgreesWithHolomorphic`, true at the
background of a step) both hold, and the statements are repeated in that form.

## Main definitions

* `CoreLean.RetainedUnit.stepLayerSites S n`: the sites of `T^{(n+1)}` in the layer `Γ_{n+1}`, the
  sites of upstream's `G2`, `G2bil`.
* `CoreLean.WilsonLoop.UnitFormData.ofSeqDom S n hn r U J sets`: our data of the form in upstream's
  setting of a step: the old sequence `RetainedUnit.oldSeq S n`, the pair `(U, J)`, `𝖺 = 1`, the
  lattice of upstream's `T^{(n)}` as the unit lattice of `T^{(n+1)}`, and the sites `Γ_{n+1}`.
* `CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting σ hn r U sets`: upstream's coordinate
  setting `σ` is the one of our data: its reference configuration is `M^n(𝐔)` on the blocks which
  the form reads, its coarse bonds are those of `sets`, its central bonds lie in `𝖻(𝒪)`, and its
  loops at its coarse bonds lie strictly inside the ball of radius `r_G`.

## Main statements

* `CoreLean.WilsonLoop.unitTransportLin_eq_Btil`: `B̃(y, x)` is upstream's `Btil`, by definition.
* `CoreLean.WilsonLoop.unitC2Bilin_apply_eq_Ct2bil`: the polar form of `C̃^{(2)}` is upstream's
  `Ct2bil` where the loops of the bond lie strictly inside the ball of radius `r_G`.
* `CoreLean.RetainedGauge.averaged_eq_Vq`: upstream's averages `averaged` of a step are `Vq`.
* `CoreLean.RetainedUnit.embB_eq_layerEmbed`: on the forms supported on `𝖻(𝒪)`, upstream's
  `embB` is our `layerEmbed` (`a_n^{-1} B` on the layer `n`).
* `CoreLean.RetainedUnit.cast_hmap_eq_unitH`, `cast_hmap_Ct2bil_eq_unitH_unitC2Bilin`: upstream's
  `h` is our `unitH`, and `h C̃^{(2)}(B, B')` is ours.
* `CoreLean.RetainedUnit.G2bil_eq_unitGaugeForm`: upstream's `𝐆^{(2)}` is our `unitGaugeForm`.
* `CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.of_r0`: a setting of radius
  `r₀(r_G/(16L))` on `𝖼(𝒪)` has its central bonds in `𝖻(𝒪)` and its loops in the ball.
* `CoreLean.WilsonLoop.unitFormBlock_ofSeqDom`, `unitFormCurrent_ofSeqDom`,
  `unitGaugeForm_ofSeqDom`: the three terms of `eq:unit-form`.
* `CoreLean.WilsonLoop.unitFormSum_ofSeqDom`: our unsymmetrised form is upstream's `unitBil`;
  `unitForm_ofSeqDom` (our form is the symmetrisation of `unitBil`),
  `unitForm_ofSeqDom_self` (`eq:unit-form`: the diagonals agree), and
  `unitForm_ofSeqDom_of_comm` (the forms agree where `unitBil` is symmetric); the same in
  `CoreLean.PairConcrete.Data.AgreesWithHolomorphic` under the agreement of the averages.

## Implementation notes

* **Lattices.**  Upstream's `T^{(n)}` has `nn (hS S) m_𝕋 k n` sites per side, the unit lattice of
  `T^{(n+1)}` with `nn (hS S) m_𝕋 k (n + 1)` sites per side; the two are identified along
  `Lattices.SeqDom.nn_eq_L_mul`, and the forms along `Form1.cast`.  The coarse lattice is
  upstream's `T^{(n+1)}` itself, so that `σ.cset` and `Γ_{n+1}` need no transport.  Upstream's first
  end `up y` of a coarse bond is our `scaleSite L y` (`scaleSite_eq_cast_up`), and upstream's
  half-width `hS S` is `L / 2` (`SequenceAverages.hS_eq_div_two`); so upstream's `B¹(c)` is our
  `blockPair` (`inBc_cm_cast_iff`) and its `B(up y)` our block of `scaleSite L y`
  (`bm_up_cast_iff`).
* **The reference configuration.**  The form reads `V^{(n)}` only on the blocks `B¹(c)`,
  `c ∈ σ.cset` (in `C̃^{(2)}` and `q_c`: `unitC2Bilin_apply_congr_config`, `unitH_congr_config`)
  and on the blocks `B(L y)`, `y ∈ Γ_{n+1}` (in the transports: `unitGaugeForm_congr_config`), so
  the setting is asked to agree with `M^n(𝐔)` there only.  Upstream's step setting has the
  holomorphic averages in the place of the Core's, which agree with them only where the loops lie in
  the ball.
* **The branch of the average.**  Our `unitH`, `unitC2Bilin` are built on the block average with
  the logarithm on the ball of radius `r_G`, upstream's `hmap`, `Ct2bil` on `avgM` with the
  logarithm series everywhere.  They agree where the loops lie strictly inside the ball (the
  field `loops` of `IsUnitFormSetting`).  `B̃(y, x)` is the same object on both sides.
* **The support.**  Our `layerEmbed` reads a form on the whole layer `n`, upstream's `embB` only on
  `𝖻(𝒪)`; the first term is compared on the forms supported on `𝖻(𝒪)`, as the Core's `B` is, and
  the second term through the central bonds, which lie in `𝖻(𝒪)` in a step
  (`IsUnitFormSetting.central_mem`).
* **Symmetrisation.**  Upstream's `unitBil` is the bilinear form obtained by writing each term with
  two arguments, our `unitFormSum`; ours is its symmetrisation.  The diagonals agree always, and the
  bilinear forms where `unitBil` is symmetric (`unitForm_ofSeqDom_of_comm`).  Upstream's
  `unitBil` is symmetric where its first operator is symmetric for the pairing and `C̃` is twice
  differentiable at `0`; that is not proved here.
* **Unfolding `ofSeqDom`.**  The sequence `(ofSeqDom S n …).S` occurs in dependent positions (the
  types of `pairLB`, `blockOperator`, `H1`), where `simp` does not rewrite; the proofs unfold
  `ofSeqDom` with `dsimp` there.

## References

* Core, `def:landau-operators`(iv), `def:unit-average`, `def:coordinate-setting`,
  `def:unit-form`, `eq:unit-form`, `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex SequenceAverages MultiscaleAverages BlockPaths AverageHolo
  ConcretePairing PairConcrete RetainedGauge

/-! ### Upstream's objects under the identification of the lattices -/

namespace RetainedUnit

section Cast

variable {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')

/-- Upstream's `B̃(y, x)` is invariant under the identification of the lattices. -/
theorem Btil_cast (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) (B : Form1 N n) :
    Btil (V.cast e) (y.cast e) h x (Form1.cast e B) = Btil V y h x B := by
  subst e
  rfl

/-- Upstream's polar form of `C̃^{(2)}` is invariant under the identification of the lattices. -/
theorem Ct2bil_cast (V : Config N n) (B B' : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil (V.cast e) (Form1.cast e B) (Form1.cast e B') (y.cast e) μ h = Ct2bil V B B' y μ h := by
  subst e
  rfl

omit [NeZero n] [NeZero n'] in
/-- Upstream's `Q^{pl}` is invariant under the identification of the lattices. -/
theorem _root_.CoreLean.RelativeAverage.Qpl_cast (V : Config N n) (y : Site n) (μ : Fin 4)
    (h : ℕ) (B : Form1 N n) :
    RelativeAverage.Qpl (V.cast e) (y.cast e) μ h (Form1.cast e B) =
      RelativeAverage.Qpl V y μ h B := by
  subst e
  rfl

omit [NeZero n] in
/-- Upstream's `ι = δ_c (L q_c)⁻¹` commutes with the identification of the lattices. -/
theorem iotaC_cast (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (Z : Mat) :
    iotaC (V.cast e) (y.cast e) μ h Z = Form1.cast e (iotaC V y μ h Z) := by
  subst e
  rfl

omit [NeZero n] [NeZero n'] in
/-- The block `B(y)` is invariant under the identification of the lattices. -/
theorem _root_.CoreLean.AxialReference.bm_cast_iff {y w : Site n} {h : ℕ} :
    AxialReference.Bm (y.cast e) h (w.cast e) ↔ AxialReference.Bm y h w := by
  subst e
  rfl

omit [NeZero n] [NeZero n'] in
/-- The two blocks `B¹(c)` of a bond are invariant under the identification of the lattices. -/
theorem inBc_cast_iff {y w : Site n} {h : ℕ} {μ : Fin 4} :
    InBc (y.cast e) h μ (w.cast e) ↔ InBc y h μ w := by
  subst e
  rfl

omit [NeZero n] in
/-- **Agreement on the bonds of a set is transported along the identification of the lattices**:
if `V` and `W` agree on the bonds of `P` and `Q` is contained in the image of `P`, then the
transported configurations agree on the bonds of `Q`. -/
theorem _root_.CoreLean.Config.cast_apply_eq_of_bondsIn {V W : Config N n} {P : Site n → Prop}
    {Q : Site n' → Prop} (hPQ : ∀ w, Q w → P (w.cast e.symm))
    (h : ∀ b ∈ Form1.bondsIn P, V b.1 b.2 = W b.1 b.2) (σ : Fin 4) (w : Site n') (hw : Q w)
    (hw' : Q (w + unit n' σ)) : V.cast e σ w = W.cast e σ w := by
  subst e
  exact h (σ, w) ⟨hPQ w hw, hPQ _ hw'⟩

/-- Upstream's hypothesis of `lem:unit-average-bond` is invariant under the identification of the
lattices. -/
theorem BondHyp.cast {G : GaugeGroup N} {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4}
    {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}
    (H : BondHyp G h rM y μ V u A) :
    BondHyp G h rM (y.cast e) μ (V.cast e) (fun z ↦ u (z.cast e.symm)) (Form1.cast e A) := by
  subst e
  exact H

end Cast

/-! ### The lattices of a step -/

section Step

variable (S : SeqDom) {n : ℕ}

/-! The old sequence has the lattices of the sequence. -/

@[simp] theorem oldSeq_L (n : ℕ) : (oldSeq S n).L = S.L := rfl

@[simp] theorem oldSeq_mT (n : ℕ) : (oldSeq S n).mT = S.mT := rfl

@[simp] theorem oldSeq_k (n : ℕ) : (oldSeq S n).k = S.k := rfl

@[simp] theorem oldSeq_mM (n : ℕ) : (oldSeq S n).mM = S.mM := rfl

@[simp] theorem oldSeq_R (n : ℕ) : (oldSeq S n).R = S.R := rfl

@[simp] theorem hS_oldSeq (n : ℕ) : hS (oldSeq S n) = hS S := rfl

/-- The old sequence has the spacing `a₀ = L^{-k}` of the sequence. -/
theorem aC_oldSeq (n : ℕ) : PairConcrete.aC (oldSeq S n) = PairConcrete.aC S := rfl

/-- **Upstream's two names of the averages `V^{(j)} = M^j(U)`**: `RetainedGauge.averaged` of the
step is `Vq` of its scales. -/
theorem _root_.CoreLean.RetainedGauge.averaged_eq_Vq (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) : RetainedGauge.averaged S U j = Vq (hS S) S.mT S.k U j :=
  rfl

/-- **Upstream's `T^{(n)}` is the unit lattice of `T^{(n+1)}`**: `nn n = L · nn (n + 1)`. -/
theorem _root_.CoreLean.Lattices.SeqDom.nn_eq_L_mul (hn : n < S.k) :
    nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1) := by
  rw [nn_succ _ _ _ _ hn, ← L_eq]

variable {S}

/-- `scaleSite L y` is upstream's `up y`, transported to the unit lattice: the first end `up y`
of a coarse bond is `scaleSite L y` (`WilsonLoop.up_eq_cast_scaleSite`). -/
theorem scaleSite_eq_cast_up (hn : n < S.k)
    (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))
    (y : Site (nn (hS S) S.mT S.k (n + 1))) :
    WilsonLoop.scaleSite S.L y = (up (hS S) S.mT S.k n y).cast e := by
  rw [WilsonLoop.up_eq_cast_scaleSite (L_eq S) hn e.symm, Site.cast_cast_symm]

/-- **Upstream's two blocks `B¹(c)` of a coarse bond are ours** (`blockPair`), transported to
upstream's `T^{(n)}`. -/
theorem inBc_cm_cast_iff (hn : n < S.k)
    (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) (w : Site (S.L * nn (hS S) S.mT S.k (n + 1))) :
    InBc (cm (hS S) S.mT S.k n c) (hS S) c.1 (w.cast e.symm) ↔
      WilsonLoop.blockPair S.L c.1 c.2 w := by
  rw [cm, WilsonLoop.up_eq_cast_scaleSite (L_eq S) hn e.symm, inBc_cast_iff]
  exact (congrArg (fun h ↦ InBc (WilsonLoop.scaleSite S.L c.2) h c.1 w) (hS_eq_div_two S)).to_iff

/-- **Upstream's block `B(up y)` is the block of `scaleSite L y`**, transported to upstream's
`T^{(n)}`. -/
theorem bm_up_cast_iff (hn : n < S.k)
    (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (w : Site (S.L * nn (hS S) S.mT S.k (n + 1))) :
    AxialReference.Bm (up (hS S) S.mT S.k n y) (hS S) (w.cast e.symm) ↔
      AxialReference.Bm (WilsonLoop.scaleSite S.L y) (S.L / 2) w := by
  rw [WilsonLoop.up_eq_cast_scaleSite (L_eq S) hn e.symm, AxialReference.bm_cast_iff]
  exact (congrArg (fun h ↦ AxialReference.Bm (WilsonLoop.scaleSite S.L y) h w)
    (hS_eq_div_two S)).to_iff

variable (S n)

open Classical in
/-- **The sites of `T^{(n+1)}` in the layer `Γ_{n+1}`**: those of upstream's `𝐆^{(2)}`
(`G2`, `G2bil`, `eq:unit-gauge-fixing`). -/
def stepLayerSites : Finset (Site (nn (hS S) S.mT S.k (n + 1))) :=
  Finset.univ.filter fun y ↦ levelPoint S (n + 1) y ∈ S.Γ (n + 1)

variable {S n}

@[simp]
theorem mem_stepLayerSites {y : Site (nn (hS S) S.mT S.k (n + 1))} :
    y ∈ stepLayerSites S n ↔ levelPoint S (n + 1) y ∈ S.Γ (n + 1) := by
  classical
  simp [stepLayerSites]

end Step

end RetainedUnit

/-! ### The objects of the unit lattice -/

namespace WilsonLoop

open RetainedUnit

section UnitLattice

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-- **`B̃(y, x)` is upstream's `Btil`** (Core, `def:unit-form`(i)) at the fine site
`scaleSite L y`, with `h = L / 2`, by definition. -/
theorem unitTransportLin_eq_Btil (V : Config N (L * m)) (y : Site m) (x : blockPts L) :
    unitTransportLin L V y x = Btil V (scaleSite L y) (L / 2) x :=
  rfl

/-- **The polar form of `C̃^{(2)}` is upstream's `Ct2bil`** (Core, `def:unit-average`(i)): where
the loops of the bond `(μ, y)` of `V` lie strictly inside the ball of radius `r_G`, `C̃(·)(c)` is
upstream's `Ct` near `0` (`unitC_apply_eventuallyEq_Ct`), so the second derivatives at `0` agree,
for odd `L`. -/
theorem unitC2Bilin_apply_eq_Ct2bil (hL : Odd L) {V : Config N (L * m)} {μ : Fin 4} {y : Site m}
    (hV : V.AvgLoopsLtAt r L μ y) (B B' : Form1 N (L * m)) :
    unitC2Bilin r L V B B' μ y = Ct2bil V B B' (scaleSite L y) μ (L / 2) := by
  have hgerm := unitC_apply_eventuallyEq_Ct (c := (μ, y)) hL hV
  rw [unitC2Bilin_apply, (hgerm.fderiv (𝕜 := ℂ)).fderiv_eq, Ct2bil]

/-- **The sum over the points of a block other than its centre** is upstream's sum over the offsets
`offP h x ≠ 0`, for `h = L / 2`.  The summand `F` is a family over `h`, since the type `Pts h` of
the points depends on `h`: the equation `h = L / 2` moves the sum from one type to the other. -/
theorem sum_filter_offP_ne_zero_eq_sum_blockPtsNonCentre {M : Type*} [AddCommMonoid M] {h : ℕ}
    (hh : h = L / 2) (F : (h : ℕ) → Pts h → M) [DecidablePred fun x : Pts h ↦ offP h x ≠ 0] :
    ∑ x ∈ Finset.univ.filter (fun x : Pts h ↦ offP h x ≠ 0), F h x =
      ∑ x ∈ blockPtsNonCentre L, F (L / 2) x := by
  subst hh
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

end UnitLattice

end WilsonLoop

/-! ### The terms of the form in a step -/

namespace RetainedUnit

open WilsonLoop

variable {S : SeqDom} {n : ℕ}

section Embedding

/-- **On the forms supported on `𝖻(𝒪)`, upstream's `embB` is our `layerEmbed`** (Core,
`def:unit-form`: "a function `B` on `𝖻(𝒪)` [is] regarded as the function on the bonds of the
layers of the old sequence which equals `a_n^{-1} B` on `𝖻(𝒪)` and zero elsewhere"), the lattices
being identified along any `e`. -/
theorem embB_eq_layerEmbed {L m : ℕ} (e : nn (hS S) S.mT S.k n = L * m)
    {X : Form1 N (nn (hS S) S.mT S.k n)} (hX : ∀ b ∉ bO S n, X b.1 b.2 = 0) :
    embB S n X = layerEmbed (oldSeq S n) n e (Form1.cast e X) := by
  classical
  funext c
  by_cases hj : c.1.1 = n
  · have hk : n ≤ S.k := hj ▸ c.2.1
    have hz : levelPoint S n (crd S n c.1.2.1) = c.1.2.1 :=
      levelPoint_crd S hk (by have := c.2.2.1; rwa [hj] at this)
    have hac : c.ac = sp S.L S.k n := congrArg (sp S.L S.k) hj
    rw [layerEmbed_apply_of_scale_eq (S := oldSeq S n) (e := e) (Form1.cast e X) hj]
    change embB S n X c =
      ((sp S.L S.k n : ℝ) : ℂ)⁻¹ • Form1.cast e X c.1.2.2 ((crd S n c.1.2.1).cast e)
    rw [Form1.cast_apply_cast]
    by_cases hb : (c.1.2.2, crd S n c.1.2.1) ∈ bO S n
    · have hex : ∃ b ∈ bO S n,
          ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 :=
        ⟨_, hb, Prod.ext hj.symm (Prod.ext hz rfl)⟩
      have hch : hex.choose = (c.1.2.2, crd S n c.1.2.1) := by
        obtain ⟨-, he⟩ := hex.choose_spec
        refine Prod.ext (congrArg (fun q ↦ q.2.2) he) (levelPoint_injective S hk ?_)
        exact (congrArg (fun q ↦ q.2.1) he).trans hz.symm
      rw [embB, dite_eq_left hex, hch, hac]
    · rw [hX _ hb, smul_zero, embB, dite_eq_right]
      rintro ⟨b, hb', he⟩
      refine hb ?_
      have hb2 : b.2 = crd S n c.1.2.1 :=
        levelPoint_injective S hk ((congrArg (fun q ↦ q.2.1) he).trans hz.symm)
      rwa [← hb2, ← congrArg (fun q ↦ q.2.2) he]
  · rw [layerEmbed_apply_of_scale_ne (S := oldSeq S n) (e := e) (Form1.cast e X) hj, embB,
      dite_eq_right]
    rintro ⟨b, -, he⟩
    exact hj (congrArg Prod.fst he).symm

end Embedding

section Setting

/-- **Upstream's coordinate setting `σ` is the one of our data of the form** (Core,
`def:coordinate-setting`, `def:unit-form`: "with `V^{(n)} := M^n(𝐔)` in the place of
`eq:evaluation-field`"): on the bonds which the form reads, the reference configuration of `σ` is
`M^n(𝐔)` with the averages of the Core (`Average.InBall r`, `Average.logU`): on the two blocks
`B¹(c)` of each coarse bond `c` of `σ` (read by `C̃^{(2)}` and `q_c`) and on the blocks `B(L y)`,
`y ∈ Γ_{n+1}` (read by the transports of `𝐆^{(2)}`); its coarse bonds are those of `sets` (in a
step `𝖼(𝒪)`), its central bonds lie in `𝖻(𝒪)` (true in a step, `def:step-setting`(ii),
upstream's `RetainedUnit.central_mem_bO`), and at its coarse bonds the loops of `σ.Vref` lie
strictly inside the ball of radius `r` (where the block average with two branches is upstream's
`avgM`).  Upstream takes `σ` as an argument of `unitBil` independent of the pair; this records the
relation which the Core states.

Upstream's own setting of a step (`retained_unit_linearising_step`) has `σ.Vref = M^n(𝐔)` with the
holomorphic averages (`inN = True`, `LogM`), which agree with the Core's only where the loops lie in
the ball: on a cone of agreement up to the scale `n + 1` (`MultiscaleAverages.AgreeCone`) containing
the blocks read, `AgreeCone.Mpow_eq` gives the two agreement fields.  `IsUnitFormSetting.of_r0`
derives the last two fields from the setting.  At the background of a step of the Core, upstream's
settings of the step are settings of the data (`DomainSeq.IsStepSetting.isUnitFormSetting`,
`Core/StepUnitFormSetting.lean`). -/
structure CoordSetting.IsUnitFormSetting {G : GaugeGroup N} {r₀ : ℝ}
    (σ : CoordSetting G r₀ (hS S) S.mT S.k n) (hn : n < S.k) (r : ℝ)
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))) : Prop where
  /-- On the two blocks `B¹(c)` of the coarse bonds, the reference configuration is
  `V^{(n)} = M^n(𝐔)`. -/
  Vref_eqOn_coarse : ∀ c ∈ σ.cset, ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1),
    σ.Vref b.1 b.2 = Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n b.1 b.2
  /-- On the blocks `B(L y)`, `y ∈ Γ_{n+1}`, the reference configuration is `V^{(n)} = M^n(𝐔)`. -/
  Vref_eqOn_layer : ∀ y ∈ stepLayerSites S n,
    ∀ b ∈ Form1.bondsIn (AxialReference.Bm (up (hS S) S.mT S.k n y) (hS S)),
      σ.Vref b.1 b.2 = Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n b.1 b.2
  /-- The coarse bonds are those of the data. -/
  cset_eq : σ.cset = sets.coarse
  /-- The central bonds of the coarse bonds lie in `𝖻(𝒪)`. -/
  central_mem : ∀ c ∈ σ.cset, cb (hS S) S.mT S.k n c ∈ bO S n
  /-- The loops of `σ.Vref` at the coarse bonds lie strictly inside the ball of radius `r`. -/
  loops : ∀ c ∈ σ.cset, (σ.Vref.cast (S.nn_eq_L_mul hn)).AvgLoopsLtAt r S.L c.1 c.2

variable {G : GaugeGroup N} {r : ℝ}

/-- **Upstream's setting of radius `r₀(r_G/(16L))` on `𝖼(𝒪)` gives the last two fields**
(Core, `def:coordinate-setting`, `lem:unit-average-bond`): for a setting `σ` with
`r₀ = r₀(r_M)`, `r_M = r_G/(16 L)` (`avgHoloRadius`), whose coarse bonds lie in `𝖼(𝒪)`, the
central bonds lie in `𝖻(𝒪)` (upstream's `RetainedUnit.central_mem_bO`), and the loops of
`σ.Vref` at the coarse bonds lie strictly inside the ball of radius `r_G`: the setting gives
upstream's `BondHyp` at each coarse bond (`coordBondHyp`), which is our `IsNearTrivialWith`
(`BondHyp.isNearTrivialWith`), under which the loops lie in the ball
(`IsNearTrivialWith.avgLoopsLtAt`). -/
theorem CoordSetting.IsUnitFormSetting.of_r0 (hr : G.IsLogRadius r) {hn : n < S.k}
    {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))}
    (σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n)
    (hcO : ∀ c ∈ σ.cset, c ∈ cO S n) (hcset : σ.cset = sets.coarse)
    (hcoarse : ∀ c ∈ σ.cset,
      ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1),
        σ.Vref b.1 b.2 = Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n b.1 b.2)
    (hlayer : ∀ y ∈ stepLayerSites S n,
      ∀ b ∈ Form1.bondsIn (AxialReference.Bm (up (hS S) S.mT S.k n y) (hS S)),
        σ.Vref b.1 b.2 = Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n b.1 b.2) :
    σ.IsUnitFormSetting hn r U sets where
  Vref_eqOn_coarse := hcoarse
  Vref_eqOn_layer := hlayer
  cset_eq := hcset
  central_mem c hc := central_mem_bO S hn c (hcO c hc)
  loops c hc := by
    have hh : 1 ≤ hS S := by have := S.three_le_L; have := L_eq S; omega
    have H := (coordBondHyp σ hh S.one_le_mT hn hc).cast (S.nn_eq_L_mul hn)
    rw [cm, ← scaleSite_eq_cast_up hn] at H
    have key : ∀ {h : ℕ}, h = S.L / 2 → ∀ {u A},
        BondHyp G h (avgHoloRadius r S.L) (scaleSite S.L c.2) c.1
          (σ.Vref.cast (S.nn_eq_L_mul hn)) u A →
        BondHyp G (S.L / 2) (avgHoloRadius r S.L) (scaleSite S.L c.2) c.1
          (σ.Vref.cast (S.nn_eq_L_mul hn)) u A := by
      rintro _ rfl _ _ H
      exact H
    have H' := key (hS_eq_div_two S) H
    exact (H'.isNearTrivialWith S.L_odd).avgLoopsLtAt hr S.L_odd (H'.two_le S.L_odd)
      (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)

end Setting

variable {G : GaugeGroup N} {r₀ r : ℝ} (e : nn (hS S) S.mT S.k n = S.L * nn (hS S) S.mT S.k (n + 1))

/-- **Agreement on upstream's `B¹(c)` is agreement on our `blockPair`**, transported to the unit
lattice. -/
theorem cast_apply_eq_of_inBc_cm (hn : n < S.k) {V W : Config N (nn (hS S) S.mT S.k n)}
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (h : ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1), V b.1 b.2 = W b.1 b.2)
    (σ : Fin 4) (w : Site (S.L * nn (hS S) S.mT S.k (n + 1))) (hw : blockPair S.L c.1 c.2 w)
    (hw' : blockPair S.L c.1 c.2 (w + unit _ σ)) : V.cast e σ w = W.cast e σ w :=
  Config.cast_apply_eq_of_bondsIn e (fun w hw ↦ (inBc_cm_cast_iff hn e c w).2 hw) h σ w hw hw'

/-- **Agreement on upstream's `B(up y)` is agreement on the block of `scaleSite L y`**, transported
to the unit lattice. -/
theorem cast_apply_eq_of_bm_up (hn : n < S.k) {V W : Config N (nn (hS S) S.mT S.k n)}
    {y : Site (nn (hS S) S.mT S.k (n + 1))}
    (h : ∀ b ∈ Form1.bondsIn (AxialReference.Bm (up (hS S) S.mT S.k n y) (hS S)),
      V b.1 b.2 = W b.1 b.2)
    (σ : Fin 4) (w : Site (S.L * nn (hS S) S.mT S.k (n + 1)))
    (hw : AxialReference.Bm (scaleSite S.L y) (S.L / 2) w)
    (hw' : AxialReference.Bm (scaleSite S.L y) (S.L / 2) (w + unit _ σ)) :
    V.cast e σ w = W.cast e σ w :=
  Config.cast_apply_eq_of_bondsIn e (fun w hw ↦ (bm_up_cast_iff hn e y w).2 hw) h σ w hw hw'

/-- **Upstream's `h` is our `unitH`** (Core, `def:unit-average`(ii)): where the loops of `σ.Vref` at
the coarse bonds of `σ` lie strictly inside the ball of radius `r`, `σ.hmap D`, transported to the
unit lattice, is `unitH` of the configuration `σ.Vref` and the coarse bonds of `σ`. -/
theorem cast_hmap_eq_unitH (hn : n < S.k) (σ : CoordSetting G r₀ (hS S) S.mT S.k n)
    (hV : ∀ c ∈ σ.cset, (σ.Vref.cast e).AvgLoopsLtAt r S.L c.1 c.2)
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) :
    Form1.cast e (σ.hmap D) = unitH r S.L (σ.Vref.cast e) σ.cset fun ν y ↦ D (ν, y) := by
  rw [unitH_apply_eq_sum_iotaC S.L_odd hV, ← Form1.castₗ_apply, CoordSetting.hmap, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Form1.castₗ_apply, scaleSite_eq_cast_up hn e, ← congrArg (fun h ↦ iotaC _ _ c.1 h (D c))
    (hS_eq_div_two S), iotaC_cast]
  rfl

/-- **Upstream's `h C̃^{(2)}(B, B')` is ours** (Core, `def:unit-average`, `eq:unit-form`): where the
loops of `σ.Vref` at the coarse bonds of `σ` lie strictly inside the ball of radius `r`, upstream's
`σ.hmap` of its polar form `Ct2bil` of `C̃^{(2)}`, transported to the unit lattice, is our `unitH`
of `unitC2Bilin`. -/
theorem cast_hmap_Ct2bil_eq_unitH_unitC2Bilin (hn : n < S.k)
    (σ : CoordSetting G r₀ (hS S) S.mT S.k n)
    (hV : ∀ c ∈ σ.cset, (σ.Vref.cast e).AvgLoopsLtAt r S.L c.1 c.2)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1.cast e (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      unitH r S.L (σ.Vref.cast e) σ.cset
        (unitC2Bilin r S.L (σ.Vref.cast e) (Form1.cast e B) (Form1.cast e B')) := by
  rw [cast_hmap_eq_unitH e hn σ hV]
  refine unitH_congr fun c hc ↦ ?_
  rw [unitC2Bilin_apply_eq_Ct2bil S.L_odd (hV c hc), scaleSite_eq_cast_up hn e, Ct2bil_cast,
    ← hS_eq_div_two]

/-- **Upstream's `𝐆^{(2)}` is our `unitGaugeForm`** (Core, `eq:unit-gauge-fixing`): the bilinear
form `G2bil` of upstream's `T^{(n)}` at a configuration `V` is our gauge-fixing form at `V`,
transported to the unit lattice of `T^{(n+1)}`, with the sites `Γ_{n+1}`. -/
theorem G2bil_eq_unitGaugeForm (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V B B' =
      unitGaugeForm S.L (V.cast e) (stepLayerSites S n) (Form1.cast e B) (Form1.cast e B') := by
  rw [unitGaugeForm_apply, G2bil]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [unitTransportLin_eq_Btil, scaleSite_eq_cast_up hn e, Btil_cast]
  exact sum_filter_offP_ne_zero_eq_sum_blockPtsNonCentre (hS_eq_div_two S)
    fun h x ↦ ntr (Btil V (up (hS S) S.mT S.k n y) h x B * Btil V (up (hS S) S.mT S.k n y) h x B')

/-- **`eq:unit-gauge-fixing`**: upstream's `𝐆^{(2)}(B)` is the diagonal of our gauge-fixing form. -/
theorem G2_eq_unitGaugeForm (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (B : Form1 N (nn (hS S) S.mT S.k n)) :
    G2 S n V B = unitGaugeForm S.L (V.cast e) (stepLayerSites S n) (Form1.cast e B)
      (Form1.cast e B) :=
  G2bil_eq_unitGaugeForm e hn V B B

end RetainedUnit

/-! ### The form of a step -/

namespace WilsonLoop

open RetainedUnit

namespace UnitFormData

/-- **Our data of the form of the unit lattice in upstream's setting of a step** (Core,
`def:unit-form`): the old sequence `RetainedUnit.oldSeq S n`, a pair `(𝐔, 𝐉)` on its fine lattice
with the averages `M` of the logarithm on the ball of radius `r`, `𝖺 = 1`, the scale `n`, upstream's
`T^{(n)}` as the unit lattice of `T^{(n+1)}` (`Lattices.SeqDom.nn_eq_L_mul`), the sets of the
coordinates, and the sites `Γ_{n+1}` of `𝐆^{(2)}`. -/
@[simps]
def ofSeqDom (S : SeqDom) (n : ℕ) (hn : n < S.k) (r : ℝ)
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))) :
    UnitFormData N S.L (nn (hS S) S.mT S.k (n + 1)) where
  S := oldSeq S n
  r := r
  U := U
  J := J
  aa := 1
  n := n
  nn_eq := S.nn_eq_L_mul hn
  sets := sets
  gaugeSites := stepLayerSites S n

variable {S : SeqDom} {n : ℕ} {hn : n < S.k} {r : ℝ}
  {U : Config N (SequenceAverages.N0 (oldSeq S n))} {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))}

@[simp]
theorem pair_ofSeqDom : (ofSeqDom S n hn r U J sets).pair = pairData (oldSeq S n) r U J 1 :=
  rfl

@[simp]
theorem embed_ofSeqDom :
    (ofSeqDom S n hn r U J sets).embed = layerEmbed (oldSeq S n) n (S.nn_eq_L_mul hn) :=
  rfl

@[simp]
theorem config_ofSeqDom :
    (ofSeqDom S n hn r U J sets).config =
      (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n).cast (S.nn_eq_L_mul hn) :=
  rfl

end UnitFormData

open UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {hn : n < S.k}
  {r : ℝ} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
  {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {B B' : Form1 N (nn (hS S) S.mT S.k n)}

/-- **The first term of `eq:unit-form`** (`⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B'⟩`) is upstream's, on the
forms supported on `𝖻(𝒪)`, if the operator `(Q G_1 Q^*)^{-1} - 𝖺` of our pair is that of
upstream's pair of the torus (`hblock`). -/
theorem unitFormBlock_ofSeqDom
    (hblock : blockOperator hG (oldSeq S n) (pairData (oldSeq S n) r U J 1) =
      blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J))
    (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0) (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    unitFormBlock hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      SequenceIndex.pairLB (oldSeq S n) N (embB S n B)
        (firstOp hG S n Set.univ U J (embB S n B')) := by
  dsimp only [unitFormBlock_apply, UnitFormData.embed, UnitFormData.pair, ofSeqDom]
  rw [hblock, firstOp_univ, embB_eq_layerEmbed (S.nn_eq_L_mul hn) hB,
    embB_eq_layerEmbed (S.nn_eq_L_mul hn) hB']

/-- **The second term of `eq:unit-form`** (`⟨H_1 h C̃^{(2)}(B, B'), 𝐉⟩`) is upstream's, if `σ` is
the coordinate setting of the data and the operator `H_1` of our pair is that of upstream's pair of
the torus (`hH1`). -/
theorem unitFormCurrent_ofSeqDom
    (hH1 : H1 (oldSeq S n) hG (pairData (oldSeq S n) r U J 1) =
      H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J))
    (hσ : σ.IsUnitFormSetting hn r U sets) :
    unitFormCurrent hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      pairForm1 (aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT S.L S.mT))) U J
          (embB S n (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S))))
        J := by
  have hm := two_le_nn (hS S) S.mT S.k (n + 1)
  have hsupp : ∀ b ∉ bO S n,
      (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) b.1 b.2 = 0 := by
    refine fun b hb ↦ hmap_apply_not_central σ _ ?_
    rintro ⟨c, hc, he⟩
    rw [Prod.mk.eta] at he
    exact hb (he ▸ hσ.central_mem c hc)
  have hD : H1 (oldSeq S n) hG (pairData (oldSeq S n) r U J 1) =
      WalkLocal.dirichletH1 (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT S.L S.mT))) U J :=
    hH1.trans (dirichletH1_oldSeq_univ hG S n U J).symm
  have hagree := fun c hc ↦ cast_apply_eq_of_inBc_cm (S.nn_eq_L_mul hn) hn
    (hσ.Vref_eqOn_coarse c hc)
  rw [embB_eq_layerEmbed (S.nn_eq_L_mul hn) hsupp,
    cast_hmap_Ct2bil_eq_unitH_unitC2Bilin _ hn σ hσ.loops, unitH_congr_config S.L_odd hm hagree,
    unitH_congr fun c hc ↦ unitC2Bilin_apply_congr_config S.L_odd hm (hagree c hc) _ _,
    hσ.cset_eq, ← hD, unitFormCurrent_apply]
  dsimp only [UnitFormData.embed, UnitFormData.pair, ofSeqDom]
  rfl

omit [NeZero N] in
/-- **The third term of `eq:unit-form`** (`𝐆^{(2)}(B, B')`) is upstream's at any configuration `V`
which is `M^n(𝐔)` on the blocks `B(L y)`, `y ∈ Γ_{n+1}` (in particular at the reference
configuration of a coordinate setting of the data, `IsUnitFormSetting.Vref_eqOn_layer`). -/
theorem unitGaugeForm_ofSeqDom {V : Config N (nn (hS S) S.mT S.k n)}
    (hV : ∀ y ∈ stepLayerSites S n,
      ∀ b ∈ Form1.bondsIn (AxialReference.Bm (up (hS S) S.mT S.k n y) (hS S)),
        V b.1 b.2 = Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n b.1 b.2) :
    unitGaugeForm S.L (ofSeqDom S n hn r U J sets).config
        (ofSeqDom S n hn r U J sets).gaugeSites (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      G2bil S n V B B' := by
  rw [G2bil_eq_unitGaugeForm (S.nn_eq_L_mul hn) hn, config_ofSeqDom, ofSeqDom_gaugeSites,
    unitGaugeForm_congr_config S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1))
      fun y hy ↦ cast_apply_eq_of_bm_up (S.nn_eq_L_mul hn) hn (fun b hb ↦ (hV y hy b hb).symm)]

variable (hblock : blockOperator hG (oldSeq S n) (pairData (oldSeq S n) r U J 1) =
      blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J))
  (hH1 : H1 (oldSeq S n) hG (pairData (oldSeq S n) r U J 1) =
      H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J))
  (hσ : σ.IsUnitFormSetting hn r U sets)

include hblock hH1 hσ

/-- **Our unsymmetrised form of the unit lattice is upstream's `unitBil`** (Core, `eq:unit-form`),
on the forms supported on `𝖻(𝒪)`, at the torus (`Ω_D = 𝕋`), if `σ` is the coordinate setting of
the data and the operators `(Q G_1 Q^*)^{-1} - 𝖺`, `H_1` of our pair are those of upstream's pair
of the torus. -/
theorem unitFormSum_ofSeqDom (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    unitFormSum hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      unitBil hG S n Set.univ U J σ B B' := by
  simp only [unitFormSum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [unitFormBlock_ofSeqDom hG hblock hB hB', unitFormCurrent_ofSeqDom hG hH1 hσ,
    unitGaugeForm_ofSeqDom hσ.Vref_eqOn_layer, unitBil, smul_eq_mul]

/-- **Our form of the unit lattice is the symmetrisation of upstream's `unitBil`** (Core,
`def:unit-walks`(iii): "the symmetric bilinear form of `eq:unit-form`"), on the forms supported on
`𝖻(𝒪)`, under the hypotheses of `unitFormSum_ofSeqDom`. -/
theorem unitForm_ofSeqDom (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      (2 : ℂ)⁻¹ * (unitBil hG S n Set.univ U J σ B B' + unitBil hG S n Set.univ U J σ B' B) := by
  rw [unitForm_apply, unitFormSum_ofSeqDom hG hblock hH1 hσ hB hB',
    unitFormSum_ofSeqDom hG hblock hH1 hσ hB' hB]

/-- **`eq:unit-form`: our form of the unit lattice is upstream's on the diagonal**, on the forms
supported on `𝖻(𝒪)`, under the hypotheses of `unitFormSum_ofSeqDom`. -/
theorem unitForm_ofSeqDom_self (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0) :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B) =
      RetainedUnit.unitForm hG S n Set.univ U J σ B := by
  rw [unitForm_ofSeqDom hG hblock hH1 hσ hB hB, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul, unitBil_self]

/-- **Our form of the unit lattice is upstream's `unitBil` where `unitBil` is symmetric**, on the
forms supported on `𝖻(𝒪)`, under the hypotheses of `unitFormSum_ofSeqDom`. -/
theorem unitForm_ofSeqDom_of_comm (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0)
    (hcomm : unitBil hG S n Set.univ U J σ B' B = unitBil hG S n Set.univ U J σ B B') :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      unitBil hG S n Set.univ U J σ B B' := by
  rw [unitForm_ofSeqDom hG hblock hH1 hσ hB hB', hcomm, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul]

end WilsonLoop

/-! ### At a pair whose averages agree with the holomorphic ones -/

namespace PairConcrete.Data.AgreesWithHolomorphic

open WilsonLoop RetainedUnit UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ} {hn : n < S.k}
  {r : ℝ} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
  {J : Form1 N (SequenceAverages.N0 (oldSeq S n))}
  {sets : CoordinateSets S.L (nn (hS S) S.mT S.k (n + 1))} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {B B' : Form1 N (nn (hS S) S.mT S.k n)}
  (h : (pairData (oldSeq S n) r U J 1).AgreesWithHolomorphic)
  (hσ : σ.IsUnitFormSetting hn r U sets)

include h hσ

/-- **Our unsymmetrised form is upstream's `unitBil`** at a pair whose averages agree with the
holomorphic ones on the cones of the layers (`unitFormSum_ofSeqDom` with
`blockOperator_torus`, `H1_torus`). -/
theorem unitFormSum_ofSeqDom (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    unitFormSum hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      unitBil hG S n Set.univ U J σ B B' :=
  WilsonLoop.unitFormSum_ofSeqDom hG (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hB hB'

/-- **Our form is the symmetrisation of upstream's `unitBil`** at a pair whose averages agree with
the holomorphic ones on the cones of the layers. -/
theorem unitForm_ofSeqDom (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0) :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      (2 : ℂ)⁻¹ * (unitBil hG S n Set.univ U J σ B B' + unitBil hG S n Set.univ U J σ B' B) :=
  WilsonLoop.unitForm_ofSeqDom hG (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hB hB'

/-- **`eq:unit-form` on the diagonal** at a pair whose averages agree with the holomorphic ones on
the cones of the layers. -/
theorem unitForm_ofSeqDom_self (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0) :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B) =
      RetainedUnit.unitForm hG S n Set.univ U J σ B :=
  WilsonLoop.unitForm_ofSeqDom_self hG (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hB

/-- **Our form is upstream's `unitBil` where `unitBil` is symmetric**, at a pair whose averages
agree with the holomorphic ones on the cones of the layers. -/
theorem unitForm_ofSeqDom_of_comm (hB : ∀ b ∉ bO S n, B b.1 b.2 = 0)
    (hB' : ∀ b ∉ bO S n, B' b.1 b.2 = 0)
    (hcomm : unitBil hG S n Set.univ U J σ B' B = unitBil hG S n Set.univ U J σ B B') :
    unitForm hG (ofSeqDom S n hn r U J sets) (Form1.cast (S.nn_eq_L_mul hn) B)
        (Form1.cast (S.nn_eq_L_mul hn) B') =
      unitBil hG S n Set.univ U J σ B B' :=
  WilsonLoop.unitForm_ofSeqDom_of_comm hG (h.blockOperator_torus hG rfl rfl).symm
    (h.H1_torus hG rfl rfl).symm hσ hB hB' hcomm

end PairConcrete.Data.AgreesWithHolomorphic

end CoreLean
